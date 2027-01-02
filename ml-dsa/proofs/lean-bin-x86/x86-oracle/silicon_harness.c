#define _GNU_SOURCE
#include <elf.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

/* Expected virtual addresses and sizes in mldsa-avx512-fixture ELF */
#define ELF_RODATA_VADDR 0x200180ULL
#define ELF_RODATA_LEN   11264U
#define ELF_NEGQ_VADDR   0x2001bcULL
#define ELF_MASK_VADDR   0x2004f0ULL
#define ELF_TEXT_VADDR   0x204e80ULL
#define ELF_TEXT_LEN     111U
#define MAP_BASE_VADDR   0x200000ULL
#define MAP_RO_SIZE      16384U  /* 4 pages: 0x200000..0x204000 (.rodata 0x200180..0x202d80) */
#define MAP_EXEC_SIZE    8192U   /* 2 pages: 0x204000..0x206000 (.text at 0x204e80) */
#define MAP_SIZE         (MAP_RO_SIZE + MAP_EXEC_SIZE)

static const uint8_t EXPECTED_CODE[ELF_TEXT_LEN] = {
    0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x07,
    0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x0e,
    0x62, 0xf2, 0x7d, 0x48, 0x7c, 0xd2,
    0x62, 0xf2, 0x7d, 0x48, 0x7c, 0xd9,
    0x62, 0xf2, 0xf5, 0x48, 0x28, 0xe3,
    0x62, 0xf1, 0xd5, 0x48, 0x73, 0xd1, 0x20,
    0x62, 0xf2, 0xd5, 0x48, 0x28, 0xdb,
    0x62, 0xf1, 0xdd, 0x48, 0x73, 0xd4, 0x20,
    0x62, 0xf3, 0xe5, 0x58, 0x25, 0x25, 0x33, 0xb6, 0xff, 0xff, 0xf8,
    0x62, 0xf2, 0x6d, 0x48, 0x40, 0xc9,
    0x62, 0xf2, 0x5d, 0x58, 0x40, 0x15, 0xef, 0xb2, 0xff, 0xff,
    0x62, 0xf1, 0x6d, 0x48, 0xfe, 0xc9,
    0x62, 0xf1, 0x75, 0x48, 0xfe, 0xd0,
    0x62, 0xf1, 0x7d, 0x48, 0xfa, 0xc1,
    0x62, 0xf1, 0xfe, 0x48, 0x7f, 0x17,
    0x62, 0xf1, 0xfe, 0x48, 0x7f, 0x06,
    0xc5, 0xf8, 0x77,
    0xc3
};

static const uint8_t EXPECTED_RODATA_NEGQ[4] = {
    0xff, 0x1f, 0x80, 0xff
};

static const uint8_t EXPECTED_RODATA_MASK[8] = {
    0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff
};

/* Standalone EVEX micro-probe for vpbroadcastq %rdi, %zmm0 + vmovdqu64 %zmm0, (%rsi) + vzeroupper + ret */
static const uint8_t PROBE_VPBROADCASTQ[] = {
    0x62, 0xf2, 0xfd, 0x48, 0x7c, 0xc7, /* vpbroadcastq %rdi, %zmm0 */
    0x62, 0xf1, 0xfe, 0x48, 0x7f, 0x06, /* vmovdqu64 %zmm0, (%rsi) */
    0xc5, 0xf8, 0x77,                   /* vzeroupper */
    0xc3                                /* ret */
};

/* Standalone EVEX micro-probe for vpternlogd $0xF8, %zmm2, %zmm1, %zmm0:
 *   void probe_vpternlogd(uint32_t *a_out, const uint32_t *b, const uint32_t *c)
 */
static const uint8_t PROBE_VPTERNLOGD[] = {
    0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x07,       /* vmovdqu64 (%rdi), %zmm0 */
    0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x0e,       /* vmovdqu64 (%rsi), %zmm1 */
    0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x12,       /* vmovdqu64 (%rdx), %zmm2 */
    0x62, 0xf3, 0x75, 0x48, 0x25, 0xc2, 0xf8, /* vpternlogd $0xf8, %zmm2, %zmm1, %zmm0 */
    0x62, 0xf1, 0xfe, 0x48, 0x7f, 0x07,       /* vmovdqu64 %zmm0, (%rdi) */
    0xc5, 0xf8, 0x77,                         /* vzeroupper */
    0xc3                                      /* ret */
};

typedef void (*butterfly_fn)(int32_t *a, int32_t *b, int32_t z, int32_t z_bar);
typedef void (*bcastq_fn)(uint64_t val, uint64_t *out);
typedef void (*ternlogd_fn)(uint32_t *a_out, const uint32_t *b, const uint32_t *c);

/* Deterministic SplitMix64 PRNG */
static uint64_t rng_state = 0x5EED1234CAFEBABEULL;

static uint64_t next_u64(void) {
    uint64_t z = (rng_state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static uint32_t next_u32(void) {
    return (uint32_t)(next_u64() & 0xFFFFFFFFULL);
}

static int read_elf_bytes(const uint8_t *elf, size_t elf_len, uint64_t vaddr, size_t len, uint8_t *dst) {
    if (elf_len < sizeof(Elf64_Ehdr)) return -1;
    const Elf64_Ehdr *eh = (const Elf64_Ehdr *)elf;
    if (memcmp(eh->e_ident, ELFMAG, SELFMAG) != 0 || eh->e_ident[EI_CLASS] != ELFCLASS64) {
        return -1;
    }
    for (uint16_t i = 0; i < eh->e_phnum; i++) {
        size_t off = (size_t)eh->e_phoff + (size_t)i * eh->e_phentsize;
        if (off + sizeof(Elf64_Phdr) > elf_len) return -1;
        const Elf64_Phdr *ph = (const Elf64_Phdr *)(elf + off);
        if (ph->p_type != PT_LOAD) continue;
        if (vaddr >= ph->p_vaddr && vaddr + len <= ph->p_vaddr + ph->p_filesz) {
            size_t file_off = (size_t)(ph->p_offset + (vaddr - ph->p_vaddr));
            if (file_off + len > elf_len) return -1;
            memcpy(dst, elf + file_off, len);
            return 0;
        }
    }
    return -1;
}

static void write_butterfly_line(FILE *fp, uint32_t z, uint32_t z_bar,
                                 const uint32_t a[16], const uint32_t b[16],
                                 const uint32_t r1[16], const uint32_t r2[16]) {
    fprintf(fp, "%08x %08x", z, z_bar);
    for (int i = 0; i < 16; i++) fprintf(fp, " %08x", a[i]);
    for (int i = 0; i < 16; i++) fprintf(fp, " %08x", b[i]);
    for (int i = 0; i < 16; i++) fprintf(fp, " %08x", r1[i]);
    for (int i = 0; i < 16; i++) fprintf(fp, " %08x", r2[i]);
    fputc('\n', fp);
}

static void run_and_emit(butterfly_fn fn, FILE *fp, uint32_t z, uint32_t z_bar,
                         const uint32_t a_in[16], const uint32_t b_in[16]) {
    uint32_t a_buf[16];
    uint32_t b_buf[16];
    memcpy(a_buf, a_in, sizeof(a_buf));
    memcpy(b_buf, b_in, sizeof(b_buf));
    fn((int32_t *)a_buf, (int32_t *)b_buf, (int32_t)z, (int32_t)z_bar);
    write_butterfly_line(fp, z, z_bar, a_in, b_in, a_buf, b_buf);
}

static int32_t shoup_zbar(int32_t z) {
    /* round(z * 2^32 / Q) */
    const int64_t Q = 8380417LL;
    int64_t num = ((int64_t)z << 32) + (z >= 0 ? Q / 2 : -Q / 2);
    return (int32_t)(num / Q);
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fprintf(stderr, "Usage: %s <elf_path> <butterfly_vectors_out> <probes_vectors_out>\n", argv[0]);
        return 2;
    }
    const char *elf_path = argv[1];
    const char *bf_out_path = argv[2];
    const char *pr_out_path = argv[3];

    /* 1. Read ELF file */
    FILE *ef = fopen(elf_path, "rb");
    if (!ef) {
        perror("fopen elf");
        return 1;
    }
    fseek(ef, 0, SEEK_END);
    long elf_sz = ftell(ef);
    fseek(ef, 0, SEEK_SET);
    if (elf_sz <= 0) {
        fprintf(stderr, "Empty ELF file\n");
        fclose(ef);
        return 1;
    }
    uint8_t *elf_buf = (uint8_t *)malloc((size_t)elf_sz);
    if (!elf_buf || fread(elf_buf, 1, (size_t)elf_sz, ef) != (size_t)elf_sz) {
        fprintf(stderr, "Failed reading ELF\n");
        free(elf_buf);
        fclose(ef);
        return 1;
    }
    fclose(ef);

    /* 2. Extract and verify .rodata and .text from the compiled ELF */
    uint8_t rodata[ELF_RODATA_LEN];
    uint8_t code[ELF_TEXT_LEN];
    if (read_elf_bytes(elf_buf, (size_t)elf_sz, ELF_RODATA_VADDR, ELF_RODATA_LEN, rodata) != 0 ||
        read_elf_bytes(elf_buf, (size_t)elf_sz, ELF_TEXT_VADDR, ELF_TEXT_LEN, code) != 0) {
        fprintf(stderr, "Failed to extract .rodata/.text from ELF\n");
        free(elf_buf);
        return 1;
    }
    free(elf_buf);

    if (memcmp(rodata + (ELF_NEGQ_VADDR - ELF_RODATA_VADDR), EXPECTED_RODATA_NEGQ, sizeof(EXPECTED_RODATA_NEGQ)) != 0 ||
        memcmp(rodata + (ELF_MASK_VADDR - ELF_RODATA_VADDR), EXPECTED_RODATA_MASK, sizeof(EXPECTED_RODATA_MASK)) != 0) {
        fprintf(stderr, "ELF .rodata constants mismatch at 0x2001bc / 0x2004f0\n");
        return 1;
    }
    if (memcmp(code, EXPECTED_CODE, ELF_TEXT_LEN) != 0) {
        fprintf(stderr, "ELF .text mismatch against expected 111-byte machine code\n");
        return 1;
    }

    /* 3. Map 6 pages preserving exact RIP-relative distance between .rodata (0x200180) and .text (0x204e80) */
    uint8_t *region = (uint8_t *)mmap(NULL, MAP_SIZE, PROT_READ | PROT_WRITE,
                                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (region == MAP_FAILED) {
        perror("mmap butterfly");
        return 1;
    }
    memcpy(region + (ELF_RODATA_VADDR - MAP_BASE_VADDR), rodata, ELF_RODATA_LEN);
    memcpy(region + (ELF_TEXT_VADDR - MAP_BASE_VADDR), code, ELF_TEXT_LEN);

    if (mprotect(region, MAP_RO_SIZE, PROT_READ) != 0 ||
        mprotect(region + MAP_RO_SIZE, MAP_EXEC_SIZE, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect butterfly");
        return 1;
    }

    butterfly_fn bf_fn = (butterfly_fn)(void *)(region + (ELF_TEXT_VADDR - MAP_BASE_VADDR));

    /* 4. Map micro-probes page for standalone vpbroadcastq and vpternlogd $0xF8 */
    uint8_t *probe_page = (uint8_t *)mmap(NULL, 4096, PROT_READ | PROT_WRITE,
                                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (probe_page == MAP_FAILED) {
        perror("mmap probes");
        return 1;
    }
    memcpy(probe_page + 0, PROBE_VPBROADCASTQ, sizeof(PROBE_VPBROADCASTQ));
    memcpy(probe_page + 64, PROBE_VPTERNLOGD, sizeof(PROBE_VPTERNLOGD));
    if (mprotect(probe_page, 4096, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect probes");
        return 1;
    }
    bcastq_fn bcastq = (bcastq_fn)(void *)(probe_page + 0);
    ternlogd_fn ternlogd = (ternlogd_fn)(void *)(probe_page + 64);

    /* 5. Generate & execute 1,500 butterfly test vectors on real Zen 4 silicon */
    FILE *bf_fp = fopen(bf_out_path, "w");
    if (!bf_fp) {
        perror("fopen butterfly out");
        return 1;
    }

    const int32_t Q = 8380417;
    const uint32_t edge_vals[] = {
        0x00000000U,              /* 0 */
        0x00000001U,              /* 1 */
        0xFFFFFFFFU,              /* -1 */
        0x00000002U,              /* 2 */
        0xFFFFFFFEU,              /* -2 */
        0x80000000U,              /* INT32_MIN */
        0x7FFFFFFFU,              /* INT32_MAX */
        0x80000001U,              /* INT32_MIN + 1 */
        0x7FFFFFFEU,              /* INT32_MAX - 1 */
        (uint32_t)Q,              /* +Q */
        (uint32_t)(-Q),           /* -Q */
        (uint32_t)(2 * Q),        /* +2Q */
        (uint32_t)(-2 * Q),       /* -2Q */
        (uint32_t)(Q - 1),        /* Q - 1 */
        (uint32_t)(-(Q - 1)),     /* -(Q - 1) */
        0x55555555U               /* alternating bits */
    };
    const int n_edge = (int)(sizeof(edge_vals) / sizeof(edge_vals[0]));

    int total_bf = 0;
    uint32_t a_vec[16], b_vec[16];

    /* (a) 16 uniform edge-value vectors with matching edge twiddles */
    for (int i = 0; i < n_edge; i++) {
        for (int j = 0; j < 16; j++) {
            a_vec[j] = edge_vals[i];
            b_vec[j] = edge_vals[(i + j) % n_edge];
        }
        run_and_emit(bf_fn, bf_fp, edge_vals[i], edge_vals[(i * 7 + 3) % n_edge], a_vec, b_vec);
        total_bf++;
    }

    /* (b) Exhaustive 16x12 edge twiddle matrix (z, z_bar) over mixed edge-case a, b lanes = 192 vectors */
    for (int iz = 0; iz < 16; iz++) {
        for (int izb = 0; izb < 12; izb++) {
            for (int j = 0; j < 16; j++) {
                a_vec[j] = edge_vals[(j + iz) % n_edge];
                b_vec[j] = edge_vals[(j * 3 + izb) % n_edge];
            }
            run_and_emit(bf_fn, bf_fp, edge_vals[iz], edge_vals[izb], a_vec, b_vec);
            total_bf++;
        }
    }

    /* (c) 16 single-lane isolation vectors (catch any even/odd lane mixing across 0..15) */
    for (int lane = 0; lane < 16; lane++) {
        memset(a_vec, 0, sizeof(a_vec));
        memset(b_vec, 0, sizeof(b_vec));
        a_vec[lane] = (uint32_t)(Q - 12345);
        b_vec[lane] = (lane % 2 == 0) ? 0x80000000U : 0x7FFFFFFFU;
        int32_t z = 4808194; /* real ML-DSA NTT twiddle */
        int32_t zb = shoup_zbar(z);
        run_and_emit(bf_fn, bf_fp, (uint32_t)z, (uint32_t)zb, a_vec, b_vec);
        total_bf++;
    }

    /* (d) 32 realistic ML-DSA NTT Shoup twiddle vectors with bounded [-2Q, 2Q] inputs */
    const int32_t real_twiddles[8] = {
        25847, -2608894, -518909, 237124, -777960, -876248, 466468, 1826347
    };
    for (int k = 0; k < 32; k++) {
        int32_t z = real_twiddles[k % 8];
        int32_t zb = shoup_zbar(z);
        for (int j = 0; j < 16; j++) {
            a_vec[j] = (uint32_t)((int32_t)(next_u32() % (uint32_t)(4 * Q + 1)) - 2 * Q);
            b_vec[j] = (uint32_t)((int32_t)(next_u32() % (uint32_t)(4 * Q + 1)) - 2 * Q);
        }
        run_and_emit(bf_fn, bf_fp, (uint32_t)z, (uint32_t)zb, a_vec, b_vec);
        total_bf++;
    }

    /* (e) Fill up to 1,500 total vectors with full 32-bit randomized 512-bit inputs & twiddles */
    while (total_bf < 1500) {
        uint32_t z = next_u32();
        uint32_t zb = next_u32();
        for (int j = 0; j < 16; j++) {
            a_vec[j] = next_u32();
            b_vec[j] = next_u32();
        }
        run_and_emit(bf_fn, bf_fp, z, zb, a_vec, b_vec);
        total_bf++;
    }
    fclose(bf_fp);

    /* 6. Generate & execute micro-probes (64 vpbroadcastq + 64 vpternlogd $0xF8 = 128 vectors) */
    FILE *pr_fp = fopen(pr_out_path, "w");
    if (!pr_fp) {
        perror("fopen probes out");
        return 1;
    }

    const uint64_t edge_u64[] = {
        0x0000000000000000ULL,
        0xFFFFFFFFFFFFFFFFULL,
        0x8000000000000000ULL,
        0x7FFFFFFFFFFFFFFFULL,
        0xFFFFFFFF00000000ULL,
        0x00000000FFFFFFFFULL,
        0x55555555AAAAAAAAULL,
        0x0123456789ABCDEFULL
    };
    for (int i = 0; i < 64; i++) {
        uint64_t v = (i < 8) ? edge_u64[i] : next_u64();
        uint64_t out[8];
        memset(out, 0, sizeof(out));
        bcastq(v, out);
        fprintf(pr_fp, "BCASTQ %016llx", (unsigned long long)v);
        for (int j = 0; j < 8; j++) {
            fprintf(pr_fp, " %016llx", (unsigned long long)out[j]);
        }
        fputc('\n', pr_fp);
    }

    for (int i = 0; i < 64; i++) {
        uint32_t ta[16], tb[16], tc[16], tout[16];
        for (int j = 0; j < 16; j++) {
            if (i < 8) {
                ta[j] = edge_vals[(i + j) % n_edge];
                tb[j] = edge_vals[(i * 3 + j) % n_edge];
                tc[j] = (j % 2 == 1) ? 0xFFFFFFFFU : 0x00000000U;
            } else {
                ta[j] = next_u32();
                tb[j] = next_u32();
                tc[j] = next_u32();
            }
        }
        memcpy(tout, ta, sizeof(tout));
        ternlogd(tout, tb, tc);
        fprintf(pr_fp, "TERNLOGD");
        for (int j = 0; j < 16; j++) fprintf(pr_fp, " %08x", ta[j]);
        for (int j = 0; j < 16; j++) fprintf(pr_fp, " %08x", tb[j]);
        for (int j = 0; j < 16; j++) fprintf(pr_fp, " %08x", tc[j]);
        for (int j = 0; j < 16; j++) fprintf(pr_fp, " %08x", tout[j]);
        fputc('\n', pr_fp);
    }
    fclose(pr_fp);

    munmap(region, MAP_SIZE);
    munmap(probe_page, 4096);
    printf("silicon_harness: executed %d butterfly vectors + 128 EVEX probe vectors on real silicon\n", total_bf);
    return 0;
}
