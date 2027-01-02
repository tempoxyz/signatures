/* Freestanding x86-64 ELF fixture compiling merged AWS-LC PR #3842 (commit d4138ba56e)
 * SLH-DSA SHAKE ADRS encoding kernels from crypto/fipsmodule/slh_dsa/address.h
 * using GCC's CRYPTO_store_u32_be / CRYPTO_store_u64_be (__builtin_bswap32/64).
 */
#include <stdint.h>

static inline void crypto_store_u32_be(void *out, uint32_t v) {
  uint32_t be = __builtin_bswap32(v);
  __builtin_memcpy(out, &be, 4);
}

static inline void crypto_store_u64_be(void *out, uint64_t v) {
  uint64_t be = __builtin_bswap64(v);
  __builtin_memcpy(out, &be, 8);
}

/* FIPS 205 Section 4.2 WOTS+ hash ADRS (type = 0), matching aws-lc address.h */
__attribute__((noinline))
void awslc_slhdsa_adrs_wots(uint8_t adrs[32], uint32_t layer, uint64_t tree,
                            uint32_t key_pair, uint32_t chain, uint32_t hash) {
  crypto_store_u32_be(adrs + 0, layer);
  crypto_store_u32_be(adrs + 4, 0);
  crypto_store_u64_be(adrs + 8, tree);
  crypto_store_u32_be(adrs + 16, 0);
  crypto_store_u32_be(adrs + 20, key_pair);
  crypto_store_u32_be(adrs + 24, chain);
  crypto_store_u32_be(adrs + 28, hash);
}

/* FIPS 205 Section 4.2 FORS tree ADRS (type = 3), matching aws-lc address.h */
__attribute__((noinline))
void awslc_slhdsa_adrs_fors(uint8_t adrs[32], uint64_t tree,
                            uint32_t key_pair, uint32_t height, uint32_t index) {
  crypto_store_u32_be(adrs + 0, 0);
  crypto_store_u32_be(adrs + 4, 0);
  crypto_store_u64_be(adrs + 8, tree);
  crypto_store_u32_be(adrs + 16, 3);
  crypto_store_u32_be(adrs + 20, key_pair);
  crypto_store_u32_be(adrs + 24, height);
  crypto_store_u32_be(adrs + 28, index);
}

void _start(void) {
  for (;;) {}
}
