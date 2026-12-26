"""Minimal ELF64 reader for the harness fixture (sections, .symtab lookup); no third-party modules."""
import hashlib, re, struct

# (Lean name, ELF symbol), in the order of the Lean program's code segments. Rust v0 names are
# given in canonical form: every `Cs_` stands for one crate disambiguator `Cs<base-62>_`, which
# Cargo derives from the checkout path; the rest of the name must match exactly and exactly one
# .symtab entry may match.
SYMBOLS = [
    ('permute', '_RNvNtCs_6slhdsa8shake2567permute'),
    ('finish', '_RNvMNtCs_6slhdsa8shake256NtB2_6Sponge6finish'),
    ('bcmp', 'bcmp'),
    ('memcmp', 'memcmp'),
    ('memcpy', 'memcpy'),
    ('memset', 'memset'),
]
DISAMBIGUATOR = 'Cs[A-Za-z0-9]+_'
SHF_ALLOC, SHT_NOBITS, SHT_SYMTAB, SHT_PROGBITS = 0x2, 8, 2, 1
# The Keccak round-constant table inside .rodata: 24 little-endian 64-bit words.
RC_ADDR = 0x200b20
RC_LEN = 192


def symbol_regex(canonical):
    if not canonical.startswith('_R'):
        return re.compile(re.escape(canonical))
    assert 'Cs_' in canonical, canonical
    return re.compile(DISAMBIGUATOR.join(re.escape(p) for p in canonical.split('Cs_')))


def sections(data):
    shoff, = struct.unpack_from('<Q', data, 0x28)
    shentsize, shnum, shstrndx = struct.unpack_from('<HHH', data, 0x3a)
    out = []
    for i in range(shnum):
        o = shoff + i * shentsize
        name, typ, flags, addr, off, size, link, info, align, entsize = struct.unpack_from('<IIQQQQIIQQ', data, o)
        out.append(dict(name_off=name, type=typ, flags=flags, addr=addr, off=off, size=size, link=link, entsize=entsize))
    strtab = out[shstrndx]
    for s in out:
        n = data[strtab['off'] + s['name_off']:]
        s['name'] = n[:n.index(b'\0')].decode()
    return out


def symbol(data, secs, canonical):
    """(name in the ELF, value, size) of the unique .symtab entry matching `canonical`."""
    rx = symbol_regex(canonical)
    found = []
    for s in secs:
        if s['type'] != SHT_SYMTAB:
            continue
        strs = secs[s['link']]
        for i in range(s['size'] // 24):
            st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from('<IBBHQQ', data, s['off'] + 24 * i)
            n = data[strs['off'] + st_name:]
            n = n[:n.index(b'\0')].decode()
            if rx.fullmatch(n):
                found.append((n, st_value, st_size))
    if len(found) != 1:
        raise KeyError('%s: %d matches' % (canonical, len(found)))
    return found[0]


def load_sha256(data, secs):
    """SHA-256 over every allocated section with file contents (SHF_ALLOC, not SHT_NOBITS), in
    (address, name) order: name, type, flags, address, size and bytes of each. This is the image
    the loader maps; unlike the whole file it excludes .symtab/.strtab, whose Rust crate
    disambiguators and codegen-unit names depend on the checkout path."""
    h = hashlib.sha256()
    for s in sorted((s for s in secs if s['flags'] & SHF_ALLOC and s['type'] != SHT_NOBITS),
                    key=lambda s: (s['addr'], s['name'])):
        name = s['name'].encode()
        h.update(struct.pack('<Q', len(name)) + name + struct.pack('<IQQQ', s['type'], s['flags'], s['addr'], s['size']))
        h.update(data[s['off']:s['off'] + s['size']])
    return h.hexdigest()


def file_off(secs, addr, size=1):
    for s in secs:
        if s['type'] == SHT_PROGBITS and s['addr'] <= addr and addr + size <= s['addr'] + s['size']:
            return s['off'] + addr - s['addr']
    raise KeyError(hex(addr))


def load_elf(path):
    data = open(path, 'rb').read()
    secs = sections(data)
    funcs = []
    for lean, sym in SYMBOLS:
        elf_name, addr, size = symbol(data, secs, sym)
        off = file_off(secs, addr, size)
        code = data[off:off + size]
        funcs.append(dict(lean=lean, symbol=sym, elf_symbol=elf_name, addr=addr, size=size, off=off, code=code,
                          sha256=hashlib.sha256(code).hexdigest()))
    rod = [s for s in secs if s['name'] == '.rodata'][0]
    assert rod['addr'] <= RC_ADDR and RC_ADDR + RC_LEN <= rod['addr'] + rod['size']
    rc = data[rod['off'] + RC_ADDR - rod['addr']:rod['off'] + RC_ADDR - rod['addr'] + RC_LEN]
    return dict(data=data, funcs=funcs, rc_addr=RC_ADDR, rc=rc,
                rodata_addr=rod['addr'], rodata_size=rod['size'],
                elf_sha256=hashlib.sha256(data).hexdigest(),
                load_sha256=load_sha256(data, secs),
                rc_sha256=hashlib.sha256(rc).hexdigest())
