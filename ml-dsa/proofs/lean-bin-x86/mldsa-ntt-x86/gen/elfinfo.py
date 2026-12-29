"""Minimal ELF64 reader for the mldsa-ntt-x86 fixture; no third-party modules."""
import hashlib, struct

SYMBOLS = [
    'mldsa_butterfly',
    'mldsa_high_bits_44',
    'mldsa_high_bits_6587',
    'mldsa_use_hint_44',
    'mldsa_use_hint_6587',
    'mldsa_mod_plus_minus',
    'mldsa_power2round',
    'mldsa_norm_reaches',
    'mldsa_elem_infinity_norm',
    'mldsa_elem_decompose_44',
    'mldsa_elem_decompose_65_87',
]
SHF_ALLOC, SHT_NOBITS, SHT_SYMTAB, SHT_PROGBITS = 0x2, 8, 2, 1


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


def symbol(data, secs, name_exact):
    found = []
    for s in secs:
        if s['type'] != SHT_SYMTAB:
            continue
        strs = secs[s['link']]
        for i in range(s['size'] // 24):
            st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from('<IBBHQQ', data, s['off'] + 24 * i)
            n = data[strs['off'] + st_name:]
            n = n[:n.index(b'\0')].decode()
            if n == name_exact:
                found.append((n, st_value, st_size))
    if len(found) != 1:
        raise KeyError('%s: %d matches' % (name_exact, len(found)))
    return found[0]


def load_sha256(data, secs):
    h = hashlib.sha256()
    for s in sorted((s for s in secs if s['flags'] & SHF_ALLOC and s['type'] != SHT_NOBITS),
                    key=lambda s: (s['addr'], s['name'])):
        name = s['name'].encode()
        h.update(struct.pack('<Q', len(name)) + name + struct.pack('<IQQQ', s['type'], s['flags'], s['addr'], s['size']))
        h.update(data[s['off']:s['off'] + s['size']])
    return h.hexdigest()


def file_off(secs, addr):
    for s in secs:
        if s['type'] == SHT_PROGBITS and s['addr'] <= addr < s['addr'] + s['size']:
            return s['off'] + addr - s['addr']
    raise KeyError(hex(addr))


def load_elf(path):
    data = open(path, 'rb').read()
    secs = sections(data)
    syms = {}
    for sym in SYMBOLS:
        elf_name, addr, size = symbol(data, secs, sym)
        off = file_off(secs, addr)
        code = data[off:off + size]
        syms[sym] = dict(
            symbol=sym, elf_symbol=elf_name, sym_addr=addr, sym_size=size,
            sym_off=off, code=code,
            code_sha256=hashlib.sha256(code).hexdigest(),
        )
    return dict(
        data=data, symbols=syms,
        elf_sha256=hashlib.sha256(data).hexdigest(),
        load_sha256=load_sha256(data, secs),
    )
