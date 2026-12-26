import re, sys
src = open(sys.argv[1]).read().split('\n')
# 1. drop the corelib prefix emitted by :slice_keep_std (corelib is supplied by sail itself)
i = src.index('default Order dec')
src = src[i:]
# 2. flatten: the Lean backend splits modules on include markers and crashes on nested ones
src = [l for l in src if not l.startswith('$include_start') and not l.startswith('$include_end')]
txt = '\n'.join(src)
# 3. drop emulator memory primops that the interactive REPL enables (not part of the official Lean build)
txt, n_val = re.subn(r'\$\[sv_[^\n]*\]\nval (__\w+#) = monadic \{_: "emulator_\w+"\}:.*?\n\n', '', txt, flags=re.S)
txt, n_fn = re.subn(r'\$\[complete\]\nfunction (\w+#) \([^)]*\) = __\1\([^)]*\)\n', '', txt)
assert n_val == 5 and n_fn == 5, (n_val, n_fn)
open(sys.argv[2], 'w').write(txt)
print('ok', n_val, n_fn)
