#!/usr/bin/env python3
"""Report forbidden constructs in Lean sources, ignoring comments and string literals.

usage: lean_forbidden.py DIR   (exit status 1 if anything is found)
Forbidden: sorry, admit, native_decide, implemented_by, unsafe, opaque, @[extern], axiom declarations.
"""
import pathlib, re, sys

TOKENS = re.compile(r'\b(sorry|admit|native_decide|implemented_by|unsafe|opaque|extern|axiom)\b')

def strip(src):
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if depth == 0 and src.startswith('--', i):
            j = src.find('\n', i); i = n if j < 0 else j; continue
        if src.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and src.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            out.append('\n' if src[i] == '\n' else ' '); i += 1; continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            out.append(' ' * (j + 1 - i)); i = j + 1; continue
        out.append(src[i]); i += 1
    return ''.join(out)

bad = 0
for f in sorted(pathlib.Path(sys.argv[1]).rglob('*.lean')):
    if '.lake' in f.parts:
        continue
    for k, line in enumerate(strip(f.read_text()).splitlines(), 1):
        for m in TOKENS.finditer(line):
            tok = m.group(1)
            # `#print axioms` is the audit command, not a declaration
            if tok == 'axiom' and not re.match(r'\s*(private\s+|protected\s+|noncomputable\s+)*axiom\b', line):
                continue
            print(f'{f}:{k}: {tok}: {line.strip()}'); bad = 1
sys.exit(bad)
