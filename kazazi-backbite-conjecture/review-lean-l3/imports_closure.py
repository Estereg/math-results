#!/usr/bin/env python3
"""Transitive import closure of a Lean module, from the sources under lean/.
Usage: python3 -I imports_closure.py <lean_dir> <Module.Name> [forbidden prefixes...]"""
import sys, os, re
root, start, *forbid = sys.argv[1:]
seen, stack = set(), [start]
while stack:
    m = stack.pop()
    if m in seen: continue
    seen.add(m)
    f = os.path.join(root, *m.split('.')) + '.lean'
    if not os.path.exists(f):
        continue  # Mathlib / core
    for line in open(f, encoding='utf-8'):
        mm = re.match(r'\s*import\s+(\S+)', line)
        if mm: stack.append(mm.group(1))
        elif line.strip() and not line.startswith(('import', '--', '/-', ' ', 'module', 'prelude')) and not line.strip().startswith('import'):
            pass
local = sorted(m for m in seen if os.path.exists(os.path.join(root, *m.split('.')) + '.lean'))
print(f'{start}: {len(seen)} modules in closure, {len(local)} local')
bad = [m for m in local if any(m == f or m.startswith(f + '.') for f in forbid)]
print('forbidden hits:', bad if bad else 'none')
for m in local:
    if m.startswith('Kazazi') and not m.startswith('Kazazi.L3Cert'):
        print('  ', m)
