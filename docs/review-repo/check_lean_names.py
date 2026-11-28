#!/usr/bin/env python3
"""Heuristic: every backticked Lean-looking identifier in the docs and papers (READMEs, LEAN_STATUS,
VERIFICATION, papers' \\texttt/\\lean) should be declared somewhere under lean/.
A name counts as declared if its last dot-component follows theorem/lemma/def/abbrev/structure/
inductive/class/instance/opaque in some lean/**/*.lean file, or is a constructor/field name there.
Run from the repository root:  python3 -I docs/review-repo/check_lean_names.py [files...]"""
import re, subprocess, sys, os, glob
root = subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True).stdout.strip()
os.chdir(root)
src = ''
for f in glob.glob('lean/**/*.lean', recursive=True):
    if '.lake' in f: continue
    src += open(f, encoding='utf-8').read() + '\n'
decl = set(re.findall(r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque)\s+(?:\{[^}]*\}\s*)?([A-Za-z_][\w'.]*)", src))
last = {d.split('.')[-1] for d in decl}
ctor = set(re.findall(r"^\s*\|\s*([A-Za-z_][\w']*)", src, re.M)) | set(re.findall(r"^\s+([a-z_][\w']*)\s*:", src, re.M))
words = set(re.findall(r"[A-Za-z_][\w'.]*", src))
files = sys.argv[1:] or [f for f in subprocess.run(['git', 'ls-files', '*.md', '*.tex'], capture_output=True, text=True).stdout.split()
                         if '/review' not in f and 'research-k3' not in f and 'already-solved' not in f]
pat = re.compile(r"`([A-Za-z_][\w'.]*)`|\\(?:texttt|lean|code)\{([A-Za-z_][\w'.\\]*)\}")
skip = set('propext Quot.sound Classical.choice sorry admit axiom native_decide implemented_by unsafe opaque decide lake lean'.split())
for f in files:
    for i, line in enumerate(open(f, encoding='utf-8', errors='replace'), 1):
        for m in pat.finditer(line):
            n = (m.group(1) or m.group(2)).replace('\\_', '_').replace('\\', '')
            if n in skip or '_' not in n and '.' not in n: continue
            if re.search(r'\.(py|lean|md|sh|c|cpp|log|out|tex|pdf|json|txt|g6|pkl|gz|toml|bin|expected)$', n): continue
            if n.split('.')[-1] in last or n.split('.')[-1] in ctor: continue
            if n in words: continue
            print(f'{f}:{i}: {n}')
