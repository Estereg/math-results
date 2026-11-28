#!/usr/bin/env python3
"""List backticked or \\nolinkurl{} file paths in tracked .md/.tex files that do not resolve
relative to the file, the repository root, lean/, or the result folder. Run from anywhere in the repo.
Output is a candidate list: some hits are paths on the author's machine or in other repositories."""
import re, subprocess, os
root = subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True).stdout.strip()
os.chdir(root)
tracked = set(subprocess.run(['git', 'ls-files'], capture_output=True, text=True).stdout.split())
alld = set()
for f in tracked:
    d = os.path.dirname(f)
    while d: alld.add(d); d = os.path.dirname(d)
names = {os.path.basename(f) for f in tracked}
def ok(p):
    p = os.path.normpath(p).rstrip('/')
    return p in tracked or p in alld
pat = re.compile(r'`([A-Za-z0-9_.\-/]+/[A-Za-z0-9_.\-/]*|[A-Za-z0-9_\-]+\.(?:md|py|lean|sh|c|cpp|log|out|tex|pdf|json|txt|g6|pkl|gz))`|\\nolinkurl\{([^}]+)\}')
files = [f for f in subprocess.run(['git', 'ls-files', '*.md', '*.tex'], capture_output=True, text=True).stdout.split() if 'research-k3/chunks' not in f]
for f in files:
    top = f.split('/')[0]
    for i, line in enumerate(open(f, encoding='utf-8', errors='replace'), 1):
        for m in pat.finditer(line):
            p = (m.group(1) or m.group(2)).strip()
            if p.startswith(('http', '/', '~', '$')) or '*' in p or '<' in p or p.count('/') == 0 and p in names: continue
            if p.startswith('github.com') or p.startswith('arXiv'): continue
            cands = [os.path.join(os.path.dirname(f), p), p, os.path.join('lean', p), os.path.join(top, p)]
            if '/' not in p:
                continue_flag = p in names
                if continue_flag: continue
            if not any(ok(c) for c in cands):
                print(f'{f}:{i}: {p}')
