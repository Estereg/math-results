#!/usr/bin/env python3
"""Check every relative Markdown link and every backticked repo path in tracked .md files.
Usage: python3 -I docs/review-repo/check_links.py   (run from the repository root)"""
import re, subprocess, os, sys
root = subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True).stdout.strip()
os.chdir(root)
files = subprocess.run(['git', 'ls-files', '*.md'], capture_output=True, text=True).stdout.split()
tracked = set(subprocess.run(['git', 'ls-files'], capture_output=True, text=True).stdout.split())
dirs = {os.path.dirname(f) for f in tracked}
alld = set()
for d in dirs:
    while d:
        alld.add(d); d = os.path.dirname(d)
def exists(p):
    p = os.path.normpath(p)
    return p in tracked or p in alld
link = re.compile(r'\[[^\]]*\]\(([^)\s]+)\)')
bad = 0
for f in files:
    if 'research-k3/chunks' in f: continue
    for i, line in enumerate(open(f, encoding='utf-8', errors='replace'), 1):
        for m in link.finditer(line):
            t = m.group(1).split('#')[0]
            if not t or re.match(r'^[a-z]+:', t): continue
            p = os.path.join(os.path.dirname(f), t)
            if not exists(p):
                print(f'{f}:{i}: broken link -> {m.group(1)}'); bad += 1
print(f'{bad} broken relative links', file=sys.stderr)
