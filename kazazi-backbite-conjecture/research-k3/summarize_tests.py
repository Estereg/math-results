#!/usr/bin/env python3
"""Adds up logs/parts/*.log into logs/replay_summary.log (markdown table)."""
import glob, re, collections, os
rows = collections.OrderedDict()
desc = {'pairs': 'pairs at distance 2-3', 'kl': 'Key-Lemma configurations'}
sel = {}
for line in open('chunks/jobs.txt'):
    mode, R, flag, chunk, log = line.split()
    name = os.path.basename(chunk).rsplit('.', 1)[0]
    sel[name] = (mode, R, flag)
tot = collections.defaultdict(lambda: collections.Counter()); bad = []
for fn in sorted(glob.glob('logs/parts/*.log')):
    name = os.path.basename(fn).rsplit('.', 2)[0]
    s = open(fn).read()
    if 'all replayed' not in s:
        bad.append(fn); continue
    for k, v in re.findall(r"'(\w+)': (\d+)", s):
        tot[name][k] += int(v)
    m = re.search(r'graphs (\d+), pairs at distance 2..3: (\d+)', s)
    if m: tot[name]['graphs'] += int(m.group(1)); tot[name]['pair_tests'] += int(m.group(2))
    tot[name]['chunks'] += 1
out = ['| run | graphs | mode, sample | instances replayed | L2/L3 replays | Lemma-1 splits replayed | backbites checked |', '|---|---|---|---|---|---|---|']
for name in sel:
    t = tot.get(name)
    mode, R, flag = sel[name]
    if not t: out.append('| %s | — | not finished | | | | |' % name); continue
    inst = t['pair_tests'] if mode == 'pairs' else t['configs']
    samp = ('all paths X' if R == '0' else '%s random X per graph' % R) if mode == 'pairs' else ('all P' if R == '0' else '%s random P per (u,v)' % R)
    out.append('| %s | %d | %s, %s | %d | %d | %d | %d |' % (name, t['graphs'], desc[mode], samp, inst, t['pairs'], t['splits'], t['moves']))
open('logs/replay_summary.log', 'w').write('\n'.join(out) + '\n' + ('UNFINISHED/FAILED: %s\n' % bad if bad else 'all chunks finished with "all replayed"\n'))
print('\n'.join(out)); print('bad:', bad)
