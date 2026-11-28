#!/usr/bin/env python3
"""Negative controls for the (L3) formalization. For each target module, writes an unmodified copy
(positive control) and a corrupted copy under scratch names in ./neg/, elaborates both with
`lake env lean`, records the outcome in neg.tsv, and deletes ./neg/ afterwards.
Usage: python3 -I neg.py [case ...]   (with cases: append those rows to neg.tsv)"""
import os, re, shutil, subprocess, time, shlex
here = os.path.dirname(os.path.abspath(__file__))
lean = os.path.normpath(os.path.join(here, '..', '..', 'lean'))
os.environ['PATH'] = os.path.expanduser('~/.elan/bin') + ':' + os.environ['PATH']
neg = os.path.join(here, 'neg')
os.makedirs(neg, exist_ok=True)

def src(rel):
    return open(os.path.join(lean, rel), encoding='utf-8').read()

def once(s, old, new):
    assert s.count(old) >= 1, old
    return s.replace(old, new, 1)

def cover_dup(s, ns, victim, donor):
    """replace certList entry `victim` by a copy of entry `donor` (and the matching proof in
    `valid`), so that the list misses one orbit but `valid` still typechecks"""
    lines = s.split('\n')
    ent = [i for i, l in enumerate(lines) if re.match(r'  \(\d, \[', l)]
    vi, di = ent[victim], ent[donor]
    lines[vi] = lines[di].rstrip(',]') + (',' if lines[vi].endswith(',') else ']')
    s = '\n'.join(lines)
    oks = re.findall(r'Kazazi\.L3Cert\.%s\.P\d\d\.ok\d+' % ns, s)
    pat = re.escape('⟨' + oks[victim] + ',')
    s = re.sub(pat, '⟨' + oks[donor] + ',', s, count=1)
    return s, lines[vi]

cases = []
import sys
ONLY = sys.argv[1:]
# 1. Theorem A table: one arrangement of the first chain (class ⟨3,1,2,0,0⟩)
s = src('Kazazi/L3/ClassesA.lean')
cases.append(('A-table', 'NegA', s, once(s, "[[(0,false),(1,false),(2,false)], [(1,false),(0,false),(2,false)]]",
                                       "[[(0,false),(1,false),(2,false)], [(1,true),(0,false),(2,false)]]"),
              'tableA chain of class <3,1,2,0,0>: (1,false) -> (1,true)'))
# 2. Theorem A completeness: drop class ⟨3,1,2,0,0⟩ from the table
cases.append(('A-complete', 'NegAc', s, re.sub(r"  \(⟨3, 1, 2, 0, 0⟩, [^\n]*\n", '', s, count=1),
              'delete the tableA entry of class <3,1,2,0,0>'))
# 3. step certificate, move leaf (Step1)
s = src('Kazazi/L3Cert/Step1/P00.lean')
cases.append(('Step1-moves', 'NegS1', s, once(s, ".moves [] [.bb true 2]) (.cons (.moves [] [.bb true 3])",
                                            ".moves [] [.bb true 3]) (.cons (.moves [] [.bb true 3])"),
              'Step1.P00 t2: backbite target 2 -> 3'))
# 4. step certificate, chain leaf (Step2D, sub-certificate c0)
s = src('Kazazi/L3Cert/Step2D/P00.lean')
# (a flag flip on a point item is a semantic no-op and is rightly accepted; see Diag2D.lean)
m = re.search(r'\(\.chain \[\[[^\n]*?\], (\[\(1,false\),\(0,false\),\(5,false\))', s)
bad = s[:m.start(1)] + '[(5,false),(0,false),(1,false)' + s[m.end(1):]
cases.append(('Step2D-chain', 'NegS2', s, bad, 'Step2D.P00 c0: a chain arrangement with items 1 and 5 swapped (invalid junction)'))
# 5. cover (Step1): entry 3 replaced by a copy of entry 1
s = src('Kazazi/L3Cert/Step1/Index.lean')
b, newl = cover_dup(s, 'Step1', 3, 1)
cases.append(('Step1-cover', 'NegC1', s, b, 'Step1 certList entry 3 (2,[(0,true),(1,false)]) -> duplicate of entry 1'))
# 6. cover (Step3D): the last entry replaced by a copy of the first t=4 entry
s = src('Kazazi/L3Cert/Step3D/Index.lean')
b, newl = cover_dup(s, 'Step3D', 220, 29)
cases.append(('Step3D-cover', 'NegC3', s, b, 'Step3D certList entry 220 (last t=4 orbit) -> duplicate of entry 29'))

def run(path):
    t0 = time.time()
    # LEAN_WRAP: optional command prefix, e.g. 'flock <lockfile> systemd-run --user --scope -q -p MemoryMax=7G'
    p = subprocess.run(shlex.split(os.environ.get('LEAN_WRAP', '')) + ['lake', 'env', 'lean', path],
                       cwd=lean, capture_output=True, text=True)
    out = (p.stdout + p.stderr)
    errs = [l for l in out.split('\n') if ': error' in l]
    return p.returncode, time.time() - t0, errs, out

with open(os.path.join(here, 'neg.tsv'), 'a' if ONLY else 'w') as f:
    f.write('case\tcorruption\tcopy\texit\tseconds\tfirst error\n')
    for name, stem, good, bad, desc in cases:
        assert good != bad, name
        if ONLY and name not in ONLY: continue
        for tag, text in (('unmodified', good), ('corrupted', bad)):
            p = os.path.join(neg, f'{stem}_{tag}.lean')
            open(p, 'w', encoding='utf-8').write(text)
            code, dt, errs, out = run(p)
            e = errs[0].split(os.sep)[-1][:400] if errs else ''
            if errs:
                # include the next line of the message for context
                lines = out.split('\n'); i = lines.index(errs[0])
                e += ' ' + ' '.join(lines[i+1:i+3])[:300]
            f.write(f'{name}\t{desc}\t{tag}\t{code}\t{dt:.0f}\t{e}\n'); f.flush()
shutil.rmtree(neg)
