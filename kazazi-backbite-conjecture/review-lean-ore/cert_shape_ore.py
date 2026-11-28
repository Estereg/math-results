#!/usr/bin/env python3
"""Ore version (adapted from review-lean/cert_shape.py). Whitelist check of the generated certificate modules lean/Kazazi/KLCertsOre/K??.lean.
Every non-blank line outside the header comment must match one of the patterns below:
data definitions (World, Cert, CD, NTree, List World), `v_i : Valid x_i` proved by
`check_sound hyps (by simp) c_i x_i (by decide +kernel)`, `shapes_valid` by case split, and
`ok : Valid (toWorld (gworld d))` by `checkN_valid ... (by decide +kernel) (by decide +kernel)`.
Also checks that the class `d` of file Kxx is the xx-th entry of classList.
usage: python3 -I cert_shape.py LEANDIR"""
import pathlib, re, sys
root = pathlib.Path(sys.argv[1])
cls = re.search(r'def classListOre : List CD := \[(.*)\]', (root/'Kazazi/KL/ClassesOre.lean').read_text()).group(1)
classes = re.findall(r'⟨(\d+), (\d+), (\d+), (\d+), (\d+)⟩', cls)
ID = r'[A-Za-z_][A-Za-z0-9_]*'
PAT = [r'import Kazazi\.KL\.ClassWorld', r'import Kazazi\.Ore\.Calc',
       r'namespace Kazazi\.KLCertsOre\.K\d\d', r'end Kazazi\.KLCertsOre\.K\d\d',
       r'open Kazazi\.Calc Kazazi\.KL',
       r'def x\d+ : World := \{ kinds := \[[a-z,]*\], xp := \[[\d(),a-z]*\], E := \[[\d(),a-z]*\], NE := \[[\d(),a-z]*\] \}',
       r'def c\d+ : Cert := [\[\]\(\)\.a-zA-Z0-9 ,]*',
       r'theorem v\d+ : ValidOre x\d+ :=',
       r'  checkOre_sound \[(x\d+(, x\d+)*)?\] \((by simp|by intro H hH; simp only \[List\.mem_cons, List\.mem_nil_iff, or_false\] at hH; rcases hH with rfl( \| rfl)*; exacts \[v\d+(, v\d+)*\])\) c\d+ x\d+ \(by decide \+kernel\)',
       r'def d : CD := ⟨\d+, \d+, \d+, \d+, \d+⟩',
       r'def shapes : List World := \[[x\d, ]*\]',
       r'theorem shapes_valid : ∀ H ∈ shapes, ValidOre H := by', r'  intro H hH',
       r'  simp only \[shapes, List\.mem_cons, List\.mem_nil_iff, or_false\] at hH',
       r'  rcases hH with rfl( \| rfl)*', r'  · exact v\d+',
       r'def top : NTree := [\(\)\.a-z0-9 ]*',
       r'theorem ok : ValidOre \(toWorld \(gworld d\)\) :=',
       r'  checkNOre_valid shapes shapes_valid top _ \(by decide \+kernel\) \(by decide \+kernel\)']
PAT = [re.compile(p + r'\Z') for p in PAT]
bad = 0; nthm = 0; hypsets = set()
for f in sorted((root/'Kazazi/KLCertsOre').glob('K*.lean')):
    src = f.read_text()
    src = re.sub(r'/-.*?-/', '', src, count=1, flags=re.S)       # header doc comment
    assert '/-' not in src and '--' not in src, f
    for ln in src.splitlines():
        if not ln.strip(): continue
        if not any(p.match(ln) for p in PAT):
            print(f'{f.name}: unexpected line: {ln[:160]}'); bad = 1
        m = re.match(r'  checkOre_sound \[([^\]]*)\]', ln)
        if m: hypsets.add(m.group(1).count('x')); nthm += 1
    idx = int(f.stem[1:])
    d = re.search(r'def d : CD := ⟨(\d+), (\d+), (\d+), (\d+), (\d+)⟩', src).groups()
    if d != classes[idx]: print(f'{f.name}: class {d} != classListOre[{idx}] {classes[idx]}'); bad = 1
    # every v_i used in a hyps list of a later theorem must be defined earlier
    defined = []
    for m in re.finditer(r'theorem (v\d+) : ValidOre (x\d+) :=\n  checkOre_sound \[([^\]]*)\] \((by simp|.*?exacts \[([^\]]*)\])\) (c\d+) (x\d+)', src):
        v, x, hy, _, ex, c, x2 = m.groups()
        assert x == x2 and v[1:] == x[1:] == c[1:], (f, v, x, c, x2)
        hx = re.findall(r'x(\d+)', hy); hv = re.findall(r'v(\d+)', ex or '')
        assert hx == hv, (f, v, hx, hv)
        for h in hv: assert 'v' + h in defined, (f, v, h)
        defined.append(v)
    nv = len(re.findall(r'^theorem v\d+', src, flags=re.M))
    assert nv == len(defined), (f, nv, len(defined))
print(f'{len(classes)} classes, {nthm} checkOre_sound theorems, hyps-list sizes seen: {sorted(hypsets)}')
sys.exit(bad)
