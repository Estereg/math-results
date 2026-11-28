#!/usr/bin/env python3
"""Orbits of the 84 piece-level class worlds (X, X', hypotheses) under the symmetries of the claim X ~ X':
reversal of X, reversal of X', exchange of X and X' (relabelling the pieces)."""
import common
from gen_lemmas import classes
from piece_level import class_facts
def canon(X, Xp, facts):
    best = None
    def rv(s): return [(j, not r) for (j, r) in reversed(s)]
    for (B, O) in ((X, Xp), (rv(X), Xp), (Xp, X), (rv(Xp), X)):
        lab = {j: p for p, (j, r) in enumerate(B)}; fl = {j: r for (j, r) in B}
        def port(p):
            j, e = p
            if fl[j]: e = 'L' if e == 'F' else 'F'
            return (lab[j], e)
        Os = []
        for OO in (O, rv(O)):
            Os.append(tuple((lab[j], r != fl[j]) for (j, r) in OO))
        F = tuple(sorted(tuple(sorted((port(a), port(b)))) for (a, b) in facts))
        c = (min(Os), F)
        if best is None or c < best: best = c
    return best
orb = {}
for ci, cls in enumerate(classes()):
    X, Xp, facts, uv = class_facts(cls)
    facts = [f for f in facts if f[0] != f[1]]
    # facts implied by X / X' junctions are redundant for the claim; keep only the others
    orb.setdefault(canon(X, Xp, facts), []).append(ci)
print('84 classes -> %d orbits under reversal / exchange of X and X\'' % len(orb))
print('orbit sizes:', sorted(len(v) for v in orb.values()))
