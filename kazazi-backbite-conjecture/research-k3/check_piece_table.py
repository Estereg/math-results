#!/usr/bin/env python3
"""Check that the piece-level table (piece_level.py / piece_refine.py) specialises to a valid chain for EVERY one of
the 3304 root worlds: each piece arrangement is expanded to the items of the shape, and the resulting item chain is
checked with check_macro.check_leaf (junctions known, steps <= 3, from X to X')."""
import collections
import common
from gen_lemmas import classes, build
from piece_level import piece_test, class_facts
from piece_refine import solve
import check_macro
from common import all_classes

def items_of_piece(st):
    """items of a piece of shape st, in P direction: list of ('v'|'s', role)"""
    if st == 'X': return [('v', 'F')]
    out = []
    if 'F' in st: out.append(('v', 'F'))
    if 'S' in st: out.append(('s', 'S'))
    if 'L' in st: out.append(('v', 'L'))
    return out

def expand_units(units_seq, unit_items):
    """units_seq: list of (unit, reversed?); unit_items[unit] = list of item keys in P direction"""
    out = []
    for (u, r) in units_seq:
        its = unit_items[u]
        out += [(it, r) for it in (its[::-1] if r else its)]
    return out

def to_world_chain(w, Xexp, chain_exp, kinds_of):
    lab = {it: p for p, (it, r) in enumerate(Xexp)}
    xdir = {it: (-1 if r else 1) for (it, r) in Xexp}
    def conv(seq):
        return tuple((lab[it], ((-1 if r else 1) * xdir[it]) if kinds_of[it] == 's' else 1) for (it, r) in seq)
    return [conv(z) for z in chain_exp]

stats = collections.Counter()
cl = classes()
for ci, cls, store in all_classes():
    X, Xp, facts, uv = class_facts(cls)
    k = cls[0]
    c, ch = piece_test(cls)
    for st, t in store.items():
        w = t[1]
        kinds_of = {}
        piece_items = {}
        for j in range(k):
            its = [(j, role) for (kd, role) in items_of_piece(st[j])]
            for (kd, role) in items_of_piece(st[j]): kinds_of[(j, role)] = kd
            piece_items[j] = its
        if c is not None:
            unit_items = piece_items; chain = ch
        else:
            j = cls[2]           # the piece starting at the move target w = first(K_{cw+1}) has index cw
            if st[j] in ('X', 'F'):
                chain = solve(cls, single={j}); unit_items = piece_items
            else:
                chain = solve(cls, detach=[(j, 'F')])
                unit_items = {}
                for p in range(k):
                    if p < j: unit_items[p] = piece_items[p]
                    elif p == j:
                        unit_items[j] = piece_items[j][:1]; unit_items[j + 1] = piece_items[j][1:]
                    else: unit_items[p + 1] = piece_items[p]
            # the refined X: the units of piece j stay together, in P direction
        def lift(seq):          # piece-level X / X' -> unit level
            out = []
            for (p, r) in seq:
                if c is None and st[cls[2]] not in ('X', 'F') and p == cls[2]:
                    us = [p, p + 1]
                elif c is None and st[cls[2]] not in ('X', 'F') and p > cls[2]:
                    us = [p + 1]
                else:
                    us = [p]
                out += [(u, r) for u in (us[::-1] if r else us)]
            return out
        Xexp = expand_units(lift(X), unit_items)
        chain_exp = [expand_units(list(z), unit_items) for z in chain]
        wc = to_world_chain(w, Xexp, chain_exp, kinds_of)
        s = {'leaves': 0, 'steps': 0, 'maxstep': 0}
        check_macro.check_leaf(w, wc, 3, s)
        stats['roots'] += 1; stats['steps'] += s['steps']
print('piece table specialised and checked for every root world:', dict(stats))
