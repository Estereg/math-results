#!/usr/bin/env python3
"""Block-level test for pure (L_k) patterns: blocks are units with two ports; known = junctions of X and X'.
A chain of block-level arrangements with steps <= k-1 proves the pattern for every shape at once."""
import itertools, collections, heapq, sys
from pure import signed_perms, breaks_all
from common import canon_pair

def junc(seq):
    out = set()
    for (a, sa), (b, sb) in zip(seq, seq[1:]):
        out.add(frozenset(((a, 'L' if sa == 1 else 'F'), (b, 'F' if sb == 1 else 'L'))))
    return frozenset(out)
def canon(seq):
    seq = tuple(seq); r = tuple((b, -s) for b, s in reversed(seq)); return min(seq, r)

def test(t, seq, kmax):
    X = tuple((b, 1) for b in range(t))
    known = junc(X) | junc(seq)
    V = {}
    for s in signed_perms(t):
        J = junc(s)
        if J <= known: V[canon(s)] = J
    Xc, Xpc = canon(X), canon(seq)
    dist = {Xc: 0}; q = [Xc]
    for z in q:
        for y in V:
            if y not in dist and len(V[z] - V[y]) <= kmax:
                dist[y] = dist[z] + 1; q.append(y)
    return dist.get(Xpc), len(V)

if __name__ == '__main__':
  for k in (2, 3, 4):
      t = k + 1; seen = {}; res = collections.Counter(); bad = []
      for seq in signed_perms(t):
          if not breaks_all(seq, t): continue
          A = [(b, 1) for b in range(t)]
          key = canon_pair(A, list(seq))
          if key in seen: continue
          seen[key] = test(t, seq, k - 1)
          res[seen[key][0] is not None] += 1
          if seen[key][0] is None: bad.append(seq)
      print('L%d: %d block patterns (all blocks with >= 2 vertices); closed at block level by L%d-chains: %d, not: %d' % (k, len(seen), k - 1, res[True], res[False]))
      if '-v' in sys.argv and k <= 3:
          for s in bad: print('    not closed:', s)
