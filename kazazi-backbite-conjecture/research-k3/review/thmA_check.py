#!/usr/bin/env python3
"""Independent vertex-level check of Theorem A (research-k3/REPORT.md §3).

Written for this review from the definitions in review2/REVIEW.md §1a and proof/PROOF.md §2-§3.
Imports nothing from proof/ or research-k3/.  The only input is the text table tables/KL_piece_chains.txt.

For every abstract configuration (n, m, j, c1, c2) with 3 <= n <= NMAX (and random ones with larger n):
  * build P = (1..n), u = m, v = m+1, the move P', the exits X = E_c1(P), X' = E_c2(P') by the formulas of §2,
  * build the graph H whose edges are exactly the hypotheses H0-H3 (any F satisfying the hypotheses contains H),
    and skip the configuration if a hypothesis is a loop or the pair uv (no such configuration exists),
  * compute the class (k; e, cw, c1, c2) and the piece lengths from the marked boundaries,
  * take the chain of the table for this class (for classes 60,61,82,83 the sub-case chosen by |K_{cw+1}|),
    instantiate it with the actual vertex sequences of the pieces, and check:
      - every arrangement is a Hamiltonian path of H (hence of every F satisfying the hypotheses),
      - the chain starts at X and ends at X' (paths up to reversal),
      - consecutive arrangements differ in <= 3 edges, the chain has <= 4 arrangements.
"""
import re, sys, random, collections, itertools

TABLE = '../tables/KL_piece_chains.txt'

def parse_table(fn):
    plain = {}; refined = {}
    lines = open(fn).read().split('\n')
    i = 0
    while i < len(lines):
        L = lines[i]
        m = re.match(r'^\s*(\d+) \((\d), (\d), (\d), (\d), (\d)\) \((\d), (\d), (\d)\) : (.*)$', L)
        if m:
            ci = int(m.group(1)); cls = tuple(int(m.group(t)) for t in range(2, 7))
            prof = tuple(int(m.group(t)) for t in range(7, 10))
            arrs = []
            for part in m.group(10).split(' -> '):
                toks = part.strip()[1:-1].split()
                arrs.append([(int(t[1:].rstrip("'")) - 1, t.endswith("'")) for t in toks])
            plain[cls] = (ci, prof, arrs); i += 1; continue
        m = re.match(r'^\s*(\d+) \((\d), (\d), (\d), (\d), (\d)\) : no piece-level chain; refined:$', L)
        if m:
            ci = int(m.group(1)); cls = tuple(int(m.group(t)) for t in range(2, 7))
            sub = {}
            for t in (1, 2):
                M = lines[i + t]
                key = 'one' if '= 1:' in M else 'more'
                body = M.split(':', 1)[1]
                arrs = []
                for part in body.split(' -> '):
                    arrs.append([(int(a), b == 'True') for a, b in re.findall(r'\((\d+), (True|False)\)', part)])
                sub[key] = arrs
            refined[cls] = (ci, sub); i += 3; continue
        i += 1
    return plain, refined

def exit_of(S, mm, c, n):
    """S: vertex list (1-based positions), roles ubar=S[mm-1], vbar=S[mm]. Returns (path, conditions) or None."""
    ub, vb = S[mm - 1], S[mm]
    p = lambda i: S[i - 1]
    if c == mm: return None
    if c < mm:
        conds = [(vb, p(c + 1))] + ([(ub, p(c))] if c >= 1 else [])
        path = S[:c] + S[c:mm][::-1] + S[mm:]
    else:
        conds = [(ub, p(c))] + ([(vb, p(c + 1))] if c <= n - 1 else [])
        path = S[:mm] + S[mm:c][::-1] + S[c:]
    return path, conds

def config(n, m, j, c1, c2):
    P = list(range(1, n + 1)); u, v = m, m + 1
    if not (1 <= m <= n - 1 and 2 <= j <= n and j != m + 1): return None
    Pp = P[:j - 1][::-1] + P[j - 1:]
    mp = [t for t in range(1, n) if {Pp[t - 1], Pp[t]} == {u, v}]
    assert len(mp) == 1; mp = mp[0]
    if c1 == m or c2 == mp: return None
    X, cond1 = exit_of(P, m, c1, n)
    Xp, cond2 = exit_of(Pp, mp, c2, n)
    hyp = [(P[t], P[t + 1]) for t in range(n - 1) if t + 1 != m] + [(1, j)] + cond1 + cond2
    H = set()
    for (a, b) in hyp:
        if a == b or {a, b} == {u, v}: return 'impossible'
        H.add(frozenset((a, b)))
    return dict(P=P, Pp=Pp, X=X, Xp=Xp, H=H, mp=mp)

def edges(path): return {frozenset(t) for t in zip(path, path[1:])}
def is_hp(path, n, H): return sorted(path) == list(range(1, n + 1)) and edges(path) <= H
def same(a, b): return a == b or a == b[::-1]

def classify(n, m, j, c1, c2):
    marked = {m, j - 1}
    if 1 <= c1 <= n - 1: marked.add(c1)
    # P'-boundary t -> P-boundary: j-1-t for t<j-1, t for t>j-1, (t = j-1 is the new junction p1|pj)
    if c2 < j - 1: c2s = j - 1 - c2
    elif c2 > j - 1: c2s = c2
    else: c2s = None
    if c2s is not None and 1 <= c2s <= n - 1: marked.add(c2s)
    B = [0] + sorted(marked) + [n]
    k = len(B) - 1
    lens = [B[t + 1] - B[t] for t in range(k)]
    pieces = [list(range(B[t] + 1, B[t + 1] + 1)) for t in range(k)]
    e = B.index(m); cw = B.index(j - 1); i1 = B.index(c1)
    # P' as pieces: K_cw^R..K_1^R, K_{cw+1}..K_k ; boundary s of that piece sequence
    seqp = [(t, True) for t in reversed(range(cw))] + [(t, False) for t in range(cw, k)]
    cum = [0]
    for (t, r) in seqp: cum.append(cum[-1] + lens[t])
    i2 = cum.index(c2)
    return (k, e, cw, i1, i2), pieces, lens

def inst(arr, units):
    out = []
    for (t, r) in arr:
        out += units[t][::-1] if r else units[t]
    return out

def check_one(n, m, j, c1, c2, plain, refined, stats):
    C = config(n, m, j, c1, c2)
    if C is None: return
    if C == 'impossible': stats['impossible'] += 1; return
    X, Xp, H = C['X'], C['Xp'], C['H']
    assert is_hp(X, n, H) and is_hp(Xp, n, H), 'exit is not a path of H'
    cls, pieces, lens = classify(n, m, j, c1, c2)
    stats['configs'] += 1
    stats['dXXp=%d' % len(edges(X) - edges(Xp))] += 1
    if cls in plain:
        ci, prof, arrs = plain[cls]; units = pieces; tag = (ci, 'plain')
    elif cls in refined:
        ci, sub = refined[cls]; cw = cls[2]
        if lens[cw] == 1:
            arrs = sub['one']; units = pieces; tag = (ci, 'one')
        else:
            arrs = sub['more']; K = pieces[cw]
            units = pieces[:cw] + [K[:1], K[1:]] + pieces[cw + 1:]; tag = (ci, 'more')
    else:
        raise AssertionError('class %s of config %s not in table' % (cls, (n, m, j, c1, c2)))
    stats['used:%d:%s' % tag] += 1
    chain = [inst(a, units) for a in arrs]
    ok = (len(chain) <= 4 and same(chain[0], X) and same(chain[-1], Xp)
          and all(is_hp(z, n, H) for z in chain)
          and all(len(edges(a) - edges(b)) <= 3 for a, b in zip(chain, chain[1:])))
    if not ok:
        stats['FAIL'] += 1
        if stats['FAIL'] <= 5: print('FAIL', (n, m, j, c1, c2), cls, lens, tag)
        return
    stats['ok'] += 1
    stats['maxsteps'] = max(stats['maxsteps'], len(chain) - 1)
    stats.setdefault('classes', set()).add(cls)
    # shape signature: per piece, min(length,3) -- determines which ports coincide
    stats.setdefault('shapes', set()).add((cls, tuple(min(l, 3) for l in lens)))

if __name__ == '__main__':
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 15
    plain, refined = parse_table(TABLE)
    print('table: %d plain chains, %d refined classes (%d chains)' % (len(plain), len(refined), 2 * len(refined)))
    stats = collections.Counter(); stats['maxsteps'] = 0
    for n in range(3, NMAX + 1):
        for m in range(1, n):
            for j in range(2, n + 1):
                for c1 in range(0, n + 1):
                    for c2 in range(0, n + 1):
                        check_one(n, m, j, c1, c2, plain, refined, stats)
    cl = stats.pop('classes'); sh = stats.pop('shapes')
    print('exhaustive n<=%d:' % NMAX, {k: v for k, v in sorted(stats.items()) if not k.startswith('used')})
    used = sorted(k for k in stats if k.startswith('used'))
    print('distinct classes realised: %d; table classes: %d; all table chains used: %d of %d' % (
        len(cl), len(plain) + len(refined), len(used), len(plain) + 2 * len(refined)))
    print('classes realised == table classes:', cl == set(plain) | set(refined))
    print('(class, min(len,3)-vector) signatures checked:', len(sh))
    # random large configurations (long pieces)
    rs = collections.Counter(); rs['maxsteps'] = 0
    rng = random.Random(1)
    for _ in range(200000):
        n = rng.randint(16, 60)
        check_one(n, rng.randint(1, n - 1), rng.randint(2, n), rng.randint(0, n), rng.randint(0, n), plain, refined, rs)
    rs.pop('classes', None); rs.pop('shapes', None)
    print('random 16<=n<=60:', {k: v for k, v in sorted(rs.items()) if not k.startswith('used')})
