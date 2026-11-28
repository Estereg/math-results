#!/usr/bin/env python3
"""Generators of tight Dirac graphs (min degree exactly ceil(n/2)) in graph6, for refutation attempts.
usage: gen.py family n [count] [seed]
families: rand (random edge-minimal Dirac graph by greedy edge deletion from a random dense graph),
          reg (random ceil(n/2)-regular via switch chain; n*ceil(n/2) must be even),
          struct (a list of structured tight graphs)"""
import sys, random, itertools

def g6(n, adj):
    bits = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if (adj[i] >> j) & 1 else 0)
    while len(bits) % 6: bits.append(0)
    s = chr(n + 63)
    for k in range(0, len(bits), 6):
        v = 0
        for b in bits[k:k+6]: v = v * 2 + b
        s += chr(v + 63)
    return s

def from_edges(n, edges):
    adj = [0] * n
    for a, b in edges:
        if a != b:
            adj[a] |= 1 << b; adj[b] |= 1 << a
    return adj

def deg(adj): return [bin(a).count('1') for a in adj]

def minimalize(n, adj, rng):
    """greedily delete edges whose both ends have degree > ceil(n/2)"""
    d = (n + 1) // 2
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if adj[i] >> j & 1]
    rng.shuffle(edges)
    dg = deg(adj)
    for (i, j) in edges:
        if dg[i] > d and dg[j] > d:
            adj[i] &= ~(1 << j); adj[j] &= ~(1 << i); dg[i] -= 1; dg[j] -= 1
    return adj

def rand_minimal(n, rng, p=None):
    d = (n + 1) // 2
    while True:
        pp = p if p is not None else rng.uniform(0.5, 0.9)
        adj = from_edges(n, [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < pp])
        if min(deg(adj)) >= d:
            return minimalize(n, adj, rng)

def rand_regular(n, rng, steps=None):
    d = (n + 1) // 2
    assert n * d % 2 == 0
    # start from circulant, do random double-edge switches
    edges = set()
    for i in range(n):
        for s in range(1, d // 2 + 1):
            edges.add(tuple(sorted((i, (i + s) % n))))
        if d % 2: edges.add(tuple(sorted((i, (i + n // 2) % n))))
    edges = list(edges); es = set(edges)
    for _ in range(steps or 40 * len(edges)):
        i, j = rng.randrange(len(edges)), rng.randrange(len(edges))
        if i == j: continue
        a, b = edges[i]; c, e = edges[j]
        if rng.random() < 0.5: c, e = e, c
        if len({a, b, c, e}) < 4: continue
        n1 = tuple(sorted((a, c))); n2 = tuple(sorted((b, e)))
        if n1 in es or n2 in es: continue
        es.discard(edges[i]); es.discard(edges[j]); es.add(n1); es.add(n2)
        edges[i] = n1; edges[j] = n2
    return from_edges(n, edges)

def structured(n):
    out = []
    d = (n + 1) // 2
    if n % 2 == 0:
        m = n // 2
        # K_{m,m}
        out.append(("Kmm", from_edges(n, [(i, m + j) for i in range(m) for j in range(m)])))
        # two K_{m+1} sharing 2 vertices (0,1), minus edge 01
        A = [0, 1] + list(range(2, m + 1)); B = [0, 1] + list(range(m + 1, n))
        e = [(a, b) for S in (A, B) for a in S for b in S if a < b and (a, b) != (0, 1)]
        out.append(("2cliques", from_edges(n, e)))
        # prism K_m x K_2
        e = [(i, j) for i in range(m) for j in range(i + 1, m)] + [(m + i, m + j) for i in range(m) for j in range(i + 1, m)] + [(i, m + i) for i in range(m)]
        out.append(("prism", from_edges(n, e)))
        # K_{m,m} minus perfect matching plus perfect matchings inside parts (m even)
        if m % 2 == 0:
            e = [(i, m + j) for i in range(m) for j in range(m) if i != j] + [(2 * i, 2 * i + 1) for i in range(m // 2)] + [(m + 2 * i, m + 2 * i + 1) for i in range(m // 2)]
            out.append(("Kmm-M+M", from_edges(n, e)))
        # K_{m,m} minus 2-factor (cycle) plus cycles inside parts
        if m >= 5:
            e = [(i, m + j) for i in range(m) for j in range(m) if (j - i) % m not in (0, 1)] + [(i, (i + 1) % m) for i in range(m)] + [(m + i, m + (i + 1) % m) for i in range(m)]
            out.append(("Kmm-C+C", from_edges(n, e)))
        # two K_m minus perfect matching (m even) + 2-regular bipartite between
        if m % 2 == 0:
            e = [(i, j) for i in range(m) for j in range(i + 1, m) if not (j == i + 1 and i % 2 == 0)]
            e += [(m + i, m + j) for (i, j) in list(e)]
            e += [(i, m + i) for i in range(m)] + [(i, m + (i + 1) % m) for i in range(m)]
            out.append(("2(Km-M)+C", from_edges(n, e)))
        # circulants of degree m
        for trial in range(6):
            rng = random.Random(1000 + trial)
            S = set()
            if m % 2: S.add(m)
            cand = list(range(1, m)); rng.shuffle(cand)
            for s in cand:
                if len(S) + 2 <= m: S.add(s); S.add(n - s)
            if len(S) == m:
                e = [(i, (i + s) % n) for i in range(n) for s in S]
                out.append(("circ%s" % sorted(x for x in S if x <= m), from_edges(n, [tuple(sorted(x)) for x in e])))
        # blow-up: lexicographic C_4-like: K_{m,m} with one side split into two cliques, other side degree fix
        # complete bipartite between X and Y minus a k-regular bipartite graph, plus k-regular graphs inside X and Y
        for k in (2, 3):
            if m > 2 * k + 1:
                e = [(i, m + j) for i in range(m) for j in range(m) if (j - i) % m >= k]
                for s in range(1, k // 2 + 1):
                    e += [(i, (i + s) % m) for i in range(m)] + [(m + i, m + (i + s) % m) for i in range(m)]
                if k % 2 and m % 2 == 0:
                    e += [(i, i + m // 2) for i in range(m // 2)] + [(m + i, m + i + m // 2) for i in range(m // 2)]
                adj = from_edges(n, [tuple(sorted(x)) for x in e])
                if min(deg(adj)) >= d: out.append(("Kmm-%dreg" % k, adj))
    else:
        m = (n - 1) // 2  # degree m+1
        # two K_{m+2}... sharing 3 vertices? sizes: each vertex needs degree >= m+1: cliques of size m+2 sharing 3 -> n = 2m+1
        A = [0, 1, 2] + list(range(3, m + 2)); B = [0, 1, 2] + list(range(m + 2, n))
        e = [(a, b) for S in (A, B) for a in S for b in S if a < b and not (a < 3 and b < 3)]
        out.append(("2cliques3", from_edges(n, e)))
        # K_{m,m+1} plus a perfect-ish structure in the big side: big side needs one more edge each
        e = [(i, m + j) for i in range(m) for j in range(m + 1)] + [(m + i, m + (i + 1) % (m + 1)) for i in range(m + 1)]
        out.append(("Km,m+1+C", from_edges(n, e)))
        e = [(i, m + j) for i in range(m) for j in range(m + 1)] + [(m + 2 * i, m + 2 * i + 1) for i in range((m + 1) // 2)]
        adj = from_edges(n, e)
        if min(deg(adj)) >= d: out.append(("Km,m+1+M", adj))
    return out

if __name__ == "__main__":
    fam = sys.argv[1]; n = int(sys.argv[2])
    cnt = int(sys.argv[3]) if len(sys.argv) > 3 else 10
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    rng = random.Random(seed)
    if fam == "rand":
        for _ in range(cnt): print(g6(n, rand_minimal(n, rng)))
    elif fam == "reg":
        for _ in range(cnt): print(g6(n, rand_regular(n, rng)))
    elif fam == "struct":
        for name, adj in structured(n):
            assert min(deg(adj)) >= (n + 1) // 2, name
            sys.stderr.write(name + "\n")
            print(g6(n, minimalize(n, adj, rng)))
