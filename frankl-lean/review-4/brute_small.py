"""Review-4 brute-force checks for FranklSmall and the transfer construction.

Independent of the repository code: sets are bitmasks, families are Python sets of masks.

Checks:
  five   : hwr_of_card_le_five, the case without members of size 1 or 2, on 5 points: for every
           union-closed F whose nonempty members have size >= 3 (with or without the empty set),
           and EVERY nonempty member M of minimum size, the uniform weight on M has nonnegative
           imbalance on every up-set. Also the paper's case analysis (|M| = 3: at most 3 negative
           members, each with c = -1). Negative control: a non-minimal M must fail somewhere.
  five_lp: on <= 4 points, HW exists for every union-closed nontrivial family (exact search over
           the candidate weights the Lean proof uses: small-member certificate or uniform on a
           minimal member), and on 5 points for a random sample, using the full up-set list.
  block  : block power sets: 2^r members, each point in exactly half, imbalance 0 for random w,
           HW with w uniform on one block.
  cyc5   : the Z/5 example of ADDENDA section 5.
  match  : matching_iff_dominates on random families on 3 and 4 points.
  cube   : card / frequency formulas of the cube extension of a product family (card_transferAux,
           card_filter_old, two_mul_card_filter_new) on tiny parameters.
"""
import itertools
import random
import sys
from fractions import Fraction


def popcount(x):
    return bin(x).count("1")


def union_closed(F):
    return all((a | b) in F for a in F for b in F)


def upsets(F):
    """All up-sets of F (as frozensets), by inclusion/exclusion in decreasing-size order."""
    mem = sorted(F, key=lambda s: -popcount(s))
    sup = {a: [b for b in F if b != a and (a & b) == a] for a in F}
    out = []

    def rec(i, chosen):
        if i == len(mem):
            out.append(frozenset(chosen))
            return
        a = mem[i]
        rec(i + 1, chosen)  # exclude a
        if all(b in chosen for b in sup[a]):
            chosen.add(a)
            rec(i + 1, chosen)
            chosen.remove(a)

    rec(0, set())
    return out


def imb(V, w):
    """sum_{A in V} (2 w(A) - 1) with w a dict point -> Fraction."""
    tot = Fraction(0)
    for A in V:
        wa = sum((w.get(i, 0) for i in range(32) if A >> i & 1), Fraction(0))
        tot += 2 * wa - 1
    return tot


def cM(M, A):
    return 2 * popcount(A & M) - popcount(M)


def check_five():
    n = 5
    big = [s for s in range(1 << n) if popcount(s) >= 3]
    fams = 0
    max_neg_members = 0
    for mask in range(1, 1 << len(big)):
        G = {big[i] for i in range(len(big)) if mask >> i & 1}
        if not union_closed(G):
            continue
        for with_empty in (False, True):
            F = set(G) | ({0} if with_empty else set())
            fams += 1
            ups = upsets(F)
            nonempty = [A for A in F if A]
            m = min(popcount(A) for A in nonempty)
            mins = [A for A in nonempty if popcount(A) == m]
            for M in mins:
                for V in ups:
                    s = sum(cM(M, A) for A in V)
                    assert s >= 0, ("five fails", sorted(F), M, sorted(V))
                negs = [A for A in nonempty if cM(M, A) < 0]
                if m >= 4:
                    assert not negs
                if m == 3:
                    assert len(negs) <= 3 and all(cM(M, A) == -1 for A in negs)
                max_neg_members = max(max_neg_members, len(negs))
    print(f"five: {fams} UC families on 5 points with nonempty members of size >= 3 "
          f"(with/without empty set); every minimal M works; max #negative members = "
          f"{max_neg_members}")
    # Observation: with members of size 2 allowed (20000 random 5-point families), the uniform
    # weight on a minimal member never failed either, so the hypothesis "no member of size 1 or 2"
    # is a proof device, not a sharp boundary.
    # Negative control: the same up-set check rejects the point mass at a point of M (cM replaced
    # by 2*[x in A] - 1) in some family, so the check can fail.
    rejected = 0
    for mask in range(1, 1 << len(big)):
        G = {big[i] for i in range(len(big)) if mask >> i & 1}
        if not union_closed(G):
            continue
        F = G | {0}
        nonempty = [A for A in F if A]
        m = min(popcount(A) for A in nonempty)
        M = min(A for A in nonempty if popcount(A) == m)
        x = min(i for i in range(n) if M >> i & 1)
        if any(sum(2 * (A >> x & 1) - 1 for A in V) < 0 for V in upsets(F)):
            rejected += 1
    assert rejected > 0, "negative control found no failure"
    print(f"five (control): the point mass at a point of M is rejected in {rejected} families")


def certificate_exists(F, n):
    """Try the weights of the Lean proof; return True if one satisfies HW on all up-sets."""
    ups = upsets(F)
    nonempty = [A for A in F if A]
    cands = []
    # uniform weights on each nonempty member (covers the minimal-member certificate)
    for M in nonempty:
        k = popcount(M)
        cands.append({i: Fraction(1, k) for i in range(n) if M >> i & 1})
    # point masses and two-point weights (local certificates for members of size 1 or 2)
    for i in range(n):
        cands.append({i: Fraction(1)})
    for i, j in itertools.combinations(range(n), 2):
        cands.append({i: Fraction(1, 2), j: Fraction(1, 2)})
    for w in cands:
        if all(imb(V, w) >= 0 for V in ups):
            return True
    return False


def check_five_lp(samples=3000, seed=1):
    n = 4
    allsets = list(range(1 << n))
    count = 0
    for mask in range(1, 1 << (1 << n)):
        F = {s for s in allsets if mask >> s & 1}
        if not any(F) or not union_closed(F):
            continue
        count += 1
        assert certificate_exists(F, n), ("no certificate", sorted(F))
    print(f"five_lp: all {count} labelled nontrivial UC families on 4 points have an HW "
          f"certificate among (uniform on a member, point mass, two-point uniform)")
    rng = random.Random(seed)
    n = 5
    got = 0
    while got < samples:
        gens = rng.sample(range(1, 1 << n), rng.randint(1, 6))
        F = set(gens)
        changed = True
        while changed:
            changed = False
            for a in list(F):
                for b in list(F):
                    if (a | b) not in F:
                        F.add(a | b)
                        changed = True
        if rng.random() < 0.5:
            F.add(0)
        got += 1
        assert certificate_exists(F, n), ("no certificate", sorted(F))
    print(f"five_lp: {samples} random UC families on 5 points have such a certificate")


def check_block(seed=2):
    rng = random.Random(seed)
    for trial in range(200):
        n = rng.randint(1, 7)
        pts = list(range(n))
        rng.shuffle(pts)
        r = rng.randint(1, min(n, 4))
        cuts = sorted(rng.sample(range(1, n), r - 1)) if r > 1 else []
        blocks, prev = [], 0
        for c in cuts + [n]:
            blocks.append(sum(1 << p for p in pts[prev:c]))
            prev = c
        F = set()
        for I in range(1 << r):
            s = 0
            for j in range(r):
                if I >> j & 1:
                    s |= blocks[j]
            F.add(s)
        assert len(F) == 2 ** r
        assert union_closed(F)
        for x in range(n):
            assert 2 * sum(1 for A in F if A >> x & 1) == len(F)
        raw = [Fraction(rng.randint(-5, 9)) for _ in range(n)]
        tot = sum(raw)
        if tot == 0:
            continue
        w = {i: raw[i] / tot for i in range(n)}
        assert imb(F, w) == 0
        B1 = blocks[0]
        k = popcount(B1)
        wu = {i: Fraction(1, k) for i in range(n) if B1 >> i & 1}
        for V in upsets(F):
            assert imb(V, wu) >= 0
    print("block: 200 random block power sets: |F| = 2^r, each point in half, imbalance 0 for "
          "arbitrary signed w summing to 1, HW with uniform weight on a block")


def has_matching(F, U):
    F = sorted(F)
    idx = {a: i for i, a in enumerate(F)}
    adj = [[idx[b] for b in F if (a | b) == U] for a in F]
    match = [-1] * len(F)

    def aug(u, seen):
        for v in adj[u]:
            if v in seen:
                continue
            seen.add(v)
            if match[v] < 0 or aug(match[v], seen):
                match[v] = u
                return True
        return False

    return all(aug(u, set()) for u in range(len(F)))


def upsets_of_cube(n):
    full = set(range(1 << n))
    return upsets(full)


def check_cyc5():
    n = 5
    U = (1 << n) - 1

    def rot(s):
        return sum(1 << ((i + 1) % n) for i in range(n) if s >> i & 1)

    gens = {(1 << i) | (1 << ((i + 1) % n)) for i in range(n)}
    F = set(gens)
    changed = True
    while changed:
        changed = False
        for a in list(F):
            for b in list(F):
                if (a | b) not in F:
                    F.add(a | b)
                    changed = True
    lean_def = {A for A in range(1, 1 << n)
                if all((A >> ((x + 1) % n) & 1) or (A >> ((x - 1) % n) & 1)
                       for x in range(n) if A >> x & 1)}
    assert F == lean_def, "union-closure of translates differs from the Lean definition"
    assert len(F) == 16 and union_closed(F) and all(rot(A) in F for A in F)
    V = {A for A in F if (A & 0b11) == 0b11}
    assert len(V) == 7
    assert all(B in V for A in V for B in F if (A & B) == A)
    miss3 = sum(1 for A in V if not A >> 3 & 1)
    assert miss3 == 4
    # brute force over all 7! bijections
    Vl = sorted(V)
    found = any(all((Vl[i] | Vl[p[i]]) == U for i in range(7))
                for p in itertools.permutations(range(7)))
    assert not found and not has_matching(V, U)
    assert has_matching(F, U), "the whole family should have the matching (observation)"
    # how common is the failure among the up-sets of cyc5?
    ups = [W for W in upsets(F) if W]
    fail = sum(1 for W in ups if not has_matching(W, U))
    freq_fail = sum(1 for W in ups
                    if any(2 * sum(1 for A in W if A >> x & 1) < len(W) for x in range(n)))
    assert fail >= freq_fail
    print(f"cyc5: 16 members = union-closure of translates, rotation-invariant; cyc5Up has 7 "
          f"members, 4 miss 3; no bijection among 5040; cyc5 itself has the matching. "
          f"{fail} of {len(ups)} nonempty up-sets of cyc5 have no matching, {freq_fail} of them "
          f"already because some point is in fewer than half of the up-set's members")


def check_match(seed=3):
    rng = random.Random(seed)
    for n in (3, 4):
        U = (1 << n) - 1
        cube_ups = upsets_of_cube(n)
        trials = 400 if n == 3 else 150
        agree = [0, 0]
        for _ in range(trials):
            F = set(rng.sample(range(1 << n), rng.randint(1, min(10, 1 << n))))
            lhs = has_matching(F, U)
            rhs = all(sum(1 for S in F if (U & ~S) in W) <= sum(1 for T in F if T in W)
                      for W in cube_ups)
            assert lhs == rhs, (n, sorted(F), lhs, rhs)
            agree[lhs] += 1
        print(f"match: n={n}, {trials} random families: matching <-> domination agrees "
              f"({agree[1]} with matching, {agree[0]} without)")


def check_cube(seed=4):
    """cubeExt (productFamily F k) (floorExp a q k), built literally, vs the formulas."""
    rng = random.Random(seed)
    for trial in range(40):
        n = rng.randint(1, 3)
        U = (1 << n) - 1
        F = set(rng.sample(range(1 << n), rng.randint(2, min(4, 1 << n)))) | {U}
        changed = True
        while changed:
            changed = False
            for x in list(F):
                for y in list(F):
                    if (x | y) not in F:
                        F.add(x | y)
                        changed = True
        Fl = sorted(F)
        # monotone a with a zero somewhere
        a = {}
        for B in sorted(Fl, key=popcount):
            lo = max([a[C] for C in a if (C & B) == C] + [0])
            a[B] = lo + rng.randint(0, 1)
        a[min(Fl, key=popcount)] = 0
        for B in sorted(Fl, key=popcount):
            lo = max([a[C] for C in a if (C & B) == C and C != B] + [0])
            a[B] = max(a[B], lo)
        q = rng.randint(1, 3)
        k = rng.randint(0, 2)
        if len(Fl) ** (k + 1) * 2 ** ((k + 1) * max(a.values()) // q) > 4000:
            k = 0
        if len(Fl) ** (k + 1) * 2 ** ((k + 1) * max(a.values()) // q) > 4000:
            q = max(1, (k + 1) * max(a.values()) // 4)
        # members: (tuple of k+1 sets, subset S of range(G))
        fam = set()
        for tup in itertools.product(Fl, repeat=k + 1):
            G = sum(a[B] for B in tup) // q
            for S in range(1 << G):
                fam.add((tup, S))

        def union(m1, m2):
            return (tuple(x | y for x, y in zip(m1[0], m2[0])), m1[1] | m2[1])

        assert all(union(m1, m2) in fam for m1 in fam for m2 in fam), "not union-closed"

        def T(e):
            return sum(2 ** ((e + sum(a[B] for B in s)) // q)
                       for s in itertools.product(Fl, repeat=k))

        assert len(fam) == sum(T(a[B]) for B in Fl)
        for c in range(k + 1):
            for x in range(n):
                cnt = sum(1 for (tup, S) in fam if tup[c] >> x & 1)
                assert cnt == sum(T(a[B]) for B in Fl if B >> x & 1)
        Gmax = max(sum(a[B] for B in tup) // q for tup in itertools.product(Fl, repeat=k + 1))
        for i in range(Gmax + 2):
            cnt = sum(1 for (tup, S) in fam if S >> i & 1)
            assert 2 * cnt < len(fam)
    print("cube: 40 random tiny (F, a, q, k): cube extension of the product family is "
          "union-closed; |family| = sum_B T(a B); old-point frequency = sum_{B containing x} "
          "T(a B) at every coordinate; new points strictly below half")


if __name__ == "__main__":
    which = sys.argv[1:] or ["cyc5", "match", "block", "cube", "five", "five_lp"]
    for name in which:
        {"five": check_five, "five_lp": check_five_lp, "block": check_block,
         "cyc5": check_cyc5, "match": check_match, "cube": check_cube}[name]()
