#!/usr/bin/env python3
"""Independent check of the claim `poonen_eq_form_needs_empty` (review-3).

Claim: L = {{0,1,2}} is union-closed and satisfies the "=" form of Poonen's condition
(Bruhn–Schaudt Thm 16 (ii): every union-closed K ⊆ 2^[3] with K = L ⊎ K has
sum_i c_i |K_i| >= |K|/2) with c = 1/3, but L is not an FC-family.

Checks:
 1. enumerate all 256 K ⊆ 2^[3]; the union-closed ones with K = L ⊎ K are exactly ∅ and {[3]};
 2. with ∅ added (L0 = {∅,[3]}) the "=" form is the closure form, and c = 1/3 fails on {∅,{0},[3]};
 3. Farkas witness against every certificate (closure form): the families {∅,{i},[3]}
    give sum_G (2c(G) - c(X)) summed over i = -c(X) identically in c;
 4. two explicit union-closed families containing [3] in which no element of [3] is abundant:
    Bruhn–Schaudt's A_3 and the Lean `poonenFamily` with one tag per Farkas family (m = 1);
 5. for every union-closed L on [3] and [4]: with ∅ ∈ L, "K = L ⊎ K" ⇔ "K closed under ∪ with L"
    for all K (the lemma `hcl` of `poonen_theorem`); without ∅ the two differ for some L.
Exit status 0 iff all checks pass.
"""
from fractions import Fraction as Fr
from itertools import combinations

def fs(*xs): return frozenset(xs)
def uc(F): return all(a | b in F for a in F for b in F)
def uplus(L, K): return {l | k for l in L for k in K}
def powerset(X):
    X = sorted(X)
    return [frozenset(c) for r in range(len(X) + 1) for c in combinations(X, r)]
def subfamilies(P):
    for mask in range(1 << len(P)):
        yield {P[i] for i in range(len(P)) if mask >> i & 1}

ok = True
def check(cond, msg):
    global ok
    print(("PASS " if cond else "FAIL ") + msg)
    ok &= bool(cond)

X = fs(0, 1, 2)
P3 = powerset(X)
L = {X}

# 1
adm_eq = [K for K in subfamilies(P3) if uc(K) and K == uplus(L, K)]
check(sorted(map(len, adm_eq)) == [0, 1] and {X} in adm_eq,
      f"'=' form admissible K for L={{[3]}}: {[sorted(map(sorted, K)) for K in adm_eq]}")
c = {i: Fr(1, 3) for i in X}
check(all(sum(c[i] * sum(1 for k in K if i in k) for i in X) >= Fr(len(K), 2) for K in adm_eq),
      "c = 1/3 satisfies the '=' form for L={[3]}")

# 2
L0 = {fs(), X}
K = {fs(), fs(0), X}
check(uc(K) and K == uplus(L0, K), "{∅,{0},[3]} is admissible for L0={∅,[3]}")
lhs = sum(c[i] * sum(1 for k in K if i in k) for i in X)
check(lhs < Fr(len(K), 2), f"c = 1/3 fails for L0 on {{∅,{{0}},[3]}}: {lhs} < 3/2")

# 3  coefficient of c_x in sum_G (2c(G)-c(X)) summed over the three families
fams = [{fs(), fs(i), X} for i in X]
for G in fams:
    check(uc(G) and all(g | b in G for g in G for b in L), f"{sorted(map(sorted, G))} admissible (closure form)")
coef = {x: sum(sum((2 if x in g else 0) - 1 for g in G) for G in fams) for x in X}
check(all(v == -1 for v in coef.values()), f"Farkas: total coefficient of every c_x is -1: {coef}")

# 4a Bruhn–Schaudt A_k with k = 3 (survey §4): {[k]} ∪ ⋃_i ({∅,{i},[k]} ⊎ B_i) ∪ (2^[k] ⊎ {[k+1,3k]})
k = 3
K1 = list(range(1, k + 1)); top = frozenset(range(k + 1, 3 * k + 1))
A = {frozenset(K1)}
for i in K1:
    Bi = {top - {2 * i + 2}, top - {2 * i + 3}}
    A |= uplus({fs(), fs(i), frozenset(K1)}, Bi)
A |= uplus(set(powerset(K1)), {top})
freq = {i: sum(1 for a in A if i in a) for i in K1}
check(uc(A) and frozenset(K1) in A and all(2 * f < len(A) for f in freq.values()),
      f"B–S A_3: |A|={len(A)}, union-closed={uc(A)}, freq on [3]={freq}")

# 4b Lean poonenFamily with I = one tag per Farkas family (m*n = 1 each)
tags = [("t", i) for i in range(3)]
I = frozenset(tags)
def tagged(S, T): return frozenset(S) | frozenset(T)
Fp = {tagged(B, ()) for B in [fs(), X]}            # union closure of {X}, tag ∅
for j, G in zip(tags, fams):
    Fp |= {tagged(g, I - {j}) for g in G}          # copy of G with tag I∖{j}
Fp |= {tagged(a, I) for a in P3}                   # 2^X with tag I
freq = {x: sum(1 for a in Fp if x in a) for x in X}
check(uc(Fp) and X in Fp and all(2 * f < len(Fp) for f in freq.values()),
      f"poonenFamily(m=1): |F|={len(Fp)}, union-closed={uc(Fp)}, freq on X={freq}")

# 5
for n in (3, 4):
    Pn = powerset(range(n)); allK = list(subfamilies(Pn)) if n == 3 else None
    differ = 0; tested = 0
    Ls = [Lc for Lc in subfamilies(Pn) if Lc and uc(Lc)] if n == 3 else None
    if n == 4:
        # all union-closed L on [4] (2^16 subfamilies), K ranges over union-closed subfamilies
        Ls = [Lc for Lc in subfamilies(Pn) if Lc and uc(Lc)]
        allK = [Kc for Kc in subfamilies(Pn) if uc(Kc)]
    else:
        allK = [Kc for Kc in allK if uc(Kc)]
    bad_with_empty = 0
    for Lc in Ls:
        for Kc in allK:
            eq = Kc == uplus(Lc, Kc)
            cl = all(kk | ll in Kc for kk in Kc for ll in Lc)
            tested += 1
            if eq != cl:
                if fs() in Lc: bad_with_empty += 1
                else: differ += 1
    check(bad_with_empty == 0, f"[{n}]: with ∅ ∈ L, '=' ⇔ closure on all {tested} (L,K) pairs")
    check(differ > 0, f"[{n}]: without ∅, the forms differ on {differ} (L,K) pairs")

raise SystemExit(0 if ok else 1)
