# WOWII 342 / 343 / 344 (total domination vs. annihilation number in trees)

Date: 2026-11-27. Nothing was posted or submitted. No git commits.

## 0. Summary

1. **The earlier campaign report misread the three statements.** In the catalogue (archived HTML and the live JSON) Conjectures 342, 343 and 344 use **A(T̄), the annihilation number of the complement of T**. The overline was lost when the HTML was converted to text (`repo/src/wow_open.txt`, `wow_all.txt`), so `conj/repo/REPORT.md` proved 344 and 343 for A(T), which is a different and weaker-looking statement. See Section 1.
2. **Conjecture 343 (literal statement, with A(T̄)) is proved here** (Sections 3–5). I found no earlier resolution. The proof is self-contained: a new bound 2γt(T) ≤ n + c(<D2>) for every tree except the paths P_{4k+2} (Theorem B), plus the trivial fact A(G) ≥ ⌊n/2⌋. The same argument proves the A(T) reading, without the Desormeaux–Haynes–Henning theorem.
3. **Conjectures 342 and 344 (literal) are true, but not new.** Both follow in a few lines from the published Theorem 4 of DeLaViña–Larson–Pepper–Waller (2010), which is catalogue entry 332. A public Lean formalization of exactly this derivation was committed on **2026-11-25 23:59 UTC** (`vjdad4m/maths`), one day before the earlier campaign report. No priority can be claimed for either. Section 6.
4. **The reading "A(T)" of 342** (the task as it was handed to me) is also true. Section 7 gives two proofs: one line from the same 2010 theorem, and a stronger statement (two adjacent support vertices already force γt ≤ A(T)) from the published characterization of the extremal trees of γt ≤ A + 1.
5. **Sibling conjectures.** Of 241, 242, 356, 358, 359, 369, 377, 380, none is available any more: 358 and 359 are closed (counterexample) in the live catalogue, and the other six were settled in public repositories on 2026-11-25/26. Section 8. I did not work on them.

Importance: low throughout. These are machine-generated inequalities. The only new mathematics is Theorem B, a one-page induction in the style of the Chellali–Haynes and DeLaViña et al. bounds.

## 1. Statements, verbatim

Source: E. DeLaViña, *Written on the Wall II*. Live catalogue, fetched 2026-11-27 04:10 UTC: `https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json` (definitions in `definitions.json`). All three entries have `"status":"open"`, date "Feb. 18, 2009", and the only comment is the date. The archived page (`repo/src/wow_all.html`, Wayback snapshot of 2026-07-23) has the same wording and the same overline markup.

Raw HTML of the statements (JSON):

- 342: `If T is a tree on n &gt; 2 vertices,  then &gamma;<sub>t</sub> &le; A(<span style="text-decoration: overline">T</span>) + &lceil;half of number of isolates of &lt;S(T)&gt;&rceil;, where S(T) is the set of support vertices of T`
- 343: `If T is a tree on n &gt; 2 vertices with degree 2 vertices,  then &gamma;<sub>t</sub> &le; A(<span style="text-decoration: overline">T</span>)+ &lceil;half of number of components of &lt;D<sub>2</sub>&gt;&rceil;, where D<sub>2</sub>={v| deg(v) = 2}`
- 344: `If T is a tree on n &gt; 2 vertices,  then &gamma;<sub>t</sub> &le; A(<span style="text-decoration: overline">T</span>) -1 + number of components of &lt;N(L) &cup; L &gt;, where L is the set of leaves of T`

Rendered:

> **342.** If T is a tree on n > 2 vertices, then γt ≤ A(T̄) + ⌈half of number of isolates of <S(T)>⌉, where S(T) is the set of support vertices of T
>
> **343.** If T is a tree on n > 2 vertices with degree 2 vertices, then γt ≤ A(T̄) + ⌈half of number of components of <D2>⌉, where D2 = {v | deg(v) = 2}
>
> **344.** If T is a tree on n > 2 vertices, then γt ≤ A(T̄) − 1 + number of components of <N(L) ∪ L>, where L is the set of leaves of T

Each entry lists definition 31 (complement graph, "denoted Ḡ or G^c") among its definitions, which confirms the reading.

Definitions used (catalogue numbers): γt total domination number (94); A(G) annihilation number (89): with degrees d1 ≤ … ≤ dn, the largest k such that d1 + … + dk is at most the number of edges of G; T̄ complement (31); <X> induced subgraph (100); support vertex = vertex adjacent to a leaf, leaf = vertex of degree 1 (107); isolates = vertices of degree 0 (115); c(G) number of components (117); N(X) = vertices adjacent to at least one vertex of X (46).

Notation below: n = |V(T)|, D2 = set of vertices of degree 2, c2(T) = c(<D2>), S = set of support vertices, S* = set of isolated vertices of <S>, L = set of leaves.

**Consequence for the earlier report.** `conj/repo/REPORT.md` states 344, 343 and 342 with A(T) and proves the first two in that form. Those arguments are correct for A(T) but do not address the catalogue statements. The referee report (`conj/referee/REFEREE.md`, Section 4) quotes the same wrong wording. For trees with n ≤ 22, A(T̄) ≤ A(T) always (checked, not proved), so the literal statements are at least as strong on that range.

## 2. Two elementary facts

**Fact 1.** For every graph G on n vertices, A(G) ≥ ⌊n/2⌋.

*Proof.* Let k = ⌊n/2⌋ and d1 ≤ … ≤ dn. The k smallest degrees sum to at most the k largest, hence to at most the sum of the other n − k. So twice their sum is at most the total 2|E|, and d1 + … + dk ≤ |E|. ∎

This applies to T and to T̄.

**Fact 2.** For integers n, c ≥ 0: ⌊(n + c)/2⌋ ≤ ⌊n/2⌋ + ⌈c/2⌉. (Write n = 2a + r, c = 2b + t with r, t ∈ {0,1}; the left side is a + b + ⌊(r+t)/2⌋ and ⌊(r+t)/2⌋ ≤ t.)

## 3. Theorem B

**Theorem B.** Let T be a tree with n ≥ 3 vertices and let c2 be the number of components of the subgraph induced by its vertices of degree 2. Then

  2γt(T) ≤ n + c2,

unless T is a path P_n with n ≡ 2 (mod 4); in that case 2γt(T) ≤ n + 2 = n + c2 + 1.

(For those paths 2γt = n + 2 exactly, by the known value of γt(P_n). Only the upper bound is needed.)

Call the paths P_{4j+2} (j ≥ 1) *exceptional* and write ε(T) = 1 if T is exceptional, 0 otherwise. The claim is 2γt(T) ≤ n + c2(T) + ε(T). In particular γt(P_{4j+2}) ≤ 2j + 2.

**Proof.** Induction on n. Throughout, a set D is a total dominating set (TDS) if every vertex has a neighbour in D; a support vertex belongs to every TDS.

Let d be the diameter of T.

*d = 2.* T is a star, γt = 2. If n = 3 then c2 = 1 and 4 ≤ 4. If n ≥ 4 then 4 ≤ n.

*d = 3.* T is a double star, the two centres form a TDS, γt = 2 and n ≥ 4.

From now on d ≥ 4, so n ≥ 5. Every reduction below produces a tree T′ with n′ ≥ 3 vertices and an integer k with γt(T) ≤ γt(T′) + k. Put gain = (n + c2(T)) − (n′ + c2(T′)). By induction 2γt(T′) ≤ n′ + c2(T′) + ε(T′), so

  2γt(T) ≤ n + c2(T) − gain + 2k + ε(T′).  (∗)

If T′ is not exceptional it suffices that gain ≥ 2k. If T′ is exceptional I treat T directly.

**Case 1: some vertex s has two leaf neighbours.** Since d ≥ 4, deg(s) ≥ 3. Let x be one of the leaves and T′ = T − x. The vertex s is still a support vertex of T′, so it lies in every TDS of T′, and every TDS of T′ is a TDS of T. So k = 0. Only the degree of s changes and x ∉ D2, so D2(T) ⊆ D2(T′) ⊆ D2(T) ∪ {s}, and c2(T′) ≤ c2(T) + 1. Hence gain ≥ 0 = 2k.
If T′ = P_{4j+2} = x1…x_{4j+2}: n′ ≥ 4 gives j ≥ 1, and s is adjacent to a leaf of T′, say s = x2. Then T is this path plus a leaf at x2, D2(T) = {x3,…,x_{4j+1}} ≠ ∅, c2(T) = 1, n = 4j + 3, and γt(T) ≤ γt(T′) ≤ 2j + 2. So 2γt(T) ≤ 4j + 4 = n + c2(T).

**From now on every support vertex has exactly one leaf neighbour.** Take a longest path v0 v1 … vd and root T at vd. For a vertex y with parent p, say y is the *top of a pendant P2* if deg(y) = 2 and the child of y is a leaf, and the *top of a pendant P3* if deg(y) = 2 and the child of y is the top of a pendant P2.

Because the path is longest, the subtree below v_i has height i. So all children of v1 are leaves; there is exactly one, and deg(v1) = 2. Every child of v2 has a subtree of height ≤ 1, so it is a leaf or (all its children are leaves, hence exactly one) the top of a pendant P2. At most one child of v2 is a leaf.

**Case 2: for some longest path, v2 has two children that are tops of pendant P2's**, say v1 (leaf v0) and u1 (leaf u0). Let T′ = T − {u0, u1}. Let D′ be a minimum TDS of T′. v1 ∈ D′ because v0 is a leaf of T′. If v2 ∉ D′ then v0 ∈ D′ (v1 needs a neighbour in D′); replace v0 by v2: v0 dominated only v1, which v2 now dominates, and v2 is dominated by v1. So assume v2 ∈ D′. Then D′ ∪ {u1} is a TDS of T, and k = 1.
deg_T(v2) ≥ 3, so {u1} is a component of <D2(T)>. D2(T′) is D2(T) − {u1}, with v2 added if deg_T(v2) = 3; v2 is adjacent to v1 ∈ D2(T′), so adding it creates no new component. Thus c2(T′) ≤ c2(T) − 1 and gain ≥ 3 ≥ 2k + ε(T′). By (∗) the claim holds whether or not T′ is exceptional.

**Case 3B: Case 2 does not apply, and for some longest path v2 has a leaf child w.** Then the children of v2 are v1 and w, deg(v2) = 3. Let T′ = T − {v0, v1}; n′ ≥ 3. v2 is a support vertex of T′, so it is in every TDS D′ of T′, and D′ ∪ {v1} is a TDS of T. So k = 1. {v1} is a component of <D2(T)> and D2(T′) = (D2(T) − {v1}) ∪ {v2}, so c2(T′) ≤ c2(T) and gain ≥ 2 = 2k.
If T′ = P_{4j+2} = x1…x_{4j+2}: T′ contains w, v2, v3, v4, so j ≥ 1; w is a leaf of T′, say w = x1 and v2 = x2. Then D2(T) = {v1} ∪ {x3,…,x_{4j+1}}, c2(T) = 2, n = 4j + 4, γt(T) ≤ (2j + 2) + 1, and 2γt(T) ≤ 4j + 6 = n + c2(T).

**Case 3A: none of Cases 1, 2, 3B applies, for any longest path.** Then for every longest path, deg(v1) = deg(v2) = 2 (v2 has no second pendant-P2 child and no leaf child). Fix one longest path.

*Children of v3 other than v2.* Such a child c has a subtree of height h ≤ 2. If h = 0, c is a leaf. If h = 1, c is the top of a pendant P2. If h = 2, take a leaf c0 at depth 2 below c with parent c1; then c0 c1 c v3 v4 … vd is a longest path, so deg(c1) = deg(c) = 2 and c is the top of a pendant P3.

**3A-i: deg(v3) = 2.** Let T′ = T − {v0, v1, v2, v3}; it contains v4.
If n′ = 1, T = P5 and {v1, v2, v3} is a TDS: 6 ≤ 5 + 1. If n′ = 2, T = P6, which is exceptional, and {v1, v2, v3, v4} is a TDS: 8 ≤ 6 + 1 + 1.
Let n′ ≥ 3. For a TDS D′ of T′, D′ ∪ {v1, v2} is a TDS of T (v3 is dominated by v2). So k = 2. Let K be the component of <D2(T)> containing v1, v2, v3.
- If deg_T(v4) = 2: v4 ∈ K and v4 is a leaf of T′, so D2(T′) = D2(T) − {v1, v2, v3, v4}. The rest of K is the part of K beyond v4, which is connected or empty. So c2(T′) ≤ c2(T).
- If deg_T(v4) = 3: K = {v1, v2, v3} disappears and v4 is added to D2; c2(T′) ≤ c2(T) − 1 + 1.
- If deg_T(v4) ≥ 4: c2(T′) = c2(T) − 1.

So gain ≥ 4 = 2k. If T′ = P_{4j+2} = x1…x_{4j+2} (j ≥ 1): γt(T) ≤ 2j + 4. If v4 is an end of T′, then T = P_{4j+6} is exceptional and 2γt(T) ≤ 4j + 8 = n + c2(T) + 1. Otherwise v4 = x_i with 2 ≤ i ≤ 4j + 1, deg_T(v4) = 3, and the components of <D2(T)> are {v1, v2, v3}, {x2,…,x_{i−1}} (if i ≥ 3) and {x_{i+1},…,x_{4j+1}} (if i ≤ 4j). At least one of the last two is non-empty, so c2(T) ≥ 2 and 2γt(T) ≤ 4j + 8 ≤ (4j + 6) + c2(T).

**3A-ii: deg(v3) ≥ 3.** Then {v1, v2} is a component of <D2(T)>, and v3 has a child c ≠ v2, which is a leaf (α), the top of a pendant P2 (γ), or the top of a pendant P3 (β).

(α) *c = w is a leaf.* Let T′ = T − {v0, w}; n′ ≥ 3. In T′, v1 is a leaf and v2 its support vertex, with deg(v2) = 2. Let D′ be a minimum TDS of T′; v2 ∈ D′. If v3 ∉ D′ then v1 ∈ D′; replace v1 by v3 (v1 dominated only v2, which v3 now dominates; v3 is dominated by v2). So assume v3 ∈ D′. Then D′ ∪ {v1} is a TDS of T: v0 and v2 are dominated by v1, v1 by v2, w by v3. So k = 1.
D2(T′) is D2(T) − {v1}, with v3 added if deg_T(v3) = 3. The component {v1, v2} becomes {v2}, and v3 is adjacent to v2. So c2(T′) ≤ c2(T), gain ≥ 2 = 2k.
If T′ = P_{4j+2} = x1…x_{4j+2}: v1 = x1, v2 = x2, v3 = x3, and j ≥ 1 because T′ contains v1,…,v4. T is the path v0 x1 … x_{4j+2} plus the leaf w at x3. D2(T) = {x1, x2} ∪ {x4,…,x_{4j+1}}, c2(T) = 2, n = 4j + 4, γt(T) ≤ 2j + 3, so 2γt(T) ≤ 4j + 6 = n + c2(T).

(β) *c = u2 is the top of a pendant P3 u2 u1 u0.* Let T′ = T − {u0, u1, u2}. For a TDS D′ of T′, D′ ∪ {u1, u2} is a TDS of T; k = 2. {u1, u2} is a component of <D2(T)>. D2(T′) is D2(T) − {u1, u2}, with v3 added if deg_T(v3) = 3; v3 is adjacent to v2 ∈ D2(T′). So c2(T′) ≤ c2(T) − 1 and gain ≥ 4 = 2k.
If T′ = P_{4j+2} = x1…x_{4j+2}: v0 = x1, v1 = x2, v2 = x3, v3 = x4, j ≥ 1. D2(T) = {u1, u2} ∪ {x2, x3} ∪ {x5,…,x_{4j+1}}, three non-empty components, n = 4j + 5, γt(T) ≤ 2j + 4, so 2γt(T) ≤ 4j + 8 = n + c2(T).

(γ) *c = u1 is the top of a pendant P2 u1 u0.* Let T′ = T − {v0, v1, v2}; n′ ≥ 4. For a TDS D′ of T′, D′ ∪ {v1, v2} is a TDS of T; k = 2. D2(T′) is D2(T) − {v1, v2}, with v3 added if deg_T(v3) = 3; v3 is adjacent to u1 ∈ D2(T′). So c2(T′) ≤ c2(T) − 1 and gain ≥ 4 = 2k.
If T′ = P_{4j+2} = x1…x_{4j+2}: u0 = x1, u1 = x2, v3 = x3, j ≥ 1. D2(T) = {v1, v2} ∪ {x2} ∪ {x4,…,x_{4j+1}}, three non-empty components, n = 4j + 5, γt(T) ≤ 2j + 4, so 2γt(T) ≤ 4j + 8 = n + c2(T).

The cases are exhaustive, and in each of them T is not exceptional except where stated (3A-i). ∎

Remarks. Equality 2γt = n + c2 is frequent (for instance 664 of the 5,623,756 trees on 22 vertices; the spider with legs 3, 3, 2 is a small example). The hypothesis "with degree 2 vertices" of 343 is not needed. A related bound for connected graphs with minimum degree at least 2, also in terms of the paths formed by degree-2 vertices, is due to Henning and Yeo (Electron. J. Combin. 14 (2007) R65); it does not cover trees. I did not find Theorem B in the literature, but the search was not exhaustive.

## 4. Conjecture 343: proof

**Corollary C.** For every tree T on n ≥ 3 vertices,

  γt(T) ≤ ⌊n/2⌋ + ⌈c2(T)/2⌉ ≤ A(T̄) + ⌈c2(T)/2⌉  and also ≤ A(T) + ⌈c2(T)/2⌉.

*Proof.* If T is not an exceptional path, Theorem B and Fact 2 give γt ≤ ⌊(n + c2)/2⌋ ≤ ⌊n/2⌋ + ⌈c2/2⌉. If T = P_{4j+2}, then c2 = 1 and γt ≤ 2j + 2 = n/2 + 1 = ⌊n/2⌋ + ⌈c2/2⌉. Fact 1 applied to T̄ and to T finishes the proof. ∎

This is Conjecture 343 in its literal form (A(T̄)), in the misread form (A(T)), and without the degree-2 hypothesis. **Status: proved.** Sharp: equality in the literal statement holds for instance for P6, P7, P10, for 84 trees on 18 vertices and for 1,315 trees on 19 vertices.

## 5. Verification (own code, in this directory)

Python from `../repo/venv` (networkx 3.7 is used only for its level-sequence tree generator).

| Script | What it checks | Range | Result |
|---|---|---|---|
| `sweep_comp.py` | Theorem B (with equality 2γt = n + 2 on P_{4k+2}), literal 342, 343, 344 with A(T̄), catalogue 332, ⌊n/2⌋ ≤ A(T̄) ≤ A(T) | all trees, 3 ≤ n ≤ 22 (5,623,756 trees at n = 22) | no failure (`sweep_comp_n3-21.log`, `sweep_comp_n22.log`) |
| `check_proofB.py` | every step of the proof of Theorem B: exhaustiveness of the cases, T′ is a tree of order ≥ 3, γt(T) ≤ γt(T′) + k, the stated change of c2, the stated shape when T′ is exceptional; in Case 3A for **every** longest path | all trees, 3 ≤ n ≤ 17 | no failure (`check_proofB_n17.log`) |
| `verify343_ref.py` | Theorem B and literal 342/343/344 again, with the referee's leaf-augmentation generator and 4-state DP (`../referee/trees_ref.py`) and complement degrees computed from the complement adjacency | all trees, 3 ≤ n ≤ 19 (522,957 trees) | no failure (`verify343_ref_n19.log`) |
| `verify342.py` | Section 7: γt ≤ A(T) + 1, 342 with A(T), "adjacent supports ⇒ γt ≤ A(T)", and {T : γt = A(T) + 1} = Γ_n | all trees, 3 ≤ n ≤ 24 (39,299,897 trees at n = 24) | no failure (`verify342_n3-22.log`, `_n23.log`, `_n24.log`) |

γt is computed by a bottom-up greedy in `verify342.py`/`sweep_comp.py`/`check_proofB.py` and by a DP in the referee's code; both are cross-checked against subset brute force (n ≤ 12 and n ≤ 11). Tree counts are asserted against OEIS A000055. These runs are consistency checks of the written proofs, not part of them.

Run: `P=../repo/venv/bin/python; $P sweep_comp.py 3 22; $P check_proofB.py 17; python3 verify343_ref.py 19; $P verify342.py 3 24`.

## 6. Conjectures 342 and 344 (literal): true, with prior art

**Published theorem** (catalogue entry 332; DeLaViña, Larson, Pepper, Waller, *On total domination and support vertices of a tree*, AKCE Int. J. Graphs Comb. 7 (2010), Theorem 4; preprint at `math1um.github.io/Research/r08.pdf`, which I read): for a tree with n ≥ 3, γt(T) ≤ (n + |S*(T)|)/2.

**342.** γt ≤ ⌊(n + |S*|)/2⌋ ≤ ⌊n/2⌋ + ⌈|S*|/2⌉ ≤ A(T̄) + ⌈|S*|/2⌉ by Facts 2 and 1. The same holds with A(T).

**344.** Let c = c(<S ∪ L>) (N(L) = S for n > 2). Each isolated support vertex together with its leaves is a component of <S ∪ L>, so c ≥ |S*|.
- |S*| = 0: γt ≤ ⌊n/2⌋ ≤ A(T̄) ≤ A(T̄) − 1 + c.
- |S*| ≥ 2: γt ≤ ⌊n/2⌋ + ⌈|S*|/2⌉ ≤ ⌊n/2⌋ + |S*| − 1 ≤ A(T̄) − 1 + c.
- |S*| = 1 and c ≥ 2: γt ≤ ⌊n/2⌋ + 1 ≤ A(T̄) − 1 + c.
- |S*| = 1 and c = 1: then S has one element and T is a star (if T − L had two vertices, its two leaves would be two support vertices of T). γt = 2, and A(T̄) ≥ 2 because the complement degrees 0 and n − 2 sum to n − 2 ≤ (n−1)(n−2)/2.

**Prior art.** `github.com/vjdad4m/maths`, files `graffiti-342/Proof342.lean` and `graffiti-344/Proof344.lean`, single commits dated 2026-11-25T23:59:16Z and 23:59:23Z (commit `3f9a1b57…` for 342). Both state the conjecture with the annihilation number of Gᶜ, derive it from "catalogue #332" exactly as above, and say "It does not claim research priority". The repository was created 2026-11-25T20:33Z. I did not compile the Lean files. So 342 and 344 were publicly settled about a day before `conj/repo/REPORT.md` was written, and in the correct (complement) form. The catalogue still lists both as open.

## 7. The A(T) reading of 342

This is the statement I was asked to settle: γt(T) ≤ A(T) + ⌈|S*|/2⌉, where the open part was "no isolated support vertex ⇒ γt ≤ A(T)". It is not the catalogue statement.

*Short proof.* If S* = ∅ then γt ≤ n/2 by the 2010 theorem, so γt ≤ ⌊n/2⌋ ≤ A(T) by Fact 1. (In general, Section 6.)

*A stronger statement from the extremal characterization.*

**Theorem (Desormeaux, Haynes, Henning; Discrete Appl. Math. 161 (2013) 349–354).** For a tree T of order at least 2, γt(T) ≤ A(T) + 1, with equality if and only if T ∈ Γ ∪ {P2}. Here Γ is the family of labelled trees obtained from T0 = P6 (leaves of status C, support vertices of status A, the two middle vertices of status B) by repeatedly applying
- o1: to a leaf y of status C attach a path x w v z by the edge xy, with statuses B, B, A, C;
- o2: to a vertex y of status B attach a path x w v by the edge xy, with statuses B, A, C.

I could not obtain the 2013 paper. The statement is quoted from Hua, Hua, Klavžar, Xu, *Relating the total domination number and the annihilation number for quasi-trees and some composite graphs*, Discrete Math. 345 (2022) 112965 (arXiv:2111.03298), Definition 2.1 and Theorem 2.2. As a check on the transcription, `verify342.py` confirms {T : γt = A + 1} = Γ_n for every 3 ≤ n ≤ 24.

**Lemma 1.** In every tree of Γ the support vertices are pairwise non-adjacent.

*Proof.* By induction on the number of operations: (i) every leaf has status C; (ii) the neighbour of every leaf has status A; (iii) no two vertices of status A are adjacent. All hold in T0. o1 creates one leaf z (status C, neighbour v of status A), turns y into a non-leaf, and the new A-vertex v has neighbours w (B) and z (C). o2 creates one leaf v (status C, neighbour w of status A); y has status B, so by (i) it was not a leaf; the new A-vertex w has neighbours x (B) and v (C). By (ii) all support vertices have status A, and (iii) gives the claim. ∎

**Theorem 1.** If a tree T on n ≥ 3 vertices has two adjacent support vertices, then γt(T) ≤ A(T).

*Proof.* Otherwise γt = A + 1, so T ∈ Γ, contradicting Lemma 1. ∎

Theorem 1 needs one adjacent pair, not the absence of isolated support vertices, so it is not implied by the 2010 theorem. It is an immediate corollary of a published characterization, which I cite second-hand. `verify342.py` checks it on all trees with n ≤ 24 (equality γt = A occurs, e.g. P4).

## 8. Sibling tree conjectures

Status in the live catalogue (2026-11-27) and public work found:

| No. | Catalogue | Public resolution found | Date (UTC) |
|---|---|---|---|
| 241 | open | proved, `vjdad4m/maths/graffiti-241` (cites a stronger earlier bound by Gebendorfer, ResearchGate 410896645) | 2026-11-25 21:44 |
| 242 | open | proved, `vjdad4m/maths/graffiti-242` | 2026-11-26 02:16 |
| 342 | open | proved from catalogue 332, `vjdad4m/maths/graffiti-342` | 2026-11-25 23:59 |
| 343 | open | **none found; proved here** | — |
| 344 | open | proved from catalogue 332, `vjdad4m/maths/graffiti-344` | 2026-11-25 23:59 |
| 356 | open | proved, `vjdad4m/maths/graffiti-356` | 2026-11-25 22:35 |
| 358 | closed, counterexample | — | — |
| 359 | closed, counterexample | — | — |
| 369 | open | disproved: `vjdad4m/maths/graffiti-369` (2026-11-25 23:30) and formal-conjectures PR #8319 by adamben04 (2026-11-26 13:40; 29-vertex caterpillar, minimal) | 2026-11-25/26 |
| 377 | open | proved, `vjdad4m/maths/graffiti-377` | 2026-11-25 21:53 |
| 380 | open | proved where the quotient is defined, `vjdad4m/maths/graffiti-380` | 2026-11-25 22:34 |

I did not verify any of those repositories' proofs. 358 and 359 are listed open in `repo/src/wow_open.txt` but closed in the live JSON; the earlier sweep found no counterexample for n ≤ 15 under its reading; I did not look for the counterexamples behind the catalogue status. 369 has its smallest counterexample at n = 29, beyond any exhaustive sweep here.

In the live catalogue, 343 is the only open entry containing the word "tree" (as a hypothesis on T) that is absent from the index of `vjdad4m/maths`.

## 9. Prior-art check for 343 and Theorem B

Done 2026-11-27, 04:05–04:40 UTC.

- GitHub code search: `wowii 343 annihilation`, `"conjecture 343" annihilation`, `"Conjecture 343" "Written on the Wall"`, `graffiti 343 "degree 2" annihilation complement`. Hits are statement corpora and screening scripts only (`Kuberwastaken/c5-k4`, `txmy/ultra-mathematician` — the latter evaluates 343 with the complement annihilation number in a counterexample screen of July 2026). No proof or disproof.
- `vjdad4m/maths` (HEAD `94b2b477f2`, 2026-11-27T04:07Z): no `graffiti-343`; 343 is not in its README index.
- `google-deepmind/formal-conjectures`: no file for 342–344 in `FormalConjectures/WrittenOnTheWallII`; issue and PR search for "343" and for "annihilation" returns nothing relevant (#7242 and PR #7388 concern γt ≤ a + 1 for general graphs; PR #8321 concerns 400c).
- GitHub repository search for "wowii" (61 repositories, sorted by update): none for 343. `derekblair/math-proofs` (2026-11-25): 255, 256, 268, 269, 271, 382c, 392c, 393d, 394, 395a only.
- Siddhant Dubey's public gist of WOWII results and the AI Village `graffiti-verification` README (5.5 MB): no mention of WOWII 342, 343 or 344.
- Web search (standard and extended), including "Gebendorfer" with 342/343/344: nothing on 343. Gebendorfer's listed manuscripts concern 315, 317, 322, 340, 361, 364, 372, 381, 397c and others.
- Catalogue comments for 343: only the date.

Limits: ResearchGate full texts, the Palomar registry and private repositories are not searchable. Several people are resolving this block of the list this week, and 342 and 344 were done two days ago by someone who skipped 343, so an unindexed same-week proof of 343 is quite possible. I can only say that none was found.

## 10. What is not settled

- Whether A(T̄) ≤ A(T) for every tree with n ≥ 3 (true for n ≤ 22). Not needed for anything above.
- A characterization of equality in Theorem B. Not attempted.
- The 2013 characterization used in Section 7 is quoted second-hand. Theorem 1 depends on it; nothing else does.
- 358 and 359: I did not identify the counterexamples behind the catalogue's "closed" status.
- The proofs here are written and machine-checked numerically on small trees, not formalized.

## 11. Files

- `REPORT.md` — this file.
- `sweep_comp.py`, `check_proofB.py`, `verify343_ref.py`, `verify342.py` and their logs — Section 5.
- `explore1.py`, `explore343.py` — exploration scripts (extremal trees of γt ≤ A + 1; the quantity n + c2 − 2γt).
- Downloaded sources (catalogue JSON, the 2010 preprint, the citing papers, the two Lean files) are in the session scratchpad, not here.
