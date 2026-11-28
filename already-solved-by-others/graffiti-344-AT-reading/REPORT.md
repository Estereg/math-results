> **Correction notice (2026-11-28). Read this before the report below.**
>
> - **This report proves a variant, not the catalogue statement.** It proves a variant of WOWII 344, and discusses
>   343, with **A(T)**. The live catalogue (`…/wowii/files/conjectures.json`, fetched 2026-11-28) states 344 with
>   **A(T̄)**, the annihilation number of the complement. Entries 342 and 343 also use T̄. The text below quotes
>   the statements without the overline, so its "Theorem 1 (WOWII 344)" and "Corollary (WOWII 343)" are the
>   A(T)-variants, not catalogue conjectures. Its claims of "resolved", "status correction" and "no resolution found"
>   (§0, §4, §6, §7) do not hold for the catalogue statements.
> - **Others proved the catalogue form first.** `vjdad4m/maths` proved the catalogue form of 344 in Lean
>   (`graffiti-344/Proof344.lean`, commit 2026-11-25 23:59:23 UTC).
> - **The variant follows from that proof.** This repository's Lean theorem `Graffiti343.half_le_compl_le_tree`
>   gives ⌊n/2⌋ ≤ A(T̄) ≤ A(T) for trees with n > 2, so the catalogue form implies the A(T) variant.
> - **WOWII 372 (§5) is also not ours first.** J. J. Gebendorfer published that result, DOI 10.13140/RG.2.2.25035.55849
>   (registered 2026-10-28). formal-conjectures PR #8305 is **still open, not merged**. It proposes to mark 372
>   solved; §5's "marks it solved" is wrong on this point.
> - **We claim no priority** for anything in this folder. The mathematics below is correct; the audit is
>   `../review/REVIEW.md` (§1.4, §1.5, §2, findings F1 and F7).
>
> The original report follows unchanged, as history.

---

# Campaign report: one conjecture resolved by proof (Graffiti.pc / WOWII Conjecture 344)

Date: 2026-11-27. Nothing was posted or submitted anywhere. No git commits.

## 0. Result in one paragraph

**Resolved (proved):** *Written on the Wall II*, Conjecture 344 (Graffiti.pc, 18 Feb 2009, status "O" = open in the list):

> "If T is a tree on n > 2 vertices, then γt ≤ A(T) -1 + number of components of <N(L) ∪ L >, where L is the set of leaves of T"

Source: E. DeLaViña, *Written on the Wall II*, <http://cms.dt.uh.edu/faculty/delavinae/research/wowII/all.html> (read through the Wayback snapshot of 2026-07-23, `web.archive.org/web/20260723161837/...`; saved in `src/wow_all.html`).
Here γt is the total domination number, A(T) the annihilation number (WOWII definition 89) and <X> the subgraph induced by X.

The proof (Section 4) is short but **not self-contained**: it uses the published theorem γt(T) ≤ a(T)+1 of Desormeaux, Haynes and Henning (2013) for the case of at least two components, and a new elementary lemma for the case of one component. The same theorem gives **Conjecture 343** at once.

I first proved **Conjecture 372** completely (Section 5), then found during the prior-art check that it had been resolved a month earlier by someone else. That proof is kept as an independent rediscovery, not as a new result.

## 1. Inventory of open items in the starting repository

Repository: local clone of `1337isnot1337/solved-conjectures`. Open or in-progress items, from `README.md`, `CONTENTS.md` and the status lines of `research/*/README.md`.

### 1a. Items with a finite or computational remainder

| Item | Statement / what is open | Source | Tractability |
|---|---|---|---|
| Wild number of complete graphs | wld_ρ(K_n) = ⌊4⌈n/2⌉/3⌋ for every minimum proper edge colouring; open for 13 ≤ n ≤ 154 | Dawkins–Nappo–Tong–Zimbizi, arXiv:2610.22142, Conj. 6.1 | Quantifies over all (near-)1-factorizations of K_n; even n = 13 was reduced to 773 SAT cubes, 364 run, proofs unchecked. Not reachable under the RAM/time cap. |
| Circular chromatic index in the upper half | Is there a graph with max degree Δ and χ'_c ∈ (Δ+1/2, Δ+1) for Δ ∈ {9,11,13,15,17,19,23}? | Mazák–Zrubák, arXiv:2603.08822, Section 8 | A question, not a conjecture. An example needs a search plus an exact lower bound on χ'_c; the repo's own searches timed out at Δ = 9. |
| Shifted Lonely Runner | Counterexamples for 55 ≤ n ≤ 94 | Zhang, arXiv:2608.13599, Question 8.5 | Excluded by instruction (earlier heuristic search failed). |
| Hadamard matrix of order 2396 | Existence | classical | Far out of reach. |
| Bell–Skandera | Every real-rooted f ∈ Z≥0[t] with f(0)=1 is an f-polynomial of a simplicial complex; reduced to "finitely many" irreducible cases of degree < 100000 | Bell–Skandera 2007, Conj. 4.1 | The finite set is not enumerated and is astronomically large. |
| Berge–Fulkerson five-cut note | finite classification, partial | classical | Partial checkpoint; the conjecture itself is infinite. |

### 1b. Infinite-family items (no finite route)

Frankl union-closed (excluded by instruction), Lonely Runner (two-insertion partial), Erdős–Sauer, Bollobás–Erdős–Tuza, Erdős–Granville–Pomerance–Spiro, Erdős essential component, Erdős–Gyárfás, Erdős–Oler, Steinke–Zakynthinou agnostic VC, P_C vs NP_C, Boolean P vs NP. From `research/`: Alon–Jaeger–Tarsi, Caccetta–Häggkvist, Chen–Chvátal, Conway thrackle, Erdős–Hajnal, Erdős–Nešetřil, Gilbreath, Graham pebbling, Gyárfás–Sumner, Hajós cycle decomposition, Herzog–Schönheim, Jaeger–Zhang, Kneser–Poulsen, Lehmer, Manickam–Miklós–Singhi, Ryser, Stanley tree isomorphism, Tuza, Vizing, Wegner, Zauner, and about 40 special-function / enumerative conjectures marked "unresolved" (Alexandersson, Gessel–Lin–Zeng, Sokal–Boros–Moll, Wang–Yang, Kurşungöz, Coulter–Do, Jin–Nebel, Guo–Kang–Liu, Xie–Xu, …). All are statements for all n with no finite reduction in the notes; each would need a new idea, not a computation.

### 1c. What the repository suggests

Its one result of the "small graph inequality" type is Graffiti.pc Conjecture 318. That points to the pool used below: DeLaViña's *Written on the Wall II* (WOWII), about 450 machine-generated conjectures with a status letter each.

## 2. Extended candidate pool and triage

Pool: the 160 WOWII entries with status "O" in the 2026-07-23 snapshot (`src/wow_open.txt`, definitions in `src/defs_clean.txt`). Reasons for choosing it: statements are explicit inequalities between computable invariants; trees can be enumerated exhaustively; a counterexample is checkable by an independent program.

What I found about the pool:

- It is being mined heavily. In `google-deepmind/formal-conjectures`, 55 of 66 WOWII declarations are already tagged solved, and the issue tracker mentions about 100 WOWII numbers (`src/fc_issues.txt`).
- Several "open" entries are false on tiny trees under the literal definitions (for example 364 fails on P4, 374 on P3 under my reading). DeLaViña notes for 337 and 338 that this points to a transcription or interpretation problem. I did not count such cases as resolutions.
- I swept 13 tree conjectures not mentioned in the tracker (241, 242, 342, 343, 344, 356, 358, 359, 369, 374, 375, 377, 380) on all trees with n ≤ 15 (`scripts/sweep_trees.py`). 374 and 375 fail immediately (definition reading doubtful); the other 11 have no counterexample. This is evidence only.

Order of attack: 372 (formalized, tagged open in the fetched file, half done by a 2009 note) → 344 and 343 (reduce to a published theorem).

Other candidate sources considered and set aside: OEIS conjectures (another agent of this campaign works in `conj/oeis/`), erdosproblems.com (heavily contested, mostly infinite statements), the repo's finite remainders (Section 1a, too large).

## 3. Definitions (as in WOWII)

- γt(G): least size of a set D such that every vertex of G has a neighbour in D (definition 94).
- A(G), annihilation number: with degrees d1 ≤ … ≤ dn, the largest k such that d1+…+dk ≤ |E(G)| (definition 89).
- L: vertices of degree 1. S: support vertices, i.e. vertices adjacent to a leaf (definition 107). N(X): vertices adjacent to at least one vertex of X (definition 46).
- <X>: induced subgraph (definition 100); its number of components is c(<X>) (definition 117).

For a tree with n > 2 no two leaves are adjacent, so N(L) = S and N(L) ∪ L = S ∪ L.

## 4. Conjecture 344: proof

**Theorem (DHH).** For every tree T with at least two vertices, γt(T) ≤ A(T) + 1.
W. J. Desormeaux, T. W. Haynes, M. A. Henning, *Relating the annihilation number and the total domination number of a tree*, Discrete Applied Mathematics 161 (2013) 349–354. Their annihilation number is the same quantity as WOWII definition 89. I did not re-derive this theorem; I checked it numerically on all trees with n ≤ 18.

**Lemma.** Let T be a tree with n > 2 and suppose <S ∪ L> is connected. Then V(T) = S ∪ L and γt(T) ≤ A(T).

*Proof.* Suppose w ∉ S ∪ L. Then deg(w) ≥ 2, so T − w has at least two components. Each component K contains a leaf of T: if |K| = 1 its vertex is a leaf of T; if |K| ≥ 2 then K is a tree with at least two leaves, at most one of which is the neighbour of w, and any other is a leaf of T. Take leaves x, y of T in different components of T − w. The only x–y path in T passes through w, which is not in S ∪ L, so x and y lie in different components of <S ∪ L>. This contradicts connectedness. Hence V = S ∪ L.

If |S| = 1, T is the star K_{1,n−1}, so γt = 2. Its n−1 leaves have degree sum n−1 = |E|, so A ≥ n−1 ≥ 2 = γt.

If |S| ≥ 2: T − L = <S> is a tree on at least two vertices, so every support vertex has a neighbour in S; every leaf has its neighbour in S. So S is a total dominating set and γt ≤ |S|. Distinct support vertices have distinct leaf neighbours, so |L| ≥ |S|. The |L| smallest degrees are all 1 and sum to |L| ≤ n−1 = |E|, so A ≥ |L| ≥ |S| ≥ γt. ∎

**Theorem 1 (WOWII 344).** If T is a tree on n > 2 vertices, then γt(T) ≤ A(T) − 1 + c(<N(L) ∪ L>).

*Proof.* Let c = c(<S ∪ L>) ≥ 1. If c ≥ 2, DHH gives γt ≤ A + 1 ≤ A − 1 + c. If c = 1, the Lemma gives γt ≤ A = A − 1 + c. ∎

**Corollary (WOWII 343).** "If T is a tree on n > 2 vertices with degree 2 vertices, then γt ≤ A(T)+ ⌈half of number of components of <D2>⌉, where D2={v| deg(v) = 2}". Since D2 ≠ ∅, the ceiling is at least 1, and DHH gives the claim.

**Not settled: 342** ("γt ≤ A(T) + ⌈half of number of isolates of <S(T)>⌉"). DHH gives it when <S> has an isolated vertex. When it has none one needs γt ≤ A(T), which I did not prove (no counterexample for n ≤ 15).

### Verification

`scripts/verify344.py` (run with the venv's Python, needs networkx): all 205,002 trees with 3 ≤ n ≤ 18. It checks DHH, Conjecture 344, Conjecture 343 and each claim of the Lemma (V = S ∪ L, γt ≤ max(2,|S|) ≤ A whenever <S ∪ L> is connected). γt comes from a tree DP, cross-checked against brute force over subsets for n ≤ 12. Output: `all 205002 trees OK; T[S u L] connected in 7235 ; equality in 344 for 6`. This is a consistency check of the written proof, not part of it.

## 5. Conjecture 372: independent proof (already resolved by others)

Statement (WOWII, 18 Feb 2009): "If T is a tree on n>2 vertices, then γT(T) ≥ vc(T)/(p(T) - 1)", with vc the vertex cover number and p the path covering number. The list's own note (Aug 2009) derives the case p ≥ 3 from γt ≥ (2/3)(vc+1). For paths (p = 1) the right side is undefined.

**Prior resolution.** J. J. Gebendorfer, *Total domination and vertex covers of trees covered by two paths*, DOI 10.13140/RG.2.2.25035.55849 (manuscript dated 28 Oct 2026 according to a Lean repository citing it); Lean proofs at `github.com/8xp4jtb47i5h/wowii372-lean` and `github.com/josh-hurst/wowii372-additive-lean` (the latter claims the stronger τ ≤ γt + p − 2); formal-conjectures PR #8305 of 2026-11-26 marks it solved. I found these only after finishing my proof and did not read them, so I cannot say whether the arguments coincide. No novelty is claimed.

**My proof.**

*Lemma 1.* For every tree with n ≥ 2, γt ≥ (2/3)(vc + 1). Let D be a minimum total dominating set and k the number of components of T[D]. Each component has at least 2 vertices, so k ≤ |D|/2 and T[D] has |D| − k edges. Each vertex outside D has a neighbour in D, giving at least n − |D| further edges. So T − D has at most (n−1) − (|D|−k) − (n−|D|) = k − 1 edges. D plus one endpoint of each of those edges is a vertex cover: vc ≤ |D| + k − 1 ≤ (3/2)γt − 1. For p ≥ 3 this gives vc/(p−1) ≤ vc/2 < (2/3)(vc+1) ≤ γt.

*Theorem 2.* If p(T) ≤ 2 and n ≥ 2, then γt(T) ≥ vc(T).

Structure: the two covering paths use n − 2 edges, so exactly one further edge uv joins them. Hence T = T(a,b,c,d): adjacent vertices u, v; u carries two pendant paths ("arms") with a and b vertices, v carries arms with c and d vertices (lengths may be 0).

Open packing bound: if no two vertices of a set P have a common neighbour, then γt ≥ |P|, because a total dominating set needs a neighbour of each vertex of P and these are distinct.

Cover: in an arm with ℓ vertices x1,…,xℓ (x1 next to the root) take x_{ℓ−1}, x_{ℓ−3}, …; add u if u has an arm of odd length, add v likewise, and add u if neither was added. This is a vertex cover of size B(a,b,c,d) = Σ⌊ℓ/2⌋ + max(1, [u has an odd arm] + [v has an odd arm]).

Reduction: write ℓ = 4q + r with 0 ≤ r ≤ 3 for each arm, and let T' = T(r_a,r_b,r_c,r_d). Given an open packing P' of T', add in each arm the vertices x_{r+4t+3}, x_{r+4t+4} for t = 0,…,q−1. Added pairs are adjacent; consecutive pairs are at distance 3; the nearest vertex of T' to x_{r+3} is at distance 3. So the result is an open packing of size |P'| + 2Σq, and B(T) = B(T') + 2Σq.

Finite part: for all 256 residue tuples, T' has an open packing of size at least B(T'). Then γt(T) ≥ |P| ≥ B(T) ≥ vc(T). ∎

**Verification.**
- `scripts/certify372.py` writes `scripts/certificates372.json` (256 explicit packings and covers; minimum slack 0).
- `scripts/check372.py`, written separately, rebuilds each tree and checks from the definitions: open packing, vertex cover, |P| ≥ |C| = B. It also carries out the extension construction for all 20,736 arm tuples with arms ≤ 11. Both checks pass.
- `scripts/exhaustive372.py`: all 5,445 trees with 3 ≤ n ≤ 14, γt and vc by brute force, p by DP (cross-checked by brute force for n ≤ 9): the conjecture for p ≥ 2, Theorem 2 and Lemma 1 all hold; 171 trees have p ≤ 2, 47 of them with γt = vc.

## 6. Prior-art check for 344 and 343

- Web searches (standard and extended) for WOWII 342/343/344 with "annihilation number", "total domination", "support", "leaves": no resolution found.
- `google-deepmind/formal-conjectures`: no file, issue or PR for 342, 343 or 344 (issue search by number and by "annihilation"). Issues #7242 and #7388 concern the general-graph inequality γt ≤ a + 1, not these entries.
- GitHub repository search for "wowii 344" and similar: nothing.
- The DHH paper (2013) is later than the conjectures (2009). I could not read its full text, so I do not know whether it remarks on 343 or 344. The WOWII list still shows both as open.

Limits: ResearchGate preprints and private registries (for example the Palomar registry that hosts other WOWII proofs) were not searchable in full. One author is visibly working through this block of the list, so an unpublished or unindexed prior proof is possible.

## 7. Importance

Low. Conjecture 344 is a machine-generated inequality; its proof is a two-case corollary of a known theorem plus a ten-line lemma. Conjecture 343 is a one-line corollary of the same theorem. The contribution is a status correction for two list entries. The 372 proof is cleaner and self-contained but is a rediscovery.

## 8. What remains uncertain

- Theorem 1 depends on the DHH theorem, which I cite and did not re-prove (only checked for n ≤ 18).
- Prior art for 343/344 outside indexed sources cannot be excluded.
- The statement was read from the 2026-07-23 archive snapshot; the repository mentions a 2026-11-05 catalogue PDF whose URL returned 404, so I could not confirm the entry's current status letter.
- The nine other swept conjectures that survived (241, 242, 342, 356, 358, 359, 369, 377, 380) are untouched beyond the n ≤ 15 evidence.

## 9. Files

- `REPORT.md`: this file.
- `scripts/verify344.py`: cross-check for Section 4.
- `scripts/certify372.py`, `scripts/certificates372.json`, `scripts/check372.py`, `scripts/exhaustive372.py`, `scripts/explore372.py`: Section 5.
- `scripts/sweep_trees.py`: exploration sweep of Section 2.
- `src/`: downloaded sources (WOWII snapshot, definitions, formal-conjectures WOWII Lean files, issue list).
- `venv/`: Python environment with networkx.

Run, from `scripts/`: `../venv/bin/python verify344.py 18`, `python3 certify372.py`, `python3 check372.py 11`, `../venv/bin/python exhaustive372.py 14`.
