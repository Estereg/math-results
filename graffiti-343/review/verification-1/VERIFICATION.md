# WOWII Conjecture 343: verification and Lean formalization

Date: 2026-11-27 (UTC 17:57–18:16). Under review: `REPORT.md` (Sections 1–5, 9) in this directory.
Nothing was posted, pushed, or committed.

## Verdict

- **Statement.** `REPORT.md` quotes the catalogue entry exactly, including the complement in A(T̄).
- **Proof.** Correct. I re-derived Theorem B (2γt ≤ n + c(<D2>) except for the paths P_{4k+2}) case by case and found no gap. An independent brute-force check over all 1,346,022 trees with 3 ≤ n ≤ 20 agrees with every lemma.
- **Lean.** Conjecture 343 is now **completely formalized** in Lean 4 + Mathlib, with no hypotheses left open. It depends only on `propext`, `Classical.choice` and `Quot.sound`. The Lean proof uses a different, shorter route than Theorem B (Section 4).
- **Prior art (new since REPORT.md was written).** `levzzz5154/open-problems-lean` published a complete Lean proof of 343 on **2026-11-27 at 14:24:54 UTC**. Its CI run on that commit succeeded. That repository was created about 9.7 hours *after* the repository holding `REPORT.md`. If ours was public from creation, which I could not confirm, the written proof appeared first; either way it no longer stands alone. The "no earlier resolution" wording in `REPORT.md` and in the top-level `README.md` must be revised. Section 3.

## 1. Statement

Source: `https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/{conjectures,definitions,comments}.json`, fetched 2026-11-27 17:57 UTC into the new directory `dl/` and read with `python3 -I`. SHA-256:
`conjectures.json` `be996f26…aaadb`, `definitions.json` `3939e996…2418`, `comments.json` `0f4e5791…336c`. These are identical to the copies the earlier referee fetched at 04:25 UTC.

Entry 343, verbatim:

```
{"id": 343, "status": "open", "substatus": null, "statement": "<p><i>If T is a tree on n &gt; 2 vertices with degree 2 vertices,  then &gamma;<sub>t</sub> &le; A(<span style=\"text-decoration: overline\">T</span>)+ &lceil;half of number of components of &lt;D<sub>2</sub>&gt;&rceil;, where D<sub>2</sub>={v| deg(v) = 2}</i></p>", "comment": [], "counterexample-urls": [], "date-of-announcement": "Feb. 18, 2009", "heuristic": "dalmatian", "batch": "Upper bounds on Total Domination number γt of a Tree", "keywords": [], "definitions": [94, 31, 89, 117]}
```

Curator comment (`comments.json`): `{"id": 343, "comment": ["<p>Feb. 18, 2009.</p>"]}`, the date only. Status: `open`, substatus `null`.

Definitions listed by the entry, verbatim (HTML tags stripped):

- **94:** "Total domination number of G is denoted by γt(G). A subset of the vertices, Dt, of the graph is called a total dominating set of the graph if for every vertex v of the graph is adjacent to a vertex of Dt. The total domination number of a graph is the size of a smallest total dominating set of the graph."
- **31:** "The complement graph of a graph G is denoted by Ḡ or G^c. … the graph on the same vertex set such that u and v are adjacent in Ḡ if and only if they are not adjacent in G."
- **89:** "Annihilation number is denoted by A(G) … let d1, d2, …, dn be the degree sequence of a graph G arranged in non-decreasing order. A(G) is the largest integer k such that the sum of the first k terms of the sequence is at most half the sum of the entire sequence (i.e. the size of G)."
- **117:** "A component of a graph is a maximal connected subgraph. We use c(G) to denote the number of components of G …"
- **100** (not listed in the entry, but the notation <·> is used): "Subgraph induced by S denoted by <S> or G[S] is a graph with vertex set S and edge set E(S) = {(u,v): u and v in S and u is adjacent to v in G}."

Reading used: γt = γt(T); A(T̄) = annihilation number of the complement of T; D2 = vertices of degree 2 **in T** (T is the only graph in the hypothesis, and "with degree 2 vertices" refers to T); <D2> is induced in T; "half … ⌈ ⌉" = ⌈c(<D2>)/2⌉.

A deliberately unnatural alternative reading, with D2 taken as the degree-2 vertices of T̄, also has no counterexample for n ≤ 20. It applies to only 3 trees per order, those with a vertex of degree n − 3.

## 2. Hostile review of REPORT.md

### 2.1 By hand

I re-derived every case of Theorem B: diameter 2 and 3; Case 1 (two leaves at one support); Case 2 (two pendant P2 at v2); Case 3B (a leaf at v2); Case 3A-i (deg v3 = 2, with sub-cases deg v4 = 2, 3, ≥ 4, n′ ∈ {1, 2}); and Case 3A-ii (α), (β), (γ). Each case includes its "T′ exceptional" branch. For each case I checked four things: T′ is a tree with n′ ≥ 3; γt(T) ≤ γt(T′) + k (the TDS exchange arguments in Cases 2 and 3A-ii(α) are valid, since the replaced vertex dominated only one vertex, which the new vertex dominates); the claimed change of D2 and c2; and the arithmetic. Exhaustiveness holds because Cases 2 and 3B are "for some longest path", so 3A means "for every longest path". No error found. Points checked specifically:

- **n = 3, 4.** P3: γt = 2, c2 = 1, 4 ≤ 4. P4: c2 = 1, 4 ≤ 5. K_{1,3}: c2 = 0, 4 ≤ 4.
- **Stars, n ≥ 4.** c2 = 0 (excluded by the hypothesis, but the bound still holds). A(T̄) = 1 + ⌊(n−1)/2⌋ ≥ 2 = γt.
- **Paths.** Exceptional exactly for n ≡ 2 (mod 4), with 2γt = n + 2 = n + c2 + 1. Corollary C handles them separately: γt = n/2 + 1 = ⌊n/2⌋ + ⌈1/2⌉. The other paths satisfy Theorem B.
- **Fact 1 on the complement.** It holds for every graph, including disconnected ones (T̄ of a star has an isolated vertex). I found the exact value: **A(T̄) = ⌊n/2⌋ + [n odd and T has at least (n−1)/2 leaves]**. This follows from Def. 89 because |E(T̄)| = (n−1)(n−2)/2, and I checked it for all n ≤ 20. So Fact 1 is tight up to 1, and 343 is essentially equivalent to γt ≤ ⌊n/2⌋ + ⌈c2/2⌉. No proof can avoid a bound of Theorem B's strength.
- **Ceiling arithmetic.** ⌊(n + c)/2⌋ ≤ ⌊n/2⌋ + ⌈c/2⌉ is correct. In Lean it is discharged by `omega`.

### 2.2 Independent brute-force checker

`verify/check343.py` is new code written from the catalogue definitions only; it shares nothing with the scripts in this directory or in `referee/`.

- Trees come from leaf augmentation with a centre-rooted AHU canonical form. Counts match OEIS A000055 for every n. For n ≤ 8 the generated set equals the isomorphism classes of all labelled trees from Prüfer sequences.
- γt is computed by a 4-state tree DP. For n ≤ 13 it is cross-checked against exhaustive search over all vertex subsets (2,286 trees).
- c2 comes from union-find. A(T) and A(T̄) are computed from Def. 89 on an explicitly built complement adjacency matrix.

Checked on every tree with 3 ≤ n ≤ 20 (log `verify/check343_n20.log`, 5 min 17 s): Fact 1 and the closed form of A(T̄); A(T̄) ≤ A(T); c2 = |D2| − #edges inside D2; Theorem B, with the set of violators of 2γt ≤ n + c2 equal to exactly {P_{4k+2}}, where 2γt = n + 2; Corollary C; Conjecture 343 with and without D2 ≠ ∅; and the two lemmas of the Lean route (Section 4).

| n | trees | brute-forced | P_{4k+2} | 2γt = n+c2 | equality in 343 | D2 = ∅ |
|---|---|---|---|---|---|---|
| 3–13 | 2,286 | 2,286 | 2 | 29 | 64 | 107 |
| 14 | 3,159 | — | 1 | 12 | 13 | 78 |
| 15 | 7,741 | — | 0 | 19 | 121 | 132 |
| 16 | 19,320 | — | 0 | 33 | 33 | 249 |
| 17 | 48,629 | — | 0 | 52 | 410 | 445 |
| 18 | 123,867 | — | 1 | 83 | 84 | 842 |
| 19 | 317,955 | — | 0 | 138 | 1,315 | 1,561 |
| 20 | 823,065 | — | 0 | 235 | 235 | 2,988 |

There are no failures. The equality counts 84 (n = 18) and 1,315 (n = 19) agree with `REPORT.md`. I did not reproduce its n = 21, 22 runs or its count "664 at n = 22".

## 3. Prior art (searched 2026-11-27, 17:30–18:15 UTC)

- **`levzzz5154/open-problems-lean`.** Repository created 2026-11-27T14:24:56Z; single commit `5fac952e5e` (2026-11-27T14:24:54Z); Lean v4.19.0. It contains `Graffiti343.lean`, theorem `Graffiti.graffiti343 : totalDominationNumber T ≤ annihilationNumber Tᶜ + (degreeTwoComponents T + 1)/2` for trees with n > 2, **without** the D2 ≠ ∅ hypothesis. Its README lists 343 as "Proved". The GitHub Actions run on that commit concluded `success`.
  - Static inspection only (I did not run their code): no `sorry`, `admit`, `native_decide` or `axiom` in any `.lean` file.
  - Their annihilation number is the maximum |D| over vertex sets D with Σ_{v∈D} deg v ≤ |E|. That equals Def. 89, but they do not state Def. 89 literally.
  - Their proof is the "support bound" route: 2γt ≤ n + #(support vertices of degree 2), via a depth-mod-4 colouring, plus a separate lemma comparing that count with c(<D2>).
  - **This is a public, machine-checked proof of 343.**
- **Our own repository `Estereg/math-results`.** Created on GitHub 2026-11-27T04:45:39Z. Its first commit `ca64beb` (04:45:32Z) contains `graffiti-343/REPORT.md`. The repository is public now. The GitHub events API returned no events, so I could not confirm that it was public from the moment of creation. If it was, the written proof here predates levzzz5154 by about 9.7 hours. Either way, `README.md` line 18 ("none found before 2026-11-28") is now wrong and should name levzzz5154 (I did not edit it; it is outside this task's scope).
- **GitHub code search.** `graffiti343` returns only levzzz5154 (3 files). `wowii 343`, `"Conjecture 343"` and `Graffiti.pc 343` return only levzzz5154, statement corpora and screening scripts (`txmy/ultra-mathematician`, `Kuberwastaken/c5-k4`, unrelated "v343" files).
- **`vjdad4m/maths`** (HEAD `609fce02cf`, 2026-11-27T17:59:53Z). It has `graffiti-342` and `graffiti-344` but no `graffiti-343`, and its README does not mention 343 or "annihil".
- **`google-deepmind/formal-conjectures`.** `FormalConjectures/WrittenOnTheWallII/` has no file for 343. PR and issue search for "343 annihilation", "GraphConjecture343" and "Conjecture 343 tree" returns only the unrelated PR #343 (2025-07-09, triangle-free degree sequences).
- **Web and literature.** No proof of 343 found on arXiv, Zenodo, ResearchGate or UHD pages. Related published results, none of which implies 343 or Theorem B:
  - Chellali–Haynes: γt(T) ≤ (n + s)/2, where s counts support vertices (quoted in Krzywkowski, [yadda.icm.edu.pl](https://yadda.icm.edu.pl/baztech/element/bwmeta1.element.baztech-article-AGHT-0007-0012/c/Krzywkowski.pdf), and in [arXiv:1501.01511](https://arxiv.org/pdf/1501.01511)).
  - DeLaViña–Larson–Pepper–Waller (2010): γt(T) ≤ (n + |S*|)/2 (catalogue 332).
  - Henning–Yeo, [EJC 14 (2007) R65](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r65): graphs with minimum degree ≥ 2, so not trees.

  The support bound 2γt ≤ n + s2 used in the Lean proof strengthens Chellali–Haynes, since s2 ≤ s. I did not find it in the literature, but my search was not exhaustive, and I did not consult Henning–Yeo's book *Total Domination in Graphs*.

## 4. Lean formalization

Files: `lean/Graffiti343.lean` (root) and `lean/Graffiti343/{Defs,Annihilation,Tree,Domination,Components,Main,Audit}.lean`, 683 lines in total. It compiles against Lean v4.35.0 and Mathlib v4.35.0. **Nothing is left as a hypothesis.** It uses no `sorry`, `admit`, `native_decide` or `axiom`.

**Definitions** (`Defs.lean`), each following the catalogue:

- `IsTotalDominating G D := ∀ v, ∃ w ∈ D, G.Adj v w`.
- `totalDominationNumber G := sInf {k | ∃ D, IsTotalDominating G D ∧ D.card = k}`. This is "the size of a smallest TDS". It is 0 when no TDS exists, which never happens for trees with n ≥ 2.
- `degreeSeq G` is the multiset of degrees, sorted by `≤`.
- `annihilationNumber G := Nat.findGreatest (fun k => 2 * (degreeSeq G).take k |>.sum ≤ (degreeSeq G).sum) n`. This is literally "largest k such that the sum of the first k terms is at most half the sum of the entire sequence". `sum_degreeSeq` proves that sum equals 2|E|.
- `degTwo G` = {v | deg v = 2}.
- `numCompDegTwo G := Nat.card (G.induce (degTwo G)).ConnectedComponent`.
- The complement is Mathlib's `Tᶜ`, and a tree is `T.IsTree` on a `Fintype` V with n = `Fintype.card V`.

**Main theorem** (`#check` output):

```
@graffiti_343 : ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] (T : SimpleGraph V)
  [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    2 < Fintype.card V →
      (degTwo T).Nonempty → totalDominationNumber T ≤ annihilationNumber Tᶜ + ⌈↑(numCompDegTwo T) / 2⌉₊
@graffiti_343_nat : ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] (T : SimpleGraph V)
  [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    2 < Fintype.card V →
      (degTwo T).Nonempty → totalDominationNumber T ≤ annihilationNumber Tᶜ + (numCompDegTwo T + 1) / 2
```

Translation choices:

- n > 2 is `2 < Fintype.card V`.
- "With degree 2 vertices" is `(degTwo T).Nonempty`.
- The ceiling is the rational ceiling `⌈(c : ℚ)/2⌉₊`. `natCeil_half` proves it equals `(c + 1) / 2`.

**Proof route.** This is not Theorem B; formalizing the longest-path case analysis would have cost much more.

1. `half_card_le_annihilationNumber`: ⌊n/2⌋ ≤ A(G) for every finite simple graph (Fact 1), via a sorted-list lemma.
2. `support_bound`: 2γt ≤ n + s2, or s2 = 0 and 2γt ≤ n + 1. Here s2 is the number of support vertices of degree 2.
   - Let S be the support vertices. Pick one leaf at each support of degree ≠ 2 (the set R).
   - Root T at a leaf r. When s2 ≥ 1, take r to be the leaf of a degree-2 support, so that r ∉ R.
   - Colour by depth mod 4 ∈ {0, 1}. S ∪ (U ∩ K) and S ∪ (U ∖ K) are both total dominating sets, where U = V ∖ (S ∪ R). A non-root vertex with no support neighbour has its parent and a child in U, and their colours differ.
3. `card_supports_degTwo_le`: s2 ≤ c(<D2>), or s2 ≤ 2. If two degree-2 supports lie in one component of <D2>, then their path together with the two leaves is closed under adjacency, so it is the whole tree.
4. `omega` combines these with c(<D2>) ≥ 1, which is where the hypothesis D2 ≠ ∅ is used.

Steps 2 and 3 follow the route of levzzz5154, whose code I read first; the code here is my own. The D2 ≠ ∅ hypothesis is used only when s2 = 0 and n is odd. levzzz5154 avoid it by colouring each component of T − R separately. I did not formalize that strengthening, nor Theorem B itself.

**Axiom audit** (`lake env lean Graffiti343/Audit.lean`):

```
'Graffiti343.graffiti_343' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.graffiti_343_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.totalDominationNumber_le_half_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.support_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.card_supports_degTwo_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.half_card_le_annihilationNumber' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.natCeil_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`Audit.lean` also includes sanity checks:

- A non-vacuity example: P3 satisfies all three hypotheses.
- `#eval` values matching hand computation: A(P5) = 3, A(P̄5) = 3, A(P̄6) = 3, and the degree sequence of P̄5 is `[2, 2, 2, 3, 3]`.

**Not formalized:** Theorem B of `REPORT.md`, which is not needed for 343; the version of 343 without D2 ≠ ∅; and the A(T̄) closed form, which is only checked numerically.

## 5. Action items outside this directory (not done)

- `README.md` line 18 and the 343 paragraph: credit `levzzz5154/open-problems-lean` (public Lean proof, 2026-11-27 14:24 UTC), mention the Lean formalization here, and drop "none found before 2026-11-28".
- `lean/lakefile.toml`: `Graffiti343` is not in `defaultTargets`. CI runs plain `lake build`, so `scripts/check_lean_hygiene.sh` would fail to compile `Graffiti343/Audit.lean`, because `Graffiti343.Main` would not be built. Add `"Graffiti343"` to `defaultTargets`.

## 6. Reproduce

```
# catalogue (fresh empty directory; read as data)
mkdir dl2 && cd dl2 && for f in conjectures definitions comments; do curl -sS -o $f.json \
  https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/$f.json; done

# brute force (about 5 min, about 2 GB RAM); run from a directory outside the repo
python3 -I graffiti-343/verify/check343.py 20 13

# Lean (from lean/)
export PATH=$HOME/.elan/bin:$PATH
flock /tmp/mr-lake.lock lake build Graffiti343
lake env lean Graffiti343/Audit.lean
```

On this machine Lean could not start under `ulimit -v 7000000`: memory-mapping Mathlib's `.olean` files alone takes about 6.5 GB of virtual memory, and thread creation then fails. Every Lean run here was therefore capped at 7 GB of real memory instead, with `systemd-run --user --scope -p MemoryMax=7G -p MemorySwapMax=0`, one process at a time. The previous attempt's `dl/` was moved to the session scratchpad, not deleted; its three files were byte-identical to the fresh download.
