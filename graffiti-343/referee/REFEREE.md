# Referee 3: WOWII / Graffiti.pc Conjecture 343

Date: 2026-11-27 (checks run 04:20–04:35 UTC). Under review: `../wowii342/REPORT.md`, Sections 1–5 and 9.
Nothing was posted, pushed or submitted. The files under review were not modified.

## Verdict

**CORRECT.** The proof is complete and it proves the exact catalogue statement, with A(T̄).
I found no error, no missing case and no counterexample. I found no earlier proof of 343 or of Theorem B.
Three presentation points are listed in Section 3; none is a mathematical gap.

Importance: low. Novelty: Theorem B looks new but is a routine one-page induction.

## 1. Statement fidelity

Fetched by me, 2026-11-27 04:25 UTC, from
`https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json`
(sha256 `be996f26…aaadb`, 526 entries; copy in `src/conjectures.json`). Entry 343, verbatim:

```
{"id": 343, "status": "open", "substatus": null, "statement": "<p><i>If T is a tree on n &gt; 2 vertices with degree 2 vertices,  then &gamma;<sub>t</sub> &le; A(<span style=\"text-decoration: overline\">T</span>)+ &lceil;half of number of components of &lt;D<sub>2</sub>&gt;&rceil;, where D<sub>2</sub>={v| deg(v) = 2}</i></p>", "comment": [], "counterexample-urls": [], "date-of-announcement": "Feb. 18, 2009", "heuristic": "dalmatian", "batch": "Upper bounds on Total Domination number γt of a Tree", "keywords": [], "definitions": [94, 31, 89, 117]}
```

Rendered: *If T is a tree on n > 2 vertices with degree 2 vertices, then γt ≤ A(T̄) + ⌈half of number of components of <D2>⌉, where D2 = {v | deg(v) = 2}.*

Second source: Wayback snapshot `20260726061534` of `cms.dt.uh.edu/.../wowII/all.html` (`src/wayback_all_20260726.html`).
Same wording, same `<span style="text-decoration: overline">T</span>`, status letter "O" (open), definitions `(94, 31, 89)`, comment "Feb. 18, 2009."
The legacy hosts `cms.dt.uh.edu` and `cms.uhd.edu` timed out on http and https.

Symbol by symbol, against `definitions.json`:

| Symbol | Catalogue definition | Report | Match |
|---|---|---|---|
| A(·) | def. 89: degrees in non-decreasing order, largest k with sum of first k terms at most half the degree sum (the size) | same | yes |
| T̄ | def. 31: complement graph, listed among the definitions of 343 | A applied to the complement | yes |
| γt | def. 94: every vertex adjacent to a vertex of the set | same | yes |
| <D2> | def. 100: induced subgraph; D2 = {v : deg(v) = 2}, degree taken in T | same | yes |
| components | def. 117: c(G) | same | yes |
| ⌈half of …⌉ | ceiling of c/2 | ⌈c2/2⌉ | yes |
| hypotheses | n > 2, T has a vertex of degree 2 | proved for all n ≥ 3, hypothesis not used | yes (stronger) |

The quotation in REPORT.md Section 1 is exact. `comments.json` has only the date for 343. The catalogue has no "resolved" flag, author or note for 343.

The ceiling is needed: γt ≤ A(T̄) + ⌊c2/2⌋ fails for P6 and for 1, 2, 1, 4, 9, 1, 19, 52, 1, 138 trees at n = 7, 9, 10, 11, 13, 14, 15, 17, 18, 19.

## 2. A(G) ≥ ⌊n/2⌋ for every graph

My proof. Let d1 ≤ … ≤ dn and k = ⌊n/2⌋. Pair d_i with d_{n+1−i} for i ≤ k. These pairs use 2k distinct indices and d_i ≤ d_{n+1−i}, so d1 + … + dk ≤ d_{n−k+1} + … + dn. Adding the left side to both sides, 2(d1 + … + dk) ≤ Σ d_i = 2|E|. Hence the first k terms sum to at most |E| and A(G) ≥ k. No assumption on G is used: isolated vertices, disconnected graphs and the empty graph are covered.

This is the report's Fact 1. Its wording ("at most the k largest, hence at most the sum of the other n − k") is correct.

Computation (`annih_all_graphs.c`, `annih_all_graphs.log`): all labelled graphs on 1 to 7 vertices (2,097,152 at n = 7): no graph with A < ⌊n/2⌋. Equality occurs, so the bound is sharp.
Complements of trees: A(T̄) ≥ ⌊n/2⌋ and A(T) ≥ ⌊n/2⌋ for all trees with 3 ≤ n ≤ 22 (`ref3` logs, column `failA>=n/2`).

## 3. Theorem B, read line by line

Statement: for a tree with n ≥ 3, 2γt ≤ n + c2, except 2γt ≤ n + 2 for P_{4j+2}, j ≥ 1.

I checked each step by hand:

- Base d = 2 (stars, including P3 with c2 = 1) and d = 3 (double stars, including P4): correct. P3 and P4 are not exceptional.
- Case 1 (a support vertex with two leaves): k = 0, c2 rises by at most 1, gain ≥ 0. Exceptional T′ forces T = path plus a leaf at x2, where 2γt ≤ 4j + 4 = n + 1. Correct.
- Structure below a longest path once Case 1 is excluded (deg v1 = 2; children of v2 are a leaf or tops of pendant P2's): correct.
- Case 2: the exchange v0 → v2 is valid, k = 1, c2 drops by at least 1, gain ≥ 3 = 2k + 1. This covers an exceptional T′ without separate treatment. Correct.
- Case 3B: deg v2 = 3 follows from the failure of Cases 1 and 2. k = 1, gain ≥ 2. Exceptional T′: c2(T) = 2, n = 4j + 4, bound 4j + 6. Correct.
- Case 3A: "deg v1 = deg v2 = 2 for every longest path" is what the classification of the children of v3 needs, and it is quantified correctly. The path c0 c1 c v3 … vd has length d, so it is a longest path.
- 3A-i: P5 and P6 handled directly. The three sub-cases for deg v4 are right. For exceptional T′ with v4 internal, the two outer segments cannot both be empty (that needs i = 2 = 4j + 1). Correct.
- 3A-ii (α), (β), (γ): k and gain are right in each. The exchange v1 → v3 in (α) is valid. The exceptional sub-cases have c2(T) = 2, 3, 3 with n = 4j + 4, 4j + 5, 4j + 5. Correct.
- Every reduction gives n′ ≥ 3 and n′ < n. The case list is exhaustive.

Presentation points (not gaps):

1. 3A-i, sub-case deg v4 = 2, uses silently that a component of <D2> in a tree is a path and that K starts at v1 (v0 is a leaf). One sentence would make "the rest of K is connected or empty" explicit.
2. The proof never needs the exact value of γt(P_n). The bound γt(P_{4j+2}) ≤ 2j + 2 comes out of the induction itself. The parenthetical remark about the known value could say so.
3. Section 4 could state that for a path with n ≥ 3 the set D2 has n − 2 vertices and <D2> has one component, so c2 = 1. The value n − 2 is the size of D2, not c2.

Corollary C. Non-exceptional: γt ≤ ⌊(n + c2)/2⌋ ≤ ⌊n/2⌋ + ⌈c2/2⌉. Exceptional: γt ≤ n/2 + 1 = ⌊n/2⌋ + ⌈1/2⌉. Then Fact 1 for T̄. Correct.

## 4. Independent computation

Code: `ref3.c` (mine; no code from the authors or the earlier referees). Logs: `ref3_n3-16.log`, `ref3_n17-22.log`.

- Generator: Beyer–Hedetniemi level sequences of all rooted trees. Rooted counts match OEIS A000081 for 3 ≤ n ≤ 22 (97,055,181 at n = 22). Free representatives are selected by centre plus canonical code; counts match A000055 (5,623,756 at n = 22).
- γt: my own 4-state tree DP, equal to subset brute force on every rooted tree with n ≤ 13.
- A(T̄) from complement degrees n − 1 − d and C(n,2) − (n − 1) edges.

Results, every tree with 3 ≤ n ≤ 22:

| Check | Failures |
|---|---|
| Theorem B (2γt ≤ n + c2; on P_{4j+2}: 2γt ≤ n + 2 and c2 = 1) | 0 |
| γt ≤ ⌊n/2⌋ + ⌈c2/2⌉ | 0 |
| Literal 343, trees with a degree-2 vertex | 0 |
| Same inequality, trees with no degree-2 vertex | 0 |
| A(T̄) ≥ ⌊n/2⌋, A(T) ≥ ⌊n/2⌋ | 0 |
| A(T̄) > A(T) | never |

The exception is needed and is exactly as stated: P6, P10, P14, P18, P22 have 2γt = n + 2 = n + c2 + 1, and no other tree with n ≤ 22 violates 2γt ≤ n + c2.
P6: γt = 4, complement degrees 3,3,3,3,4,4 with 10 edges, A(T̄) = 3, so 4 ≤ 3 + 1 with equality.
P10: γt = 6, complement degrees 7 (eight times), 8, 8 with 36 edges, A(T̄) = 5, so 6 ≤ 5 + 1 with equality.

My equality counts agree with the report: 2γt = n + c2 for 664 trees at n = 22; equality in literal 343 for 84 trees at n = 18 and 1,315 at n = 19.

I did not rerun the authors' step-by-step proof checker. I read the proof by hand instead.

## 5. Prior art (searched 2026-11-27, 04:25–04:35 UTC)

Nothing dated before 2026-11-28 resolves 343 or proves Theorem B.

- Catalogue: 343 is `"status":"open"`, no comment beyond the 2009 date.
- `vjdad4m/maths`, HEAD `94b2b477f2` (2026-11-27T04:07:03Z), 369 paths: `graffiti-342` and `graffiti-344` exist (commit `3f9a1b5780`, 2026-11-25T23:59:16Z for 342), no `graffiti-343`, and 343 is not in the README index.
- `google-deepmind/formal-conjectures`: no `GraphConjecture342/343/344.lean` in `FormalConjectures/WrittenOnTheWallII`. Issue and PR search for "343" and "annihilation" gives only unrelated items (#7242 and PR #7388 on γt ≤ a + 1 for general graphs; PR #8321 on 400c).
- GitHub repository search for "wowii" and "graffiti.pc" (91 repositories): none on 343.
- GitHub code search for the number with "annihilation", `graffiti-343`, `wowii343`: no relevant hit. I did not reproduce the two statement-corpus hits the report lists; my queries returned empty, possibly rate-limited.
- arXiv API ("total domination" with "annihilation"): arXiv:2609.10795 (2026-09-09, γt ≤ a + 1 for minimum degree two) and arXiv:2111.03298. Neither concerns 343.
- Web search (extended) for 343 with Graffiti.pc / WOWII / Gebendorfer: nothing on 342–344 beyond the above.
- DeLaViña, Larson, Pepper, Waller, *Graffiti.pc on the total domination number of a tree* (2009 conference paper, `uhd.edu/documents/academics/sciences/boca2009-dlpw.pdf`, read in full): its degree-2 results are lower bounds (Theorem 9: γt ≥ c2′ + p2/2 − 1, with c2′ counting components of the non-degree-2 vertices). It contains no upper bound in terms of c(<D2>).
- Known upper bounds for trees: (n + s)/2 (Chellali–Haynes 2006) and (n + |S*|)/2 (DeLaViña et al. 2010, catalogue 332). The parameters are incomparable (K_{1,3}: |S*| = 1, c2 = 0; P4: |S*| = 0, c2 = 1), so neither bound gives Theorem B termwise and Theorem B does not give them. I did not look for a less direct derivation. Henning–Yeo (EJC 14 (2007) R65) needs minimum degree 2.

Limits: ResearchGate full texts, private repositories and the Palomar registry were not searched. Several groups are clearing this block of the catalogue this week, so an unindexed same-week proof remains possible.

## 6. Importance and novelty

- 343 is a machine-generated inequality. Its content is γt ≤ ⌊n/2⌋ + ⌈c2/2⌉; the annihilation number of the complement enters only through the trivial bound A ≥ ⌊n/2⌋.
- Theorem B is the only new mathematics. It is sharp (664 extremal trees at n = 22) and not implied by the two published (n + ·)/2 bounds, but the technique is standard.
- A fair claim: "343 proved; apparently first; elementary". Not more.

## 7. Files

- `REFEREE.md` — this report.
- `ref3.c`, `ref3_n3-16.log`, `ref3_n17-22.log` — tree sweep. Run: `gcc -O2 -o ref3 ref3.c && ./ref3 3 16 13 && ./ref3 17 22 0`.
- `annih_all_graphs.c`, `annih_all_graphs.log` — A(G) ≥ ⌊n/2⌋ on all graphs with n ≤ 7.
- `src/` — fetched catalogue JSON files, the Wayback snapshot, the 2009 paper and its text, repository listings.
