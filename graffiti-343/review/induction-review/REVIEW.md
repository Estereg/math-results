# Referee report: Lean formalization of the second proof of Theorem B (Appendix A)

Reviewer: Claude Opus 5.5 (`claude-opus-5-5`), acting as an independent hostile referee, 28 November 2026.
Scope: `lean/Graffiti343/InductionTools.lean`, `lean/Graffiti343/TheoremBInduction.lean` and
`lean/Graffiti343/AuditInduction.lean` (all uncommitted in the working tree), and the changes to
`graffiti-343/paper/graffiti343.tex` that describe them. I did not write or edit any of these files.

## Verdict

| Check | Result |
|---|---|
| `lake build Graffiti343` | **pass**: 1336 jobs, no errors; the only warnings are the usual Mathlib "module system" notes (`build.log`) |
| `lake env lean Graffiti343/AuditInduction.lean` | **pass**: every `#print axioms` reports `[propext, Classical.choice, Quot.sound]`; the formalizer's walker reports 10067 constants and none excluded (`audit.log`) |
| `leanchecker Graffiti343.TheoremBInduction` | **pass**, exit 0 (`checker1.log`) |
| `leanchecker Graffiti343.InductionTools` | **pass**, exit 0 (`checker2.log`) |
| `python3 -I scripts/lean_forbidden.py lean` | **pass**, exit 0, nothing reported (`forbidden.log`) |
| Other tricks in the new files (`set_option` other than a linter, macros, `elab`, instances, `@[...]`, `decide`) | none |
| Statement equals `theorem_B` | **yes**: after renaming the universe parameter `u` to `u_1`, the two types are structurally equal (`==`), which is stronger than `rfl`. Both are theorems. (`RefereeType.lean`, `referee-type.log`) |
| Independence from the first proof | **yes**: my own walker over types, values and constructors (`RefereeDeps.lean`, `referee-deps.log`) |
| Faithful to Appendix A | **yes**, with the differences listed below; none of them is a gap |
| The "longest paths ending at r" encoding | **sound**, and the case split is exhaustive |
| The insertion rule `kappa_insert` | **correct**; it replaces Lemma 2.1(b) |
| Paper §7, abstract, §4 and §8 | **accurate**, apart from two small wording points (F1, F2) |
| `mem_of_tds_of_leaf` formalizes the second sentence of Lemma 2.1(a) | **yes** |

**Faithfulness: yes. Independence: yes.**

## 1. Statement

`theorem_B_induction : T.IsTree → 2 < Fintype.card V → 2 * totalDominationNumber T ≤ Fintype.card V + numCompDegTwo T + epsilon T`,
with the same implicit and instance binders as `theorem_B`. The formalizer's `rfl` test in
`AuditInduction.lean` instantiates both theorems at universe `0`. The test at the end of
`TheoremBInduction.lean` is universe-polymorphic (`.{u}`). Both tests pass. My structural
check covers every universe. `BoundBelow.{u}` quantifies over trees in the same universe as `V`,
and the induction applies it only to subtypes `↥S` of `V`, so that is correct.

## 2. Independence (own check)

`RefereeDeps.lean` collects the closure of `theorem_B_induction` with a separate worklist
algorithm, following the constants in each type and value and the constructors of each inductive.
It reports every `Graffiti343.*` constant together with the module that defines it. The closure
has 10067 constants, the same count as the formalizer's walker. The `Graffiti343` constants in
it that are defined outside `InductionTools` and `TheoremBInduction` are:

- `Defs`: `IsTotalDominating`, `totalDominationNumber`, `degTwo`, `numCompDegTwo`
- `Tree`: `depth`, `rootPath`, `rootPath_isPath`, `exists_parent`, `degree_pos`, `eq_of_adj_of_degree_one`, `eq_or_eq_of_degree_two`, `forall_mem_of_closed`, `mem_of_closed_of_walk`
- `Components`: `mem_degTwo`, `numCompDegTwo_pos`
- `Domination`: `totalDominationNumber_le` (a TDS bounds `γt`; this is not the colouring)
- `TheoremB`: `epsilon` and the depth utilities `depth_self`, `depth_lt_card`, `depth_injective`, `eq_of_depth_eq_zero`, `eq_of_depth_succ`, `exists_child`, `exists_depth_eq`
- `Sharp`: `numCompDegTwo_eq_one_of_path`, `numCompDegTwo_eq_one_of_leafRoot`, `degree_eq_two_of_interior` (Lemma 2.1(c): `c₂(Pₙ) = 1`)

The following constants are in the closure of `theorem_B` but not in the closure of
`theorem_B_induction`:

- `support_bound_sharp`
- `two_mul_add_card_le_of_adj`, the colouring
- `two_mul_totalDominationNumber_le_of_path`, `two_mul_card_filter_range_le` and `two_mul_totalDominationNumber_le_path`, the path upper bounds
- `card_supports_degTwo_le_or_path`, `card_supports_le_two_of_path` and `forall_degree_le_two_of_reachable`, the bound `s₂ ≤ c₂`
- `Components.eq_or_eq_of_reachable`
- `supports`, `leafOf`, `mem_supports`, `degree_ne_one_of_adj_leaf` and `parent_leaf_eq_root`
- `theorem_B`

`support_bound`, `two_mul_add_card_le` and `two_mul_totalDominationNumber_of_path` are absent
from both closures. Nothing involving support vertices is used at all. The induction therefore
does not depend on the first proof.

## 3. Faithfulness to Appendix A

**Case selection (`theorem_B_step`).** The formal proof chooses `(r, v₀)` to maximise
`depth r v₀` over all pairs. Then `depth r v₀ = d`, and for every `y` with `depth r y = d` the
path from `y` to `r` is a longest path ending at `r`. The appendix roots `T` at `v_d`, so this
is the same setting with `v_d = r`. The formal proof checks the cases in the order of the
appendix:

1. `base_case`: `d ≤ 3`, which covers the appendix's cases `d = 2` and `d = 3`.
2. `case1`: some vertex has two leaf neighbours.
3. `case2`: there is a `y` of maximum depth and a child `u ≠ v₁(y)` of `v₂(y)` that is not a leaf.
   Once Case 1 has failed, `pendant_P2` makes `u` the top of a pendant `P₂`, which is exactly the
   condition of the appendix.
4. `case3B`: there is a `y` with a leaf child `w` of `v₂(y)`. Case 2 is assumed to fail for this
   `y` only; the appendix assumes it fails for every longest path, which is a stronger
   hypothesis than needed.
5. Case 3A: the proof first derives `deg v₁ = deg v₂ = 2` for **every** `y` of maximum depth.
   It then splits on `deg v₃ = 2` (`case3A_i`) and on the type of a child `c ≠ v₂` of `v₃`:
   - (α) `c` is a leaf;
   - (β) `c` has a grandchild `c₀`;
   - (γ) otherwise.

Each split is a `by_cases`, so in Lean the split is exhaustive by construction. In (β),
`depth c₀ = depth v₀`, so `c₀` is a maximum-depth vertex below the same root, and the "every `y`"
fact gives `deg c₁ = deg c = 2`. The appendix makes this step explicitly: "It ends at the same
vertex `v_d`, so the rooting is unchanged". In (γ), `OneLeaf` forces `deg c = 2`.

**Is the restriction to longest paths ending at `r` sound?** Yes. The formal Case 3A covers more
trees than the paper's Case 3A, because it excludes Cases 2 and 3B only for longest paths that
end at `r`. Its argument needs nothing more, because every path the appendix's Case 3A argument
uses ends at `v_d`. I reread Case 3A of the appendix and confirmed this. Cases 2 and 3B only
ever use the one path they are given.

**Reductions.** The table compares the deleted set `X` (so `T' = T[Xᶜ]`), the lifting set `E`
and the swap with the appendix. All of them match the appendix.

| Case | `X` | `k` | Lift |
|---|---|---|---|
| 1 | `{x}` | 0 | `s ∈ D'` by `mem_tds_sub` |
| 2 | `{u₀,u₁}` | 1 | swap `v₀→v₂` (`exists_tds_swap_sub`), add `u₁` |
| 3B | `{v₀,v₁}` | 1 | `v₂ ∈ D'` (support of `w`), add `v₁` |
| 3A-i | `{v₀,v₁,v₂,v₃}` | 2 | add `{v₁,v₂}`; `P₅` and `P₆` handled directly when `|S| ≤ 2` |
| α | `{v₀,w}` | 1 | swap `v₁→v₃`, add `v₁` |
| β | `{u₀,u₁,u₂}` | 2 | add `{u₁,u₂}` |
| γ | `{v₀,v₁,v₂}` | 2 | add `{v₁,v₂}` |

`reduce` applies the induction hypothesis to `T[S]`. Before doing so it transfers `|S|`, `c₂`
(`numCompDegTwo_sub`, proved by a graph isomorphism) and `ε` (`epsilon_sub`) to data on `V`.
Connectivity comes from `conn_rooted` (the deleted set is closed under taking children) or, in
Case 1, from Mathlib's `induce_compl_singleton_of_degree_eq_one`.

**Differences from the text.** None of these is a gap.
- (a) Case 1 gets `deg s ≥ 3` from "otherwise `T = P₃`" instead of from `d ≥ 4`.
- (b) In the exceptional subcases (Cases 1, 3B, 3A-i, α, β and γ), the formal proof does not
  relabel `T'` as `x₁⋯x_{4j+2}`. It proves the needed lower bound on `c₂(T)` (≥ 1, ≥ 2, ≥ 2,
  ≥ 2, ≥ 3 and ≥ 3 respectively) by insertion counts from `κ(D₂(T')) = 1`. The inequalities
  are the same as the paper's.
- (c) Case 2 has no exceptional branch in either text. The formal proof uses `epsIn ≤ 1` and
  gain ≥ 3, as the paper does.

**Insertion rule.** `kappa_insert (h : T.IsAcyclic) (hv : v ∉ A) : kappa T (insert v A) + nbrIn T A v = kappa T A + 1`.
Here `kappa T A` is the number of components of `T[A]`, and `nbrIn T A v = #(A.filter (T.Adj v)) = |N(v) ∩ A|`.
This is the correct statement: in a forest the neighbours of `v` in `A` lie in distinct
components. The proof subtracts two instances of the forest formula
`2·#cc + Σ deg = 2|V|` (`two_mul_card_cc_add_sum_degree`). The forest formula is proved
component by component from Mathlib's `IsTree.card_edgeFinset` and the handshake lemma. Both
facts the appendix "repeatedly uses" follow from it: `kappa_insert_of_isolated` and
`kappa_insert_le_of_adj`. No statement that the components of `⟨D₂⟩` are paths appears anywhere
in the closure, so the claim that Lemma 2.1(b) is not needed is correct.

While checking the formal cases, I also checked by hand every count in Appendix A, including
`n'`, gain, `c₂(T)` in the exceptional subcases and `γt(T) ≤ 2j+…`. I found no error.

## 4. Build and audit

See the table and the `*.log` files in this directory. The build replayed cached `.olean`s.
Lake replays a file only when its source hash matches, and both `leanchecker` runs re-checked the
two new modules in the kernel independently of the elaborator.

## 5. Paper

- **Abstract.** It now says "Theorem B through each of its two proofs" and "The second, an
  induction along longest paths, is separate." Both are accurate.
- **§4 (`sec:route2`).** "formalized separately (Section 7)" is accurate.
- **§7.**
  - "Theorem B is formalized twice … without using the support bound" is accurate.
  - "imports every file except the five audit files" is accurate: there are 13 imported
    modules and 5 audit files.
  - The table row and the Axioms paragraph are accurate.
  - The case list and the two encodings are described correctly. See F1 and F2 for two small
    wording points.
- **"Not formalized".** The second sentence of Lemma 2.1(a) is "every support vertex lies in
  every TDS". `mem_of_tds_of_leaf (hD : IsTotalDominating G D) (hl : G.degree l = 1) (hls : G.Adj l s) : s ∈ D`
  states exactly this, for any graph. It lies in the closure of `theorem_B_induction` through
  `mem_tds_sub`, so the audit covers its axioms. The claim is correct.
- **§8 limitations.** "Both proofs of Theorem B are formalized" is accurate.
- **PDF.** The PDF is rebuilt: it is two seconds newer than the `.tex` file, and `pdftotext`
  shows the new text.

## Findings

| # | Severity | Finding |
|---|---|---|
| F1 | low (wording) | §7 lists `base_case, case1, case2, …, case3A_gamma` "each with its exceptional subcase". `base_case` and `case2` have no exceptional subcase, in Lean or in the appendix. Suggested fix: "…, the last six each with its exceptional subcase", or "with the exceptional subcases of Cases 1, 3B and 3A". |
| F2 | low (audit narrower than described) | §7 says the walk fails if the graph contains "the colouring lemmas behind them, the path upper bounds derived from them". The excluded list in `AuditInduction.lean` does not contain `two_mul_totalDominationNumber_le_of_path` (the colouring of paths with `n ≡ 0 mod 4`), `two_mul_card_filter_range_le`, `card_supports_le_two_of_path`, `card_supports_degTwo_le_or_path` or `card_supports_degTwo_le`. None of them is in the closure (§2 above), so the independence holds; only the guard is narrower than the text says. Suggested fix: add these names to `excluded`, or replace the list with a module check: fail on any constant from `Domination`, `TheoremB` or `Components` outside an explicit allowlist (the depth utilities, `epsilon`, `totalDominationNumber_le`, `mem_degTwo`, `numCompDegTwo_pos`). |
| F3 | info | The `rfl` test in `AuditInduction.lean` is at universe `0`; the one in `TheoremBInduction.lean` is polymorphic. Both pass. If the paper means the audit file, it could say "at universe 0", or the audit could use `.{u}`. |
| F4 | info | Independence holds per constant, not per import. `InductionTools` imports `Sharp`, which imports `TheoremB`, so the first proof is in the environment. It is just not used. The paper's wording, "without using the support bound", is correct. |
| F5 | info | §8 "Review status" does not yet list a review of the induction files. Add this report if it is to be cited. |

No finding affects correctness.

## Files in this directory

- `REVIEW.md`: this report.
- `build.log`, `audit.log`, `checker1.log`, `checker2.log`, `forbidden.log`: outputs of the
  commands of item 4.
- `RefereeDeps.lean`, `referee-deps.log`: my own dependency walk.
- `RefereeType.lean`, `referee-type.log`: my own structural type comparison.

Run the Lean scratch files from `lean/`, for example
`lake env lean ../graffiti-343/review/induction-review/RefereeDeps.lean`.
