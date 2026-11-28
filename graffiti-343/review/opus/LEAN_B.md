# Graffiti 343: Lean formalization of Theorem B and Corollary C, and audit of Appendix A

Reviewer: Claude Opus 5.5 (implementation sub-agent), 2026-11-27.
Scope: `lean/Graffiti343/TheoremB.lean`, `lean/Graffiti343/CorollaryC.lean`,
`lean/Graffiti343/AuditB.lean` (new files), and a hostile reading of Appendix A of
`graffiti-343/paper/graffiti343.tex`. Line numbers refer to that file as it stood at the time of
writing (518 lines; Appendix A is lines 412–479).

## 1. Summary

* **Theorem B, Corollary C and Conjecture 343 without `D₂ ≠ ∅` are proved in Lean.** No
  `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `@[extern]` or `opaque`
  appears in the three files (checked with `grep`). Every main theorem depends only on
  `[propext, Classical.choice, Quot.sound]`.
* The Lean proof does **not** follow the longest-path induction of Appendix A. It formalizes the
  short route that the current paper calls the "First proof" (line 271): the sharp support bound
  (Theorem `thm:support`), Lemma `lem:s2`, and the upper bounds of Lemma `lem:path`.
* **Appendix A is correct.** I found no mathematical error. I found six presentation gaps, all
  small and all easy to fix (Section 5).
* No existing file was edited. Nothing was committed.

## 2. What is proved in Lean

All names are in namespace `Graffiti343`. `n = Fintype.card V`, `γt = totalDominationNumber`,
`c₂ = numCompDegTwo`, `s₂ = (supports T ∩ degTwo T).card`. Definitions come from `Defs.lean`.

### New definition

```lean
def epsilon (T : SimpleGraph V) [DecidableRel T.Adj] : ℕ :=
  if Fintype.card V % 4 = 2 ∧ ∀ v, T.degree v ≤ 2 then 1 else 0
```

**Encoding of "T is a path".** For a tree, "T is a path" is encoded as "every vertex has degree
≤ 2". The file proves that this encoding is faithful:

```lean
theorem forall_degree_le_two_iff_iso_pathGraph (hT : T.IsTree) (hn : 1 < Fintype.card V) :
    (∀ v, T.degree v ≤ 2) ↔ Nonempty (T ≃g pathGraph (Fintype.card V))
```

With `n ≥ 3`, the condition `n % 4 = 2` means `n = 4k + 2` with `k ≥ 1`. So `epsilon T = 1` holds
exactly for the paper's exceptional trees `P_{4k+2}`, `k ≥ 1`. `epsilon` is computable:
`#eval` gives `ε(P₆) = ε(P₁₀) = 1` and `ε(P₈) = ε(K_{1,5}) = 0`.

### Main theorems (statements as printed by `#check`)

```lean
theorem theorem_B (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    2 * totalDominationNumber T ≤ Fintype.card V + numCompDegTwo T + epsilon T

theorem theorem_B_of_not_exceptional (hT : T.IsTree) (hn : 2 < Fintype.card V)
    (hne : ¬ (Fintype.card V % 4 = 2 ∧ ∀ v, T.degree v ≤ 2)) :
    2 * totalDominationNumber T ≤ Fintype.card V + numCompDegTwo T

theorem corollary_C (T) [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    totalDominationNumber T ≤ Fintype.card V / 2 + (numCompDegTwo T + 1) / 2
theorem corollary_C_ceil   (T) ... : γt T ≤ n / 2 + ⌈((numCompDegTwo T : ℕ) : ℚ) / 2⌉₊
theorem corollary_C_compl_nat (T) ... : γt T ≤ annihilationNumber Tᶜ + (numCompDegTwo T + 1) / 2
theorem corollary_C_self_nat  (T) ... : γt T ≤ annihilationNumber T  + (numCompDegTwo T + 1) / 2

theorem graffiti_343_general (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    totalDominationNumber T ≤ annihilationNumber Tᶜ + ⌈((numCompDegTwo T : ℕ) : ℚ) / 2⌉₊
theorem graffiti_343_general_self (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    totalDominationNumber T ≤ annihilationNumber T + ⌈((numCompDegTwo T : ℕ) : ℚ) / 2⌉₊
```

`graffiti_343_general` has exactly the form of `graffiti_343` (`Main.lean`), without `hD2`.
`AuditB.lean` derives `graffiti_343`'s statement from it in one line. It also applies the theorem
to the star `K_{1,3}`, which has `D₂ = ∅` and is therefore outside `graffiti_343`.

### Supporting lemmas (`TheoremB.lean`)

| Lean name | Statement | Paper |
|---|---|---|
| `two_mul_add_card_le_of_adj` | colouring bound for any root `r` adjacent to a support vertex | proof of `thm:support` |
| `support_bound_sharp` | `2γt ≤ n + s₂` for every tree with `n ≥ 3` (no `s₂ = 0` exception) | `thm:support` |
| `forall_degree_le_two_of_reachable` | two distinct `S ∩ D₂` vertices in one component of `<D₂>` ⇒ all degrees ≤ 2 | proof of `lem:s2` |
| `card_supports_degTwo_le_or_path` | `s₂ ≤ c₂ ∨ (s₂ ≤ 2 ∧ ∀ w, deg w ≤ 2)` | `lem:s2` |
| `depth_injective`, `exists_depth_eq`, `exists_child` | max degree 2, leaf root: depth is a bijection onto `{0,…,n−1}` | — |
| `card_supports_le_two_of_path` | a path has at most 2 support vertices | `lem:path` (implicit) |
| `two_mul_totalDominationNumber_le_of_path` | path, `n ≡ 0 (mod 4)` ⇒ `2γt ≤ n` | `lem:path`, `r = 0` |
| `two_mul_totalDominationNumber_le_path` | path ⇒ `2γt ≤ n + 2`, and `2γt ≤ n + 1` if `n ≢ 2 (mod 4)` | `lem:path` (upper bounds) |
| `degTwo_nonempty_of_path` | path with `n ≥ 3` ⇒ `D₂ ≠ ∅` | `lem:basic`(c), weak form |
| `pathGraph_degree_le_two` | every vertex of `pathGraph n` has degree ≤ 2 | — |

`forall_degree_le_two_of_reachable` and `card_supports_degTwo_le_or_path` repeat the closure
argument of `Components.lean` with a stronger conclusion ("T is a path" instead of "`s₂ ≤ 2`").
I was not allowed to edit `Components.lean`. If the coordinator prefers, the existing
`eq_or_eq_of_reachable` could be stated with this conclusion and the copy removed.
`two_mul_add_card_le_of_adj` is likewise a near-copy of `two_mul_add_card_le` (`Domination.lean`)
with a weaker hypothesis on the root.

## 3. The route used (paper-ready sketch)

This route is the paper's "First proof" (lines 271–273), with the following refinements.

**Step 1: sharp support bound, `2γt(T) ≤ n + s₂(T)` for every tree with `n ≥ 3`.** Use the
colouring proof of `thm:support` with `R = f(H)`. The only change is the root. Fix a support
vertex `s₀`. Since `deg s₀ ≥ 2`, it has a neighbour `r ≠ f(s₀)`. Then `r ∉ R`: if `r = f(h)`, then
`r` is a leaf adjacent to both `h` and `s₀`, so `h = s₀` and `r = f(s₀)`. Root `T` (not `T − R`)
at `r`. The colouring claim used the root in only two places:

* `x ≠ r` for a vertex `x` with no neighbour in `S`. This holds because `r` is adjacent to `s₀ ∈ S`.
* The parent `a` of `x` is not in `R`. If it were, `a` would be a leaf with a child, so `a = r`,
  but `r ∉ R`.

So `2γt ≤ 2|S| + |U| = n + |S| − |H| = n + s₂`. Rooting `T` at `r` is equivalent to the paper's
rooting of `T⁻ = T − R` at `r` (line 222). Vertices of `R` are leaves different from `r`, so they
lie on no `r`–`y` path with `y ∈ T⁻`, and depths in `T` and `T⁻` agree on `T⁻`.

**Step 2 (Lemma `lem:s2`).** If two distinct vertices of `S ∩ D₂` lie in one component of
`<D₂>`, then `T` is a path. Otherwise `s₂ ≤ c₂` by injectivity.

**Step 3 (paths, upper bounds of `lem:path`).** Root the path at a leaf `r`. With maximum degree 2,
two children of one vertex coincide. So by induction on depth, depth is injective, hence a
bijection onto `{0,…,n−1}`. A leaf other than `r` has depth `n − 1`, so `|S| ≤ 2` and Step 1 gives
`2γt ≤ n + 2`. For odd `n`, parity gives `2γt ≤ n + 1`. For `n ≡ 0 (mod 4)`, the vertices of depth
`≡ 1, 2 (mod 4)` (the paper's `x_{4i+2}, x_{4i+3}`) form a TDS of size `n/2`.

**Theorem B.** If `s₂ ≤ c₂`, Step 1 gives `2γt ≤ n + c₂`. Otherwise `T` is a path, so
`D₂ ≠ ∅` and `c₂ ≥ 1`. Step 3 then gives `2γt ≤ n + 1 ≤ n + c₂` for `n ≢ 2`, and
`2γt ≤ n + 2 ≤ n + c₂ + ε` for `n ≡ 2 (mod 4)`. Only `c₂ ≥ 1` is used, not `c₂ = 1`.

**Corollary C.** If `ε = 0`: `γt ≤ ⌊(n + c₂)/2⌋ ≤ ⌊n/2⌋ + ⌈c₂/2⌉`. If `ε = 1`, then `n` is even
and `γt ≤ ⌊(n + c₂ + 1)/2⌋ = n/2 + ⌈c₂/2⌉`. Then Fact 1 for `T̄` and for `T`.

**Hand and numerical check before formalizing.** The script
`/tmp/claude-1000/-home-estereg-Descargas/047e0455-1656-48b7-856a-f65f04e81a9a/scratchpad/g343b/chk.py`
is in a scratchpad and is not part of the repo. It ran on all labelled trees with `3 ≤ n ≤ 8`
(Prüfer sequences) and on 3000 random trees for each `n = 9,…,12` and 800 for each `n = 13, 14`,
293,991 trees in all. It checked:

* the Step 1 construction for every support vertex `s₀` and every admissible root `r`: both
  `D_A` and `D_B` are TDS, and `|D_A| + |D_B| ≤ n + s₂`;
* `2γt ≤ n + s₂`, Theorem B, Corollary C, and `2γt ≤ n` for paths with `n ≡ 0 (mod 4)`.

`γt` was computed by brute force. There were no failures.

## 4. Build outputs

Command (serialized, memory-capped, from `lean/`):

```
flock /tmp/mr-lake.lock systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0 \
  lake build Graffiti343.TheoremB Graffiti343.CorollaryC
```

```
⚠ [1231/1329] Replayed Graffiti343.Defs
warning: Graffiti343/Defs.lean: imports `Mathlib.Combinatorics.SimpleGraph.Acyclic` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
warning: Graffiti343/Defs.lean: imports `Mathlib.Combinatorics.SimpleGraph.DegreeSum` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
warning: Graffiti343/Defs.lean: imports `Mathlib.Data.Multiset.Sort` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
⚠ [1327/1329] Replayed Graffiti343.Main
warning: Graffiti343/Main.lean: imports `Mathlib.Data.Rat.Floor` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
✔ [1328/1329] Built Graffiti343.TheoremB (1.9s)
✔ [1329/1329] Built Graffiti343.CorollaryC (1.1s)
Build completed successfully (1329 jobs).
```

The only warnings come from pre-existing files (`Defs.lean`, `Main.lean`). The new files compile
with no warnings.

```
flock /tmp/mr-lake.lock systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0 \
  lake env lean Graffiti343/AuditB.lean
```

The `#check` output (50 lines, printed before the axiom lines) is omitted here; it matches the
statements in Section 2. The axiom lines and the `#eval` lines follow.

```
'Graffiti343.theorem_B' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.theorem_B_of_not_exceptional' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.support_bound_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.card_supports_degTwo_le_or_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.forall_degree_le_two_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.two_mul_totalDominationNumber_le_of_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.two_mul_totalDominationNumber_le_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.card_supports_le_two_of_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.depth_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.exists_depth_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.forall_degree_le_two_iff_iso_pathGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.pathGraph_degree_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.corollary_C' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.corollary_C_ceil' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.corollary_C_compl_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.corollary_C_self_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.graffiti_343_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.graffiti_343_general_self' depends on axioms: [propext, Classical.choice, Quot.sound]
1
1
0
0
0
```

The `#eval` lines are, in order: `ε(P₆) = 1`, `ε(P₁₀) = 1`, `ε(P₈) = 0`, `ε(K_{1,5}) = 0`, and
`|D₂(K_{1,3})| = 0`.

The sanity `example`s in `AuditB.lean` all compile. They show that:

* the hypotheses of `graffiti_343_general` hold for `K_{1,3}`, which has `D₂ = ∅`;
* `P₆` is a tree with `n ≥ 3` and `ε = 1`;
* `P₈` and `P₄` satisfy the hypotheses of `two_mul_totalDominationNumber_le_of_path`;
* `P₇` and `K_{1,5}` satisfy `¬exceptional`.

## 5. Hostile audit of Appendix A (lines 412–479)

**Verdict: the induction proof is correct.** I checked each case against these points:

* `T′` is a tree with `n′ ≥ 3`;
* `γt(T) ≤ γt(T′) + k`, including the TDS swaps in Case 2 and in 3A-ii(α);
* the change in `D₂` and in `c₂`;
* the inequality `gain ≥ 2k`;
* every "`T′` exceptional" subcase, including the labels, the components of `<D₂(T)>`, `j ≥ 1`
  and the final arithmetic;
* exhaustiveness.

No step is false. The following gaps are presentational.

1. **Line 416 (base cases).** The cases `d ≤ 1` are not mentioned. They are impossible for
   `n ≥ 3`, but one clause would close the case analysis. (In the `d = 3` case the inequality is
   `4 ≤ n ≤ n + c₂`, which is fine.)
2. **Line 456 (3A-i, `n′ = 2`).** "If `n′ = 2`, then `T = P₆`" needs one sentence. The second
   vertex `y` of `T′` must be adjacent to `v₄`, because `v₁, v₂, v₃` have degree 2 and `v₀` is a
   leaf. Then `v₀ ⋯ v₄ y` is a path of length 5, so `d = 5` and `T = v₀ ⋯ v₅`.
3. **Lines 458–462 (3A-i, cases on `deg v₄`).** The bullets cover `deg_T v₄ = 2, 3, ≥ 4`. The
   case `deg_T v₄ = 1` is omitted. It forces `T′ = {v₄}`, that is `n′ = 1`, which line 455
   already handles. This should be said, because the bullets are presented as exhaustive.
4. **Line 469 (3A-ii(α), "`n′ ≥ 5`").** The bound `n′ ≥ 5` is stated without a reason. It is
   true, but only because Case 1 is excluded. If `d = 4`, then `v₄ = v_d` is a leaf adjacent to
   `v₃`, so `v₃` would have the two leaf neighbours `w` and `v₄`. Without that remark the reader
   only sees `n′ ≥ 4` (`T′ ⊇ {v₁, …, v₄}`). Only `n′ ≥ 3` is needed. Suggested fix: write
   "`n′ ≥ 4`".
5. **Lines 437–438 (Case 2 wording).** "`v₂` has two children that are tops of pendant `P₂`'s.
   Call them `v₁` … and `u₁`." This silently uses the fact that `v₁` is always such a child
   (line 435). The condition is equivalent to "`v₂` has a child `u₁ ≠ v₁` that is the top of a
   pendant `P₂`". Stating it that way avoids the apparent loss of generality.
6. **Lines 435 and 450 (rooting).** "Child", "top of a pendant `P₂`/`P₃`" and "subtree below"
   depend on the root `v_d` of the chosen longest path. In Case 3A the hypothesis is applied to
   another longest path, `c₀c₁c v₃ ⋯ v_d` (line 450). That is valid because the new path has the
   same end `v_d`, so the rooting is unchanged. One clause should say so.

Checks that passed and are worth recording:

* **Line 428, "two facts".** In every use where a whole component is deleted and a vertex is
  added at the same time, the added vertex (`v₂` in Case 2, `v₃` in 3A-ii(α, β, γ)) is adjacent
  to a vertex that stays in `D₂(T′)`: `v₁`, `v₂`, `v₂` and `u₁` respectively. In Case 3B and in
  3A-i with `deg v₄ = 3`, the added vertex is counted as a possible new component (`+1`).
* **Exceptional `T′`, `j ≥ 1`.** In every case `T′` has at least 4 vertices, and `n′ ≡ 2 (mod 4)`
  then gives `n′ ≥ 6`. The listed `D₂(T)` and its components are correct in all six subcases.
  The last path segment, for example `{x₄, …, x_{4j+1}}` or `{x₅, …, x_{4j+1}}`, is non-empty
  exactly because `j ≥ 1`.
* **Exceptional trees.** An exceptional `T` is a path with `d ≥ 4`, so it falls into 3A-i. There
  `T′ = P_{4k−2}` is exceptional (`k ≥ 2`), or `n′ = 2` (`k = 1`). So the proof never claims the
  false bound `2γt ≤ n + c₂` for an exceptional `T`.

## 6. Notes on the current main text (outside Appendix A)

* **Lines 217–235 (`thm:support`).** Correct. This is the argument formalized as
  `support_bound_sharp`. The equality `|D_A| + |D_B| = 2|S| + |U|` (line 233) is correct because
  `S ∩ U = ∅`.
* **Line 251.** This line names only `card_supports_degTwo_le` ("`s₂ ≤ c₂` or `s₂ ≤ 2`"). The new
  Lean lemma `card_supports_degTwo_le_or_path` concludes "`s₂ ≤ c₂`, or (`s₂ ≤ 2` and `T` is a
  path)", which is what the "First proof" uses. The paper could cite it.
* **Lemma `lem:path` (lines 253–259).** Correct. I checked all four residues by hand, including
  `n = 3` (`D = {x₂, x₃}`) and `q ≥ 1` for `r = 1, 2`. Lean proves the upper bounds, but by a
  different argument for odd `n` and for `n ≡ 2`: the support bound, `|S| ≤ 2` and parity. For
  `n ≡ 0` it uses the same set as the paper. The exact value of `γt(P_n)` needs the lower bounds of
  `lem:basic`(d), which are **not** formalized.
* **Line 272 ("First proof").** Uses `c₂ = 1` for paths (`lem:basic`(c)). The Lean proof needs
  only `c₂ ≥ 1`. Both are fine.
* **Lines 393–398 ("Not formalized") are now out of date.** Theorem B, Corollary C, and
  Conjecture 343 without `D₂ ≠ ∅` (`graffiti_343_general`) are formalized, together with the
  variant using `A(T)` (`graffiti_343_general_self`). The section should be updated by the
  coordinator.
* **The existing module docstring of `Domination.lean`** still describes the
  leaf-root proof that "loses 1" when `s₂ = 0`. It remains true for that lemma; the sharp version
  is in `TheoremB.lean`. Not edited, per instructions.

## 7. What is not formalized

* **The longest-path induction of Appendix A.** Lean proves Theorem B by the short route. The
  appendix is checked by hand above and by `check_proofB.py` (n ≤ 17), not by Lean.
* **Lower bounds.** These are not formalized:
  * `γt(P_n) ≥ n/2` and `γt(P_{4k+2}) ≥ 2k+2` (`lem:basic`(d));
  * hence the exact value of `γt(P_n)`;
  * the necessity of the exception in Theorem B.
* **`c₂(P_n) = 1`** (`lem:basic`(c)). It is not needed: only `c₂ ≥ 1` is used and proved.
* **Other results.** Proposition `prop:Atbar`, Corollary `cor:AtbAT` (the inequality
  `A(T̄) ≤ A(T)`) and Proposition `prop:sharp` are not formalized. Corollary C's `min{A(T̄), A(T)}`
  form is covered by proving both inequalities separately from Fact 1; it does not need
  `cor:AtbAT`.
