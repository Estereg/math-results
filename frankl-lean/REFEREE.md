# Referee report: `FranklK.union_closed_weighted` / `FranklK.union_closed_freq`

Date: 2026-11-26. Lean 4.35.0 (commit eb6cafb7290e), Mathlib rev `56a005855ea1` (`v4.35.0`).
Scope: `FranklG.lean`, `FranklH.lean`, `EntIneq.lean`, `FranklJ.lean`, `Sharp1.lean`, `FranklK.lean`.
No existing file was modified. Files added: `Referee1.lean`, `Referee2.lean`, `REFEREE.md`.

## Verdict: ACCEPT WITH REMARKS

The two theorems are proved as stated, from the three standard axioms only, and the statements
say what the claim says. I found no flaw that makes the claim false, vacuous, or different from
its description. The remarks (section 6) are about scope, wording and stale documentation, not
about correctness.

## What is proved, in plain language

For every finite type `α` (in universe `Type`) and every finite family `F` of finite subsets of
`α` that is closed under pairwise union:

* **Unweighted.** If `F` has a nonempty member, some `x : α` lies in at least `(3 − √5)/2 ≈ 0.38197`
  of the members of `F` (real-number inequality between the two cardinalities).
* **Weighted.** If `ω : Finset α → ℝ` is nonnegative on `F`, monotone under `⊆` between members
  of `F`, and positive on some nonempty member, some `x` carries at least `(3 − √5)/2` of the
  total weight `Σ_{A∈F} ω A`.

What is **not** proved:

* **Not Frankl's conjecture.** That needs constant `1/2`; this gives `≈ 0.382 < 1/2`
  (`Referee.const_lt_half`).
* Not a new unweighted bound: `(3 − √5)/2` is the 2022 constant of Alweiss–Huang–Sellke,
  Chase–Lovett, Pebody and Sawin (the docstring credits them). To my recollection slightly larger
  constants (≈ 0.3823) exist in the literature; they are not formalized here.
* Nothing about infinite families, or about types in universes above `Type` (see remark R1).

## 1. Build, axioms, forbidden constructs

### `lake build`

```
$ lake build
...
Build completed successfully (2317 jobs).      (0.9 s wall)
```

All jobs were **replayed from cache**, so this alone is not a fresh check. I therefore recompiled
the six sources from scratch into an empty scratch directory placed first on `LEAN_PATH`, one
process at a time, without touching `.lake/build`:

```
$ LP=$(lake env printenv LEAN_PATH)
$ for f in FranklG FranklH EntIneq FranklJ Sharp1 FranklK; do
    LEAN_PATH="$S:$LP" lean -o $S/$f.olean $f.lean; done
FranklG  exit=0   (3 warnings: 2 deprecations if_pos/if_neg, 1 unused section variable)
FranklH  exit=0
EntIneq  exit=0   'EntIneq.two_var' depends on axioms: [propext, Classical.choice, Quot.sound]
FranklJ  exit=0   (4 #print axioms lines, all [propext, Classical.choice, Quot.sound])
Sharp1   exit=0   'Sharp1.one_var_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
FranklK  exit=0
```

No errors, no `sorry` warnings. Each downstream file was compiled against the freshly produced
`.olean` of its dependencies. Source checksums were identical before and after.

### Axioms (`lake env lean Referee1.lean`, exit 0)

```
'FranklK.union_closed_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklK.union_closed_freq' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklK.oneVar_golden' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharp1.one_var_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharp1.F_nonneg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharp1.F_nonneg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharp1.k_nonneg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharp1.F_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'EntIneq.G_concave' depends on axioms: [propext, Classical.choice, Quot.sound]
'EntIneq.G_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'EntIneq.one_var' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklJ.two_var' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklJ.twoVar_of_oneVar' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklJ.W_of_oneVar' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklJ.W_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklJ.union_closed_weighted_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklJ.union_closed_freq_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklH.pair_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklH.main_ind' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklH.E_of_twoVar' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklH.weighted_of_twoVar' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklG.gibbs' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklG.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklG.W_imp_freq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Only `propext`, `Classical.choice`, `Quot.sound`. No `sorryAx`, no `Lean.ofReduceBool`
(so no `native_decide`), no `Lean.trustCompiler`.

### Keyword scan

```
$ grep -nE 'sorry|axiom|native_decide|unsafe|implemented_by|opaque|@\[extern|set_option|instance|
            notation|macro|syntax|infix|prefix|postfix|elab|attribute|csimp|ofReduceBool|
            trustCompiler|local |scoped |open .* in|\bdecide\b|bv_decide|run_cmd|#eval|initialize' \
       FranklG.lean FranklH.lean EntIneq.lean FranklJ.lean Sharp1.lean FranklK.lean
EntIneq.lean:231:#print axioms EntIneq.two_var
Sharp1.lean:498:#print axioms Sharp1.one_var_sharp
FranklJ.lean:21:open EntIneq in
FranklJ.lean:59:open EntIneq in
FranklJ.lean:129-132: #print axioms ...
FranklH.lean:12:set_option linter.deprecated false
FranklH.lean:13:set_option linter.unusedSectionVars false
```

* The only `set_option`s silence two linters; they do not affect checking.
* No local instances, no notation/macro/syntax redefinitions, no attributes.
* `lakefile.toml`: only the Mathlib requirement and thirteen `lean_lib` entries; no `leanOptions`,
  `moreLeanArgs`, `weak.*` options, plugins or precompiled modules.
* Imports are individual Mathlib modules; nothing imports `Sharp2` or FranklA–F/I.

## 2. Statement fidelity

Elaborated statements (`#check`, from `Referee1.lean`):

```
FranklK.union_closed_weighted : ∀ (α : Type) [Fintype α] [inst : DecidableEq α] (F : Finset (Finset α)),
  (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∀ (ω : Finset α → ℝ),
      (∀ A ∈ F, 0 ≤ ω A) →
        (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
          (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) → ∃ x, (3 - √5) / 2 * ∑ A ∈ F, ω A ≤ ∑ A ∈ F with x ∈ A, ω A
FranklK.union_closed_freq : ∀ (α : Type) [Fintype α] [inst : DecidableEq α] (F : Finset (Finset α)),
  (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A.Nonempty) → ∃ x, (3 - √5) / 2 * ↑F.card ≤ ↑{A ∈ F | x ∈ A}.card
```

* Stated without auxiliary definitions: confirmed. Only Mathlib notions occur (`Finset`, `∪`, `⊆`,
  `Finset.filter`, `Finset.card`, `Real.sqrt`, real arithmetic). The `pp.explicit` printout shows
  the standard `Finset` membership/union instances and `Nat.cast` into `ℝ` on both cardinalities.
* The arithmetic is in `ℝ`: no truncated subtraction, no natural-number division. `3 − √5` is a
  real subtraction; `/ 2` is real division by a nonzero literal; `√5` is of a positive number.
* Both cardinalities are cast `ℕ → ℝ` after counting, so the cast loses nothing.
* The filter predicate is `x ∈ A`, the intended one.
* `≤` is non-strict. In the unweighted case equality is impossible (irrational constant, positive
  integer count), so nothing is lost.
* Hypotheses are the minimal ones. Monotonicity and nonnegativity are only required **on `F`**,
  which makes the theorem stronger than one requiring them globally. The hypothesis "some nonempty
  member (with positive weight)" is necessary: for `α` empty, `F = {∅}` the conclusion is false
  (checked, last `example` of `Referee2.lean`).

### Non-vacuity, in Lean (`lake env lean Referee2.lean`, exit 0, axioms as above)

| theorem | content |
|---|---|
| `Referee.freq_nat` | generic cast-free corollary: `∃ x, 38 * F.card < 100 * {A ∈ F \| x ∈ A}.card` |
| `Referee.F2_raw`, `F2_conseq` | `α = Fin 2`, `F = {∅, {0}}`: theorem instantiated; consequence `∃ x, 1 ≤ #{A ∈ F \| x ∈ A}` |
| `Referee.F3_conseq` | `α = Fin 3`, `F` = power set (8 members): `∃ x, 4 ≤ #{A ∈ F \| x ∈ A}`; matches the ground truth `F3_truth` (every `x` is in exactly 4) |
| `Referee.Fc_raw`, `Fc_conseq` | weighted, `F = {∅, {0}, {0,1}}`, non-constant monotone weight `ω A = \|A\|`, total 3: `∃ x, 2 ≤ Σ_{A∈F, x∈A} \|A\|` |

Union-closedness and the other hypotheses of the explicit instances were discharged by `decide`
or one-line proofs, so the hypotheses are satisfiable and the conclusions are the expected ones.

## 3. The constant, and "not proving too much"

Proved in `Referee2.lean`:

* `const_lb : 0.38 < (3 − √5)/2`, `const_lb' : 0.3819 < (3 − √5)/2`, `const_ub : (3 − √5)/2 < 0.3820`.
* `not_W_fin2 : 1/2 < c → ¬ FranklG.W (Fin 2) c`. The weighted statement is false for every
  constant above 1/2 (witness `{∅,{0}}`, where each element is in at most 1 of 2 members).
* `not_E_fin2 : 1/2 < c → c ≤ 1 → ¬ FranklG.E (Fin 2) c`, via `FranklG.transfer`.
* `not_TwoVar : 1 < K → ¬ FranklH.TwoVar K`, via `FranklH.weighted_of_twoVar`. So the entropy
  induction cannot be fed a two-variable constant that would yield `c > 1/2`.
* `assembly_forces_le_half`: the side conditions of `FranklJ.W_of_oneVar`
  (`0 ≤ lam ≤ 2`, `1 ≤ lam (1 − c)`) force `c ≤ 1/2`. An attempt to obtain `W α c` with `c > 1/2`
  from the available lemmas therefore fails at the hypotheses, as it must.
* `not_OneVar : φ < lam → ¬ FranklJ.OneVar lam` (evaluate at `x = 1/φ`, where `x² = 1 − x`), and
  `not_OneVar_two : ¬ OneVar 2`. `OneVar 2` is exactly what `W_of_oneVar` would need to output
  `W α (1/2)`, i.e. the weighted Frankl conjecture; it is false, so this chain cannot reach 1/2.
  `φ` is the optimal one-variable constant, so `(3 − √5)/2` is the best this method gives.

The chain passes every falsification test I could build cheaply: each intermediate statement that
would imply something false is itself refutable from the same files.

## 4. Definitions and Lean conventions

| definition | meaning | verdict |
|---|---|---|
| `FranklG.eta x = −(x log x)` | entropy summand | Correct on `[0,1]`. `eta 0 = 0` through `log 0 = 0`, which coincides with the convention `0 log 0 = 0`. Outside `[0,1]` it is junk (`eta 2 < 0`, and `log x = log\|x\|` for `x < 0`); every use is guarded. |
| `ent α P = Σ_S eta (P S)` | Shannon entropy (nats) | Correct for distributions; the docstring says "meaningful for probability distributions". |
| `IsDist` | nonnegative, sums to 1 | Correct. |
| `marg α P x` | `P(x ∈ S)` | Correct. |
| `unionLaw α π T` | law of `A ∪ B` under joint law `π` | Correct (sum over the fibre `A ∪ B = T`). |
| `E c` | every distribution with positive entropy and all marginals `< c` has a self-coupling whose union has strictly larger entropy | Matches the docstring; "non-degenerate" means `0 < ent`. Couplings are nonnegative with both marginals `P`. `E` is not an assumption of the final theorems: it is proved (`E_of_twoVar`) with the independent coupling. |
| `W c` | the weighted statement with constant `c` | Literally the final statement with `c` in place of the constant. |
| `FranklH.bin`, `EntIneq.bin` | binary entropy `eta p + eta (1−p)` | Two copies of the same definition; `example : FranklH.bin = EntIneq.bin := rfl` checks. Junk outside `[0,1]`, never used there. |
| `psi r0 r1` | `η(r0)+η(r1)−η(r0+r1)` | Correct; `psi_eq` (the link to `bin`) carries the hypothesis `0 < r0 + r1`, and `pair_ineq` treats the zero-mass cases separately, so `x/0 = 0` is never relied on. |
| `TwoVar K` | `K (x h(y) + y h(x)) ≤ h(xy)` on `[0,1]²` | Correct; arguments of `bin` stay in `[0,1]`. |
| `proj a P` | law of `A \ {a}` | Correct: mass 0 on sets containing `a`, else `P A + P (A ∪ {a})`. |
| `com P x` | `P(x ∉ S)` | Correct; `com_add_marg` proves `com + marg = Σ P`. |
| `Supp s P` | `P` vanishes off subsets of `s` | Correct. |
| `tens P Q` | independent coupling | Correct. |
| `OneVar lam` | `lam · x · h(x) ≤ h(x²)` on the open interval `(0,1)` | Correct; `x² ∈ (0,1)`. Endpoints are handled separately in `FranklJ.two_var`. |
| `EntIneq.G a` | `h(e^{−a})/e^{−a}` written out | `G_eq` proves the identity for `0 < x < 1`; `G` is only used on `a > 0`, where `1 − e^{−a} ∈ (0,1)`. |
| `Sharp1.F`, `k`, `k1`, `k2`, `q` | auxiliary functions of Boppana's proof | Derivative lemmas carry `−1 < x < 1` or `0 < x < 1`; division by `x²`, `x³`, `(1±x)` only occurs where nonzero. `F 1 = 0` does use `bin 1 = 0`, which is the true boundary value. |

Convention check summary:

* `log 0 = 0`: used only to get `eta 0 = 0`, `bin 0 = bin 1 = 0`, all mathematically correct values.
* `x / 0 = 0`: no lemma depends on it. Every division in a statement or key step has a positivity
  hypothesis in scope (`hZpos`, `ht`, `hp`, `hq`, `h0`).
* `√` of negatives: only `√5` occurs.
* Truncated subtraction: none; all subtraction is in `ℝ`. The only `ℕ` objects are cardinalities.
* In `FranklG.gibbs` the hypothesis `0 < Q i → 0 < P i` (absolute continuity) is present, so
  `log (P i)` at `P i = 0` is never used with positive weight. In `transfer` this is discharged
  honestly from union-closedness and monotonicity (`hQpos`).

I read every proof in the six files for logical shape, not just the statements. The proof
structure matches the header outlines (Gibbs transfer; induction on the support with the
coordinate projection; midpoint concavity of `G`; sign analysis of Boppana's cubic). Correctness
of the individual steps rests on the kernel, not on my reading.

## 5. What I did not check

* I did not re-verify Mathlib itself or the integrity of its cached `.olean` files, and did not
  run an independent kernel replay (`lean4checker`) or an external checker. Trust base: the Lean
  4.35.0 kernel plus the Mathlib build in `.lake/packages`.
* Git was off limits, so I did not confirm that the Mathlib checkout is unmodified beyond the
  manifest pin.
* Literature statements (attribution, existence of slightly better constants) are from memory.

## 6. Remarks (weaknesses and overstatements)

* **R1. Universe.** `α : Type`, not `Type u`. Finite types in higher universes are not covered
  literally. This is harmless mathematically (transport along an equivalence with `Fin n`) but it
  is a restriction of the formal statement.
* **R2. `Fintype α` is assumed.** Not a real loss, since `F` is a finite family of finite sets and
  one can restrict to its union, but the theorem as stated does not apply to an infinite `α`.
* **R3. The word "sharp".** `one_var_sharp`, `W_sharp`, `union_closed_*_sharp` and the phrase
  "Unconditional sharp statements" in `FranklK.lean` could be read as "optimal constant for
  union-closed families". Only the one-variable inequality is sharp (I proved its optimality as
  `Referee.not_OneVar`). The union-closed constant is not claimed optimal and is believed to be
  improvable to 1/2.
* **R4. Novelty.** The unweighted theorem is a formalization of a known 2022 result. The weighted
  monotone form with this constant is the part specific to this project; I did not check the
  literature for it.
* **R5. Stale documentation.** `README.md` describes only FranklA–F (the equivalence result) and
  does not mention files G–K or this theorem. `FranklJ.lean`'s header says the sharp one-variable
  inequality "is NOT proved here"; true for that file, but it is now proved in `Sharp1.lean`.
  `EntIneq.lean`'s header describes only the older 25/34 constant.
* **R6. Duplicate definition.** `FranklH.bin` and `EntIneq.bin` are separate constants with
  identical bodies. They agree by `rfl`, so this is cosmetic, but a single definition would remove
  a place where a future edit could silently diverge.
* **R7. Cosmetic.** Deprecated `if_pos`/`if_neg` in `FranklG.lean`; an unused `[Fintype α]` in
  `FranklG.W_imp_freq`; every file triggers Lake's "consider adding `module`" warning.
* **R8. `lake build` is not a fresh check here** because the cache was warm. The from-source
  recompile in section 1 covers this.

None of R1–R8 affects the truth of the two theorems.

## Checksums of the audited sources (sha256)

```
7a7db89efea1374634006cc123582850f4606217349c50b730a080c155ba5937  FranklG.lean
6cf6a475780696f36df800e4329a5faf295eb40f68429598349793629d31d359  FranklH.lean
7c78eca6a299fe3ea2d9f5930b589d79f269015a39b9848eb3b591ab1888e819  EntIneq.lean
219b0b261b12fcdfc41c338c372269b670801299b4b1ec8deccbf53e4f2e4665  FranklJ.lean
8539d36c1203fa6457060dc72cbfeb705114ae07db7f9fd347b67c3ac48b1775  Sharp1.lean
220ecf01b7ac49475460a046c1243e57632c5c3a7532fbe4d3cc4e29052bec91  FranklK.lean
```
