# Lean 4 proofs around the union-closed sets (Frankl) conjecture

Toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0` (the pins of the repository's `lean/` package).
No `sorry`, no custom axioms; every theorem named below depends only on `propext`, `Classical.choice`, `Quot.sound`.

The package contains two independent results:

1. **FranklA–F**: Frankl's conjecture is equivalent to its monotone-weighted form and to a hereditary form.
2. **FranklG–K, EntIneq, Sharp1**: every union-closed family has an element that carries at least
   `(3 − √5)/2 ≈ 0.38197` of the total weight, for every monotone nonnegative weight; with constant
   weights, an element in at least `(3 − √5)/2` of the members.

Neither result proves Frankl's conjecture. Read [What this is not](#what-this-is-not) before you cite anything here.

## Result 1: Frankl's conjecture ⇔ its monotone-weighted form (FranklA–F)

```lean
def FranklA.Frankl : Prop :=
  ∀ (β : Type) [DecidableEq β] (F : Finset (Finset β)),
    UnionClosed F → (∃ A ∈ F, A.Nonempty) → ∃ x, F.card ≤ 2 * {A ∈ F | x ∈ A}.card

def FranklA.MWF : Prop :=
  ∀ (β : Type) [DecidableEq β] (F : Finset (Finset β)) (ω : Finset β → ℕ),
    UnionClosed F → (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
      (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) → ∃ x, ∑ A ∈ F, ω A ≤ 2 * ∑ A ∈ F with x ∈ A, ω A

theorem FranklA.frankl_iff_mwf : Frankl ↔ MWF
```

Also proved: `FranklA.mwf_iff_hw : MWF ↔ HW` and `FranklA.frankl_iff_hw : Frankl ↔ HW`
(the duality `MWF → HW` goes through a self-contained Fourier-Motzkin proof of Ville's alternative over `ℚ`).

This is an equivalence between two open statements. It does **not** prove Frankl's conjecture.

| file | content |
|---|---|
| `FranklA.lean` | `cube_extension` (Lemma 1), `symmetric_power` (Lemma 2) |
| `FranklB.lean` | the path weights `T k c`, the ratio window `Bound`, one-step spreading (`step_improve`, `improve`), coverage of residues (`exists_steps`), contraction (`contract`) and `exists_tight_bound` |
| `FranklC.lean` | `pair_bound` (marginals vs. weights in `q`-th powers), `weights_transfer`, tuple-sum identities (`sum_tuples`, `sum_tuples_filter`) |
| `FranklD.lean` | rounding exponents `aExp`, `mwf_pos`, `frankl_imp_mwf`, `frankl_iff_mwf` |
| `FranklE.lean` | the hereditary form `HW`; `layer_cake`, `hw_imp_mwf`, `hw_imp_frankl` |
| `FranklF.lean` | Fourier-Motzkin elimination over `ℚ`, Ville's theorem of the alternative (`LP.ville`), `mwf_imp_hw`, `mwf_iff_hw`, `frankl_iff_hw` |

### How the formal proof differs from the written one

The written proof of Lemma 3 (THEOREM-A.md) uses equidistribution of a walk on ℤ/q and real exponents `2^(a/q)`. The Lean proof is finitary and rational:

* `q = 2^(n+1)` and the exponent `a` is made odd at the top member, so one member generates all residues mod `q`; no primes are needed.
* Instead of a limit, the ratios `T k (c+1) / T k c` are trapped in a window `[lo, hi]` that shrinks by a fixed factor every `q` steps (a Doeblin-type contraction, `contract`).
* Weights are compared with the marginals in `q`-th powers (`pair_bound`, constant 8), and the root is taken against a rational `ρ` with `8 ≤ ρ^q` (`pair_bound_root`), so no real numbers occur.
* The final contradiction uses `ρ = 1 + 1/(2s)`, `s = ∑ ω`, and `ρ² (s − 1) < s` (`rho_sq_lt`).

### Not formalized

* Real-valued weights (they follow from the natural-number case by scaling and density).
* The kernel form K of THEOREM-A.md.

## Result 2: the constant (3 − √5)/2, weighted and unweighted (FranklG–K)

### Final statements

Both theorems are in `FranklK.lean`, in a section with `variable (α : Type) [Fintype α] [DecidableEq α]`.
They are stated with Mathlib notions only; no definition of this package occurs in them.

```lean
/-- **Weighted union-closed theorem with constant (3 - √5)/2.** -/
theorem FranklK.union_closed_weighted (F : Finset (Finset α)) (hUC : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (ω : Finset α → ℝ) (hω : ∀ A ∈ F, 0 ≤ ω A) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B)
    (hpos : ∃ A ∈ F, A.Nonempty ∧ 0 < ω A) :
    ∃ x : α, (3 - Real.sqrt 5) / 2 * ∑ A ∈ F, ω A ≤ ∑ A ∈ F.filter (fun A => x ∈ A), ω A

/-- Unweighted corollary (Gilmer; Alweiss–Huang–Sellke, Chase–Lovett, Pebody, Sawin). -/
theorem FranklK.union_closed_freq (F : Finset (Finset α)) (hUC : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (3 - Real.sqrt 5) / 2 * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ)
```

As printed by `#check` (`lake env lean AuditK.lean`):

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

In words: `α` is a finite type, `F` a finite family of subsets of `α` closed under pairwise union.

* **Weighted.** If `ω` is nonnegative on `F`, monotone under `⊆` between members of `F`, and positive on
  some nonempty member, then some `x` carries at least `(3 − √5)/2` of the total weight `Σ_{A∈F} ω A`.
* **Unweighted.** If `F` has a nonempty member, some `x` lies in at least `(3 − √5)/2` of the members.

All arithmetic is in `ℝ`; the two cardinalities are cast from `ℕ` after counting.

### The chain

```
FranklG ──► FranklH ──┐
   │                  ├──► FranklJ ──┐
   └──────► EntIneq ──┘              ├──► FranklK
               └────────► Sharp1 ────┘
```

| file | content |
|---|---|
| `FranklG.lean` | `eta x = −x log x`, the binary entropy `bin p = eta p + eta (1 − p)` (the single definition used by every later file), entropy `ent`, marginals `marg`, `unionLaw`; the hypothesis `E c` (entropy-increasing self-coupling) and the weighted statement `W c`; Gibbs' inequality, pointwise (`eta_add_mul_log_le`) and summed (`gibbs`); integration against the union law (`sum_unionLaw_mul`); `ent_unionLaw_le` (a coupling along which `P A ≤ P (A ∪ B)` cannot increase entropy); the normalised weight `weightLaw`; the transfer principle `transfer : c ≤ 1 → E α c → W α c`; `W_imp_freq` (constant weights) |
| `FranklH.lean` | entropy step of the Gilmer / Chase–Lovett argument for arbitrary distributions on `2^α`: a two-variable inequality `TwoVar K : K (x h(y) + y h(x)) ≤ h(xy)` on `[0,1]²` gives `E α c` when `1 ≤ 2K(1 − c)`, with the independent coupling and induction on the support. Contents: `psi u v = η u + η v − η (u + v)` and the log-sum inequality in variational form (`psi_eq_linear`, `psi_le_linear`); `pair_ineq`; removal of one element (`proj`, `com`, `condEnt`, chain rule `ent_eq_proj_add_condEnt`, test-function identities `sum_proj_mul`, `sum_unionLaw_split`, `proj_unionLaw`); the one-coordinate inequality `condEnt_unionLaw_ge`; `main_ind`, `E_of_twoVar`, `weighted_of_twoVar` |
| `EntIneq.lean` | basic facts on `bin`; concavity of `G a = h(e^{−a})/e^{−a}` on `(0,∞)` (`G_concave`, `G_eq`), used by the main chain; an elementary two-variable inequality with constant `25/34` (`one_var`, `two_var`), used only by `FranklI` |
| `FranklJ.lean` | parametric assembly: `OneVar lam : lam · x · h(x) ≤ h(x²)` on `(0,1)` with `0 ≤ lam ≤ 2` gives `TwoVar (lam/2)` (midpoint concavity of `G`) and then `W α c` whenever `1 ≤ lam (1 − c)`, `c ≤ 1` (`W_of_oneVar`). The golden-ratio instances `W_golden`, `union_closed_weighted_golden`, `union_closed_freq_golden` take `OneVar φ` as a hypothesis |
| `Sharp1.lean` | `one_var_sharp`: `φ · x · h(x) ≤ h(x²)` on `(0,1)`, `φ = (1 + √5)/2` (Boppana's inequality; Alweiss–Huang–Sellke Claim 3), by a sign analysis of Boppana's cubic |
| `FranklK.lean` | `oneVar_golden` (from `Sharp1`) and the two unconditional theorems above, obtained from `FranklJ.W_golden` |
| `FranklI.lean` | the earlier, weaker version with constant `8/25` (`twoVar`, `W_8_25`, `FranklI.union_closed_weighted`, `FranklI.union_closed_freq`), from the elementary `25/34` inequality; not used by `FranklK` |

`FranklG.lean`, `FranklH.lean`, `FranklI.lean` and `FranklK.lean` were rewritten on 2026-11-26. The
definitions and the statements that other files refer to are unchanged, with one exception: `FranklH.com`
is now `∑ S with x ∉ S, P S` written out, where it used the auxiliary finset `FranklH.N x` (the same
filter). The proofs and the auxiliary lemmas are new. `EntIneq.lean`, `FranklJ.lean`, `Sharp1.lean` and
the audit and referee files were not changed.

Naming: "sharp" appears only in `Sharp1.one_var_sharp`, where the one-variable inequality really is sharp
(equality at `x = 1/φ`). The `_golden` names refer to the constant, not to optimality. `(3 − √5)/2` is the
best this method gives; it is not claimed to be the optimal constant for union-closed families.

## What this is not

* **It is not a proof of Frankl's conjecture.** The conjecture asks for the constant `1/2`. Result 2 gives
  `(3 − √5)/2 ≈ 0.38197 < 1/2`. Result 1 is an equivalence between open statements.
* **The unweighted bound is not new.** The `(3 − √5)/2` bound is a known theorem from 2022, due to
  Alweiss–Huang–Sellke, Chase–Lovett, Pebody and Sawin, following Gilmer's breakthrough. `union_closed_freq`
  is a formalization of that theorem. The referee report recalls that slightly larger constants exist in the
  literature; they are not formalized here.
* **No novelty claim for the weighted form.** The monotone-weighted form with this constant was not found in
  a bounded literature search. A bounded search that finds nothing is not evidence of novelty, and no
  novelty is claimed.
* **Trust base.** Mathlib and the Lean 4.35.0 kernel are trusted. An independent replay was run
  (`leanchecker` on the six chain modules, and the external checker `nanoda` on the dependency cone of the
  two final theorems; see `REPLAY_AND_PRIOR_ART.md`), using checker binaries shipped with the toolchain,
  whose provenance was not verified. All of Mathlib was not replayed.
* **Scope of the formal statements.** `α : Type` (universe 0) with `[Fintype α]`; nothing is stated for
  infinite ground sets or infinite families.

## Credits

* J. Gilmer: the entropy method and the first constant lower bound for the union-closed conjecture.
* R. Alweiss, B. Huang, M. Sellke; Z. Chase, S. Lovett; L. Pebody; W. Sawin: the constant `(3 − √5)/2`.
  `FranklH` follows the Gilmer / Chase–Lovett entropy argument.
* R. Boppana: the one-variable inequality `φ · x · h(x) ≤ h(x²)` (`Sharp1.one_var_sharp`;
  Alweiss–Huang–Sellke Claim 3).

## Build and audit

    export PATH="$HOME/.elan/bin:$PATH"
    lake exe cache get      # once, ~6 GB
    lake build

    lake env lean Audit.lean       # FranklA–F: axioms and statements
    lake env lean AuditG.lean      # FranklG: transfer, E, W
    lake env lean AuditI.lean      # FranklI: the 8/25 version
    lake env lean AuditK.lean      # FranklK: axioms and statements of the two final theorems
    lake env lean Referee1.lean    # axioms of the final and intermediate theorems, definitions
    lake env lean Referee2.lean    # non-vacuity, concrete instances, limits of the method

Expected output of `AuditK.lean` for the axioms:

```
'FranklK.union_closed_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklK.union_closed_freq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The files import only the Mathlib modules they need; `import Mathlib` wholesale needs several GB of RAM.
Run one Lean process at a time.

`lake build` replays cached results when nothing changed, so a successful `lake build` on a warm cache is not
a fresh check. `REFEREE.md` describes how to recompile the sources from scratch.

## Referee report

`REFEREE.md` is an audit of Result 2 dated 2026-11-26. Verdict: accept with remarks. It covers the build,
the axioms, statement fidelity, non-vacuity checks (`Referee2.lean`), the definitions and Lean conventions
(`log 0 = 0`, division by zero), and what was not checked.

The report describes the sources before a cleanup that applied its remarks R3, R5, R6 and R7. After the
cleanup:

* `FranklH.bin` and `EntIneq.bin` are one definition, `FranklG.bin`.
* `FranklJ.W_sharp`, `union_closed_weighted_sharp`, `union_closed_freq_sharp` are named `W_golden`,
  `union_closed_weighted_golden`, `union_closed_freq_golden`.
* The deprecated `if_pos` / `if_neg` in `FranklG.lean` and `FranklH.lean` are replaced, and
  `FranklG.W_imp_freq` no longer takes `[Fintype α]`.
* The headers of `FranklJ.lean`, `EntIneq.lean`, `FranklK.lean` and this README describe the current state.

The statements of `FranklK.union_closed_weighted` and `FranklK.union_closed_freq` are unchanged. The
checksums and the names in `REFEREE.md` refer to the sources before the cleanup; `Referee1.lean` and
`Referee2.lean` were updated only for the renames.

`REFEREE.md` also predates the rewrite of `FranklG.lean`, `FranklH.lean`, `FranklI.lean` and
`FranklK.lean`. Its remarks on the proofs and on the auxiliary lemmas of these four files describe the
earlier versions (not included in this repository). The names that `Referee1.lean` and `Referee2.lean` use still exist
with the same statements, and both files compile unchanged.
