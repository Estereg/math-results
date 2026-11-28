# Lean 4 proofs around the union-closed sets (Frankl) conjecture

Toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0` (the pins of the repository's `lean/` package).
No `sorry`, no custom axioms; every theorem named below depends only on `propext`, `Classical.choice`, `Quot.sound`.

**Frankl's conjecture is not proved here.** It remains open. The results below are equivalences between
open statements, conditional statements, and a weighted bound with constant (3 − √5)/2 < 1/2.

> **Use of AI and review status (note added 2026-11-28).**
> - **Who produced the work.** The mathematics, the Lean code and the text were produced by AI systems
>   (Claude models, Anthropic), directed by the repository owner.
> - **Review.** Every result was refereed by at least one AI agent that did not produce it (the list
>   below). No human mathematician has checked any of it, and nothing here has been peer reviewed.
> - **What Lean does and does not guarantee.** Lean's kernel has checked the proofs. Whether the Lean
>   statements say what the paper says was checked by AI referees only.

Paper: [`paper/weighted-union-closed.pdf`](paper/weighted-union-closed.pdf) (LaTeX source alongside).
Independent AI reviews:
- [`REFEREE.md`](REFEREE.md) (2026-11-26): Result 2, the (3 − √5)/2 bound;
- [`review-2/`](review-2/REVIEW.md) (2026-11-28, Claude Opus): all results, the Lean fidelity and the paper;
- [`review-3/`](review-3/REVIEW.md) (2026-11-28, Claude Opus): the F2 formalizations (Poonen, real
  kernel, any ground type) and the paper;
- [`review-4/`](review-4/REVIEW.md) (2026-11-28, Claude Opus): the F8 formalizations (group 4 below) and
  the paper;
- a read of the written proof in `notes/` by a fresh Claude Fable agent (`notes/README.md`).

Reviews dated before 28 November 2026 cite the paper at `papers/frankl/`; it is now at `paper/`.

The package contains four groups of results:

1. **FranklA–F, FranklLP, FranklDual, FranklKernel, FranklKernelR, FranklStatement**: Frankl's
   conjecture is equivalent to its monotone-weighted form (natural-number and real weights), to a
   hereditary form, and to a kernel form (rational and real).
2. **FranklG–K, EntIneq, Sharp1, FranklC1, FranklC1Any**: every union-closed family has an element that carries
   at least `(3 − √5)/2 ≈ 0.38197` of the total weight, for every monotone nonnegative weight; with
   constant weights, an element in at least `(3 − √5)/2` of the members.
3. **FranklOpt, FranklLocal, FranklPoonen**: Theorem B (if the optimal constant of the conjecture is
   attained, the weighted form has the same optimal constant), the transfer of local (Poonen-type)
   certificates to monotone weights, and Poonen's characterization of FC-families.
4. **FranklTransfer, FranklRemarks, FranklSmall, FranklEquidist**: the explicit counterexample
   transfer, the short remarks of notes/PROOF.md, Lemma 3 (its conclusion with explicit parameters,
   and the equidistribution step of the written proof), HW on at most five points, block power sets,
   and the exact statements of ADDENDA §5. See [Result 4](#result-4-remarks-transfer-and-small-cases-frankltransfer-franklremarks-franklsmall-franklequidist).

`FranklKernelR`, `FranklC1Any` and `FranklPoonen` were added on 2026-11-28. They are separate
`[[lean_lib]]` targets, built by default with every other library except `Kazazi`, and are documented in
[VERIFICATION.md, F2 formalizations](VERIFICATION.md#f2-formalizations). `FranklTransfer`,
`FranklRemarks`, `FranklSmall` and `FranklEquidist` were added later on 2026-11-28, in the same way, and
are documented in [VERIFICATION.md, F8 formalizations](VERIFICATION.md#f8-formalizations).

None of these proves Frankl's conjecture. Read [What this is not](#what-this-is-not) before you cite
anything here. [VERIFICATION.md](VERIFICATION.md) has the audit of 2026-11-27. It lists every
statement as printed by `#check`, its axioms, whether it is faithful to the claim, the findings and
fixes, the prior-art search, and what is still not formalized.

## Result 1: Frankl's conjecture ⇔ its monotone-weighted form (FranklA–F, FranklLP, FranklDual, FranklKernel, FranklStatement)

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

Also proved:

* `FranklA.mwf_iff_hw : MWF ↔ HW` and `FranklA.frankl_iff_hw : Frankl ↔ HW`. The duality `MWF → HW`
  goes through a self-contained Fourier–Motzkin proof of Ville's alternative over `ℚ`.
* Real weights: `FranklA.frankl_iff_mwfr : Frankl ↔ MWFR` and `FranklA.frankl_iff_hwr`. For one family
  and any real constant `c`, `FranklA.weighted_iff_hereditary` (Ville's alternative over an ordered
  field, `FranklLP.lean`).
* The kernel form K: `FranklA.kernel_iff_hereditary` (Hall's marriage theorem) and
  `FranklA.frankl_iff_kf : Frankl ↔ KF`, with rational `w` and `K`. With real `w` and `K`:
  `FranklA.kernel_iff_hereditaryR` (rational approximation and compactness) and
  `FranklA.frankl_iff_kfr : Frankl ↔ KFR`.
* `FranklA.frankl_iff_formalConjectures`: `FranklA.Frankl` is equivalent, at every universe level, to
  the statement `UnionClosed.union_closed` of google-deepmind/formal-conjectures.

This is an equivalence between two open statements. It does **not** prove Frankl's conjecture.

**Credit and prior art (note added 2026-11-28, after the literature audit
[`review-lit/REVIEW.md`](review-lit/REVIEW.md)).**

* **The question.** W. T. Gowers asked first whether weighted FUNC follows from FUNC: comment
  [#comment-153830](https://gowers.wordpress.com/2016/01/21/frankls-union-closed-conjecture-a-possible-polymath-project/#comment-153830)
  of 26 January 2016 on the post "Frankl's union-closed conjecture — a possible Polymath project?"
  ("I think it would be interesting to decide whether weighted FUNC follows from FUNC itself. I had
  tried it too without getting anywhere."). He wrote it in reply to T. Bloom, who had recorded a failed
  proof of the same implication the day before
  ([#comment-153807](https://gowers.wordpress.com/2016/01/21/frankls-union-closed-conjecture-a-possible-polymath-project/#comment-153807),
  25 January 2016). T. Fritz restated the question on 18 March 2016 under "FUNC4 — further variants"
  ([#comment-155439](https://gowers.wordpress.com/2016/02/22/func4-further-variants/#comment-155439)).
* **The construction.** The cube extension (`cube_extension`, Lemma 1) is Fritz's "fibre bundle"
  construction with Boolean-algebra fibres. Fritz gave it in
  [#comment-154199](https://gowers.wordpress.com/2016/01/29/func1-strengthenings-variants-potential-counterexamples/#comment-154199)
  (5 February 2016) on "FUNC1 — strengthenings, variants, potential counterexamples", and Gowers
  described it in "FUNC2 — more examples" (8 February 2016, section "More 'twisted' products"). The
  Polymath wiki page *Lattice approach*, section "From strong FUNC to weighted FUNC"
  ([Wayback snapshot](https://web.archive.org/web/20250715223130/http://michaelnielsen.org/polymath/index.php?title=Lattice_approach),
  page last edited 21 March 2016), uses it to derive the power-of-two case from Poonen's *strong* FUNC.
  Products and k-fold Cartesian powers are also Polymath11 tools (FUNC2, section "Products"; the wiki
  page, section "General observations"). The step added here is the normalisation `min g = 0`. It makes
  every new point of the extension strictly rarer than half, so plain FC replaces strong FUNC.
* **Originality.** No prior proof of FC ⇒ weighted FUNC was found in the sources searched (the five
  Polymath11 posts and their comments, the wiki, arXiv, zbMATH, OpenAlex, HAL, Zenodo, MathOverflow,
  GitHub; see [`review-lit/QUERIES.md`](review-lit/QUERIES.md)). A search that finds nothing does not
  prove novelty, and no human expert has been asked. Related: C. Harrafa, HAL
  [hal-05727548](https://hal.science/hal-05727548v1) (26 August 2026), proves weighted FUNC with
  constant 1/2 for strictly positive monotone weights under an additional "hereditary correlation
  condition" (abstract read only).

| file | content |
|---|---|
| `FranklA.lean` | `cube_extension` (Lemma 1; Fritz's fibre-bundle construction, normalised), `symmetric_power` (Lemma 2) |
| `FranklB.lean` | the path weights `T k c`, the ratio window `Bound`, one-step spreading (`step_improve`, `improve`), coverage of residues (`exists_steps`), contraction (`contract`) and `exists_tight_bound` |
| `FranklC.lean` | `pair_bound` (marginals vs. weights in `q`-th powers), `weights_transfer`, tuple-sum identities (`sum_tuples`, `sum_tuples_filter`) |
| `FranklD.lean` | rounding exponents `aExp`, `mwf_pos`, `frankl_imp_mwf`, `frankl_iff_mwf` |
| `FranklE.lean` | the hereditary form `HW`; `layer_cake`, `hw_imp_mwf`, `hw_imp_frankl` |
| `FranklF.lean` | Fourier-Motzkin elimination over `ℚ`, Ville's theorem of the alternative (`LP.ville`), `mwf_imp_hw`, `mwf_iff_hw`, `frankl_iff_hw` |
| `FranklLP.lean` | the same theorem of the alternative over any linearly ordered field (`LPF.ville_finset`) |
| `FranklDual.lean` | layer cake for real weights, `real_of_nat` (rounding), `weighted_iff_hereditary`, `MWFR`, `HWR`, `frankl_iff_mwfr`, `frankl_iff_hwr` |
| `FranklKernel.lean` | `IsKernel`, `kernel_iff_hereditary` (Hall), `KF`, `frankl_iff_kf` |
| `FranklKernelR.lean` | `IsKernelR`, `kernel_iff_hereditaryR`, `KFR`, `hwr_iff_kfr`, `frankl_iff_kfr`, `kf_iff_kfr` |
| `FranklStatement.lean` | transport of a family along a map injective on its ground set; `FormalConjecturesFrankl`, `frankl_iff_formalConjectures` |

### How the formal proof differs from the written one

The written proof of Lemma 3 ([notes/PROOF.md](notes/PROOF.md)) uses equidistribution of a walk on ℤ/q and real exponents `2^(a/q)`. The Lean proof is finitary and rational:

* `q = 2^(n+1)` and the exponent `a` is made odd at the top member, so one member generates all residues mod `q`; no primes are needed.
* Instead of a limit, the ratios `T k (c+1) / T k c` are trapped in a window `[lo, hi]` that shrinks by a fixed factor every `q` steps (a Doeblin-type contraction, `contract`).
* Weights are compared with the marginals in `q`-th powers (`pair_bound`, constant 8), and the root is taken against a rational `ρ` with `8 ≤ ρ^q` (`pair_bound_root`), so no real numbers occur.
* The final contradiction uses `ρ = 1 + 1/(2s)`, `s = ∑ ω`, and `ρ² (s − 1) < s` (`rho_sq_lt`).

### Not formalized

* The written Lemma 3 as a whole (real weights, prime `q`). Its conclusion is a standalone theorem
  for natural-number weights, proved by the different argument above (`FranklA.lemma3_explicit`,
  `FranklA.lemma3_approx`). Its equidistribution step is formalized as written
  (`FranklA.convPow_tendsto`, in `FranklEquidist.lean`). Theorem A does not need the rest.
* The remaining items are listed in [VERIFICATION.md](VERIFICATION.md#still-not-formalized).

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
filter). The proofs and the auxiliary lemmas were replaced. `EntIneq.lean`, `FranklJ.lean`, `Sharp1.lean` and
the audit and referee files were not changed.

Naming: "sharp" appears only in `Sharp1.one_var_sharp`, where the one-variable inequality really is sharp
(equality at `x = 1/φ`). The `_golden` names refer to the constant, not to optimality. `(3 − √5)/2` is the
best this method gives; it is not claimed to be the optimal constant for union-closed families.

## Result 3: Theorem B and local certificates (FranklOpt, FranklLocal, FranklC1)

```lean
theorem FranklOpt.theorem_B (c : ℝ) (hF : FUNC c) {γ : Type} [DecidableEq γ] (H₀ : Finset (Finset γ))
    (hUC : UnionClosed H₀) (hne : ∃ A ∈ H₀, A.Nonempty)
    (hatt : ∀ y : γ, ((H₀.filter (fun A => y ∈ A)).card : ℝ) ≤ c * H₀.card) : WR c
```

`FUNC c` says that every union-closed family with a nonempty member has an element of frequency at
least `c`. `hatt` says that `H₀` has no element of frequency above `c`. Together they say that `c`
is the optimal constant and that `H₀` attains it. `WR c` is the monotone-weighted statement with
constant `c` and real weights. `theorem_B_optimal` adds that no larger constant works for `WR`. The
proof is that of notes/ADDENDA.md §2: an `H₀`-extension in place of the cube extension, and the
approximation of `FranklB`–`FranklD` redone in base `|H₀|`. Whether the optimum is attained is
unknown, so this is a conditional theorem.

`FranklLocal.lean` covers two statements:

* `weighted_of_certified` and `exists_of_certified` (ADDENDA §3): a union-closed family that contains
  a certified configuration satisfies weighted FUNC. A certified configuration is a family with a
  Poonen weight.
* `hwr_of_small_member` (PROOF.md, Consequence 2): the hereditary form holds when the family has a
  member of size 1 or 2.

`FranklPoonen.lean` is a Lean formalization of Poonen's characterization of FC-families. It is not the
first formalization: Marić, Vučković and Živković formalized both certificate directions in
Isabelle/HOL (arXiv:1902.08765, 2019, Theorems 1 and 2). The Lean version states the two directions
as one equivalence, through a theorem of the alternative.

* `poonen` (and `poonen_rat`): `𝔅` is an FC-family on `X` iff some weight `c` certifies `(X, 𝔅, c)`.
* `weighted_of_fcFamily`: weighted FUNC, with an element of `X`, for every union-closed family that
  contains an FC-family.
* `poonen_theorem`: the Bruhn–Schaudt (Theorem 16) form with the condition `𝒦 = ℒ ⊎ 𝒦`. It needs
  `∅ ∈ ℒ`. `poonen_eq_form_needs_empty` shows that without it the "=" form fails, for `ℒ = {{0,1,2}}`.
  Poonen's 1992 paper was not consulted.

`FranklC1.lean` covers two statements:

* `hereditary_golden`: the LP-dual form of the `(3 − √5)/2` theorem.
* `union_closed_freq_any`: the unweighted `(3 − √5)/2` theorem for any ground type, stated like
  formal-conjectures.

`FranklC1Any.lean` gives the weighted theorem and its dual form for any ground type in any universe:
`FranklC1.union_closed_weighted_any` and `FranklC1.hereditary_golden_any`.

## Result 4: remarks, transfer and small cases (FranklTransfer, FranklRemarks, FranklSmall, FranklEquidist)

* `FranklA.counterexample_transfer` (notes/PROOF.md, Consequence 1). Unconditional. If a union-closed
  `F` with a monotone weight `ω : members → ℕ`, positive on a nonempty member, has
  `2 Σ_{A ∋ x} ω(A) < Σ ω` for every `x`, then the explicit family `transferFamily0 F ω` is union-closed,
  has a nonempty member, and every point lies in fewer than half of its members. The family is a
  cube extension of a `(k+1)`-fold product, with `q = 2^(14 s + 1)`, `s = Σ ω`, and explicit `k`.
  `counterexample_transfer_real` covers real weights, through `⌊N ω⌋`.
* `FranklA.fc_upset_of_hereditary`, `fc_upset_of_weighted`, `fc_upset_of_kernel`: for one family, HW,
  MWF or K implies FC for every nonempty up-set.
* `FranklA.monotone_of_mean`, `monotone_of_geometric`, `weighted_of_mean` (Consequence 3, first half):
  a union condition with a mean strictly above `min` forces monotonicity on the support.
* `FranklA.lemma3_explicit`, `lemma3_approx`: the conclusion of Lemma 3 for natural-number weights,
  with explicit `q`, `k`. `FranklA.norm_dft_lt_one`, `convPow_tendsto`, `expect_tendsto`: the
  equidistribution modulo a prime of the written Lemma 3, by Fourier inversion on `ZMod q`.
* `FranklA.hwr_of_card_le_five`: HW for every union-closed family on at most five points. This is
  proved, not computed. The six-point case stays a computation (`checks/`).
* `FranklA.blockPower_imbalance_zero`, `blockPower_hw`: block power sets have optimal hereditary
  margin 0.
* `FranklA.matching_iff_dominates`, `cyc5Up_no_matching` (ADDENDA §5): the matching `S ∪ φ(S) = U` is
  equivalent to stochastic domination of complements (Hall), and an explicit up-set of a
  vertex-transitive family on `ℤ/5` has no such matching.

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
  whose provenance was not verified. All of Mathlib was not replayed. `leanchecker` was not run on
  `FranklKernelR`, `FranklC1Any` and `FranklPoonen`. It was run on `FranklTransfer`, `FranklRemarks`,
  `FranklSmall` and `FranklEquidist`, one module at a time, with exit 0.
* **Scope of the formal statements.**
  * `FranklK` uses `α : Type` (universe 0) with `[Fintype α]`. `FranklC1.union_closed_freq_any`
    removes this restriction for the unweighted theorem, and `FranklC1.union_closed_weighted_any`
    and `FranklC1.hereditary_golden_any` remove it for the weighted theorem and its dual form.
  * Nothing is stated for infinite families.
* **Other formalizations.**
  * `Sharp1.one_var_sharp` (Boppana's inequality) is not the first Lean proof of it. B. S. Ho
    formalized a generalization in January 2026 (arXiv:2601.19327,
    github.com/boonsuan/entropy-inequality).
  * The GitHub repository nuki019/union-closed-03830 (created 2026-11-26) claims Lean proofs of
    larger unweighted constants. These claims were not checked here.
  * The open-math-agents registry (github.com/lefttosolve2/open-math-agents, directory `proofs/`)
    merged on 2026-11-27 Lean proofs of the formal-conjectures statements
    `Constant6a.c6a_lower_bound_first`, `(3 − √5)/2 ≤ C6a` (PR #2846, 05:23 UTC), and of larger
    constants up to `c6a_lower_bound_improved`, `0.38272 < C6a`, proved as `0.38273 ≤ C6a` (PR #2871,
    17:05 UTC). The statements are in formal-conjectures' `OptimizationConstants/6a.lean`. All are
    unweighted. They were not checked here.
  * Isabelle/HOL: Marić, Vučković and Živković (arXiv:1902.08765) formalized both directions of
    Poonen's certificate criterion before `FranklPoonen`. See also the AFP entry *Transitive
    Union-Closed Families* (Koutsoukou-Argyraki and Paulson).
  * In the sources searched we found no other formalization of a *weighted* bound. See
    [VERIFICATION.md](VERIFICATION.md#originality-bibliographic).
* **Computation.** The n ≤ 6 checks of notes/PROOF.md (Consequence 4) and the first row of
  notes/ADDENDA.md §4 are in [`checks/`](checks/) and were re-run on 2026-11-27: no violation among
  14,663 nontrivial classes on ≤ 5 points and 415,407 on 6 points. The ≤ 5-point part is now also a
  Lean theorem with a short proof (`FranklA.hwr_of_card_le_five`). Since 2026-11-28 the HW verdict is exact:
  `checks/exact_hw.py` gives every class a rational certificate w and verifies it by integer max-flow
  (logs in `checks/logs/`). This is a computation, not a formal proof; it depends on the enumeration, the
  orbit reduction and the max-flow code, not on Lean. The margin values in `checks/zero_margin.py` are still
  floating-point. The other rows of ADDENDA §4 (n = 7, 8, transitive and orbit families) used scripts that are
  not in this repository and were not re-run.

## Credits

* J. Gilmer: the entropy method and the first constant lower bound for the union-closed conjecture.
* R. Alweiss, B. Huang, M. Sellke; Z. Chase, S. Lovett; L. Pebody; W. Sawin: the constant `(3 − √5)/2`.
  `FranklH` follows the Gilmer / Chase–Lovett entropy argument.
* R. Boppana: the one-variable inequality `φ · x · h(x) ≤ h(x²)` (`Sharp1.one_var_sharp`;
  Alweiss–Huang–Sellke Claim 3).

## Build and audit

    cd lean                 # from the repository root
    export PATH="$HOME/.elan/bin:$PATH"
    lake exe cache get      # once, ~6 GB
    lake build                # default targets: every library except Kazazi
    lake build FranklLP FranklDual FranklKernel FranklStatement FranklLocal FranklC1 FranklOpt
    lake build FranklKernelR FranklC1Any FranklPoonen
    lake build FranklTransfer FranklRemarks FranklSmall FranklEquidist

    lake env lean Audit.lean       # FranklA–F: axioms and statements
    lake env lean AuditG.lean      # FranklG: transfer, E, W
    lake env lean AuditI.lean      # FranklI: the 8/25 version
    lake env lean AuditK.lean      # FranklK: axioms and statements of the two final theorems
    lake env lean Referee1.lean    # axioms of the final and intermediate theorems, definitions
    lake env lean Referee2.lean    # non-vacuity, concrete instances, limits of the method
    lake env lean AuditV.lean      # every headline theorem of groups 1–3 (VERIFICATION.md)
    lake env lean AuditF2.lean     # FranklKernelR, FranklC1Any, FranklPoonen (VERIFICATION.md, F2)
    lake env lean AuditF8.lean     # FranklTransfer, FranklRemarks, FranklSmall, FranklEquidist (F8)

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
