# Verification of the union-closed (Frankl) results

Date: 2026-11-27; updated 2026-11-28 ([F2](#f2-formalizations), [F8](#f8-formalizations)). Toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0` (the pins of `lean/`).
Scope: every claim about union-closed families made in `frankl-lean/README.md`, `notes/PROOF.md`,
`notes/ADDENDA.md`, `notes/README.md`, `REFEREE.md` and `REPLAY_AND_PRIOR_ART.md`.

**Nothing here proves Frankl's conjecture.** Result (A) is an equivalence between open statements.
Result (B) is conditional on a hypothesis nobody knows how to check. Result (C) gives the constant
`(3 − √5)/2 ≈ 0.382 < 1/2`, a known theorem from 2022.

## Summary

* **Faithfulness.** Each headline Lean statement says what the documents claim, within the scope
  limits listed in the table (ground type in universe 0; `Fintype` for `FranklK.union_closed_weighted`
  and `FranklC1.hereditary_golden`, a restriction lifted by `FranklC1.union_closed_weighted_any` and
  `FranklC1.hereditary_golden_any`, see [F2 formalizations](#f2-formalizations)). `FranklA.Frankl` is now proved equivalent, at every universe level, to the statement
  `UnionClosed.union_closed` of google-deepmind/formal-conjectures (`frankl_iff_formalConjectures`).
  No headline statement has contradictory hypotheses, and none is trivial. Degenerate cases (`{∅}`,
  the empty family, zero weights) are handled as in the literature.
* **Newly formalized in this session** (all compile with axioms `propext`, `Classical.choice`,
  `Quot.sound` only):
  real weights (`frankl_iff_mwfr`, `frankl_iff_hwr`, `weighted_iff_hereditary` for every constant);
  the kernel form K (`frankl_iff_kf`; Hall's theorem replaces Strassen);
  **Theorem B** (`FranklOpt.theorem_B`, `theorem_B_optimal`);
  the FC-family lemma of ADDENDA §3 and the local certificates of PROOF.md (`FranklLocal`);
  the LP-dual form of Corollary C1 (`FranklC1.hereditary_golden`);
  the `(3 − √5)/2` theorem for an arbitrary ground type (`FranklC1.union_closed_freq_any`).
* **Formalized on 2026-11-28 ([F8](#f8-formalizations)):** PROOF.md Consequence 1 as an explicit,
  unconditional construction with explicit `q`, `k` (`FranklA.counterexample_transfer`,
  `counterexample_transfer_real`); the up-set clause of "for a fixed family …"
  (`fc_upset_of_hereditary`, `fc_upset_of_weighted`, `fc_upset_of_kernel`); the first half of
  Consequence 3 (`monotone_of_mean`, `monotone_of_geometric`, `weighted_of_mean`); the conclusion of
  Lemma 3 as a standalone statement with explicit parameters (`lemma3_explicit`, `lemma3_approx`) and
  the equidistribution step of the written Lemma 3 (`convPow_tendsto`, `expect_tendsto`); HW on at
  most five points (`hwr_of_card_le_five`), the margin-0 property of block power sets
  (`blockPower_imbalance_zero`, `blockPower_hw`), and the two exact statements of ADDENDA §5
  (`matching_iff_dominates`, `cyc5Up_no_matching`).
* **Hand proofs.** The proof of Theorem B in ADDENDA §2 is correct: the formal proof follows it.
  The written Lemma 3 of PROOF.md was re-read for the F8 pass; it is correct (its error bookkeeping
  assumes `ε ≤ 1`, as it says, and the case `ε > 1` follows from `ε = 1`). No hand proof was found
  wrong.
* **Errors found.** These are errors in the documentation, not in the mathematics:
  stale "not formalized" statements, dangling links to files that are not in this repository, a
  false header comment in `FranklE.lean`, and a false packaging statement in `notes/README.md`.
  Details are in [Findings](#findings-and-fixes).
* **Originality.** The weighted statement is Polymath11's "weighted FUNC" (Gowers, 2016). The
  direction **FUNC ⇒ weighted FUNC** was an open question there: Gowers asked it on 26 January 2016,
  after a failed attempt by T. Bloom, and T. Fritz restated it on 18 March 2016. No prior proof of
  it was found in the sources searched. The construction it uses is Fritz's fibre bundle (see the
  [literature-audit note](#literature-audit-note-2026-11-28)). MWF ⇔ HW ⇔ K are routine
  LP-duality and flow statements. The weighted `(3 − √5)/2` bound is a few-line corollary of
  published entropy theorems. Other formalizations exist: **nuki019/union-closed-03830**
  (2026-11-26) claims stronger unweighted constants; the **open-math-agents** registry merged Lean
  proofs of unweighted constants from `(3 − √5)/2` up to `0.38273` on 2026-11-27; B. S. Ho (2026-01)
  formalized a generalization of Boppana's inequality; and Marić, Vučković and Živković formalized
  both directions of Poonen's theorem in Isabelle/HOL (arXiv:1902.08765). See
  [Originality](#originality-bibliographic).

## Per-theorem table

"Faithful?" compares the Lean statement, with every definition it uses unfolded (listing in the
[appendix](#appendix-a-definitions-as-printed-by-print)), against the claim in words. Every row has
axioms `[propext, Classical.choice, Quot.sound]` (`lake env lean AuditV.lean`, output in
[Appendix B](#appendix-b-check-output); rows 11a and 6 (real form), 8–10 (any type): `AuditF2.lean`;
rows 15–22: `AuditF8.lean`, output in [F8 formalizations](#f8-formalizations)).

| # | Claim in words | Lean name | Faithful? |
|---|---|---|---|
| 1 | Frankl's conjecture, as stated in the literature / formal-conjectures | `FranklA.Frankl`, `FranklA.frankl_iff_formalConjectures` | Yes. `Frankl` asks: every finite union-closed family of finite sets of some `β : Type` with a nonempty member has `x` with `|F| ≤ 2|F_x|`. The family `{∅}` and the empty family are excluded by the hypothesis "a nonempty member". That `x` lies in the ground set is automatic, since an `x` outside it gives `|F| ≤ 0`. The theorem proves `Frankl ↔` the verbatim formal-conjectures statement (any universe, `[Nonempty n]`, `A ≠ {∅}`, conclusion over `ℚ`). |
| 2 | FC ⇔ monotone-weighted Frankl (ℕ weights) | `FranklA.frankl_iff_mwf` | Yes for ℕ-valued weights. `ω` is monotone on `F` and positive on a nonempty member. Zero weights are allowed, as in Gowers' version, and the hypothesis excludes `ω ≡ 0` and `F = {∅}`. `ω ≡ 1` satisfies the hypotheses, so the statement is not vacuous. |
| 3 | FC ⇔ weighted FUNC with **real** weights | `FranklA.frankl_iff_mwfr` (and `mwf_iff_mwfr`, `mwf_imp_mwfr_direct`) | Yes. `MWFR` is Polymath11's weighted FUNC (`f ≥ 0`, monotone), plus nontriviality. |
| 4 | FC ⇔ HW (ℚ or ℝ probability vector, every up-set has nonnegative imbalance) | `FranklA.frankl_iff_hw`, `FranklA.mwf_iff_hw`, `FranklA.frankl_iff_hwr`, `FranklA.hw_iff_hwr` | Yes. Up-sets are taken relative to `F`. The empty up-set is allowed, but it is trivial. `w ≥ 0` everywhere and sums to 1 on `⋃F`. |
| 5 | Per family and per constant `c`: weighted (real) ⇔ hereditary with `c` | `FranklA.weighted_iff_hereditary` | Yes. This is the LP duality of PROOF.md §1 and the "by LP duality" step of ADDENDA C1. Ville's theorem over an ordered field is proved by Fourier–Motzkin elimination in `FranklLP.lean`. |
| 6 | HW ⇔ K (upward kernel) per family and `w`; FC ⇔ K | `FranklA.kernel_iff_hereditary`, `FranklA.frankl_iff_kf`; real-valued: `FranklA.kernel_iff_hereditaryR`, `FranklA.frankl_iff_kfr`, `FranklA.kf_iff_kfr`, `FranklA.hwr_iff_kfr` | Yes. `IsKernel`: `K ≥ 0` on `F × F`, `K(A,B) ≠ 0 ⇒ A ⊆ B`, rows sum to 1, column `B` sum `≤ 2w(B)`. These are the conditions of PROOF.md, with `ℚ` entries. `IsKernelR` and `KFR` are the same with `ℝ` entries (`FranklKernelR.lean`, see [F2 formalizations](#f2-formalizations)). |
| 7 | ADDENDA Theorem C: an entropy-increasing self-coupling for all laws with marginals `< c` gives W(c) | `FranklG.transfer` | Yes. `E α c` requires a coupling with both marginals `P` and `H(A ∪ B) > H(P)` for every law `P` on `2^α` with `H(P) > 0` and all marginals `< c` (on a finite type, the same as "`≤ u` for some `u < c`"). The Lean version only needs `c ≤ 1`. |
| 8 | Weighted `(3 − √5)/2` theorem (C1) | `FranklK.union_closed_weighted`, `FranklC1.union_closed_weighted_any` | Yes. The first is for `α : Type` with `[Fintype α]`. The second is for any `α` in any universe with `[DecidableEq α]`, and puts the element in `⋃F` (`FranklC1Any.lean`, see [F2 formalizations](#f2-formalizations)). |
| 9 | Unweighted `(3 − √5)/2` (Alweiss–Huang–Sellke, Chase–Lovett, Sawin, Pebody) | `FranklK.union_closed_freq`, `FranklC1.union_closed_freq_any` | Yes. `union_closed_freq_any` is the formal-conjectures statement with `1/2` replaced by `(3 − √5)/2`, for any ground type in any universe. It is exactly the AHS statement ("some `i` in at least a `(3−√5)/2` fraction of the sets", arXiv:2211.11731). It does not include the slightly larger constants of Sawin, Yu, Cambie, Liu and others. |
| 10 | C1, dual form: a probability vector with `Σ_{A∈V} w(A) ≥ ((3−√5)/2)|V|` on every up-set | `FranklC1.hereditary_golden`, `FranklC1.hereditary_golden_any` | Yes: finite type for the first, any type in any universe for the second. |
| 11 | ADDENDA §3 lemma: certified configuration in `F` ⇒ `Σ_x c_x(2d_x − T) ≥ 0` for monotone `ω ≥ 0` | `FranklA.weighted_of_certified`, `FranklA.exists_of_certified` | Yes. `Certified X 𝔅 c` is Poonen's weight condition, written as in ADDENDA. |
| 11a | Poonen's theorem: `𝔅` is an FC-family on `X` iff some `c` certifies `(X, 𝔅, c)`; hence weighted FUNC for every union-closed family containing an FC-family | `FranklPoonen.poonen`, `FranklPoonen.poonen_rat`, `FranklPoonen.weighted_of_fcFamily` | Yes, for the `Certified` form of the documents. The Bruhn–Schaudt Theorem 16 form with "𝒦 = ℒ ⊎ 𝒦" is `FranklPoonen.poonen_theorem` and needs `∅ ∈ ℒ`; `FranklPoonen.poonen_eq_form_needs_empty` shows the hypothesis cannot be dropped (`ℒ = {{0,1,2}}`). Poonen's 1992 paper was not consulted. See [F2 formalizations](#f2-formalizations). |
| 12 | PROOF.md Consequence 2: local certificates are hereditary; HW holds when `F` has a member of size 1 or 2 | `FranklA.upset_of_certified`, `FranklA.certified_small`, `FranklA.hwr_of_small_member` | Yes (real `w`). |
| 13 | **Theorem B**: if the optimal constant `c*` is attained, then W(c*), and the weighted and unweighted optimal constants coincide | `FranklOpt.theorem_B`, `FranklOpt.theorem_B_optimal` | Yes. "`c*` attained by `H₀`" is formalized as two hypotheses: `FUNC c` (every nontrivial union-closed family has an element of frequency `≥ c`), and a nontrivial union-closed `H₀` all of whose elements have frequency `≤ c`. Together they force `c = c*`. The conclusion `WR c` uses real weights over all ground types. `theorem_B_optimal` adds that no larger constant works for `WR`. The hypotheses are consistent iff the optimum is attained. Nobody can check that today, which is why Theorem B is conditional. |
| 14 | Cross-check: Theorem B at `c = 1/2`, `H₀ = {∅, {()}}` re-derives `Frankl → MWFR` | `AuditV.frankl_imp_mwfr_via_B` | Sanity check of `theorem_B`'s hypotheses. It is an independent second route to row 3's forward direction (base-`|H₀|` machinery, not `cube_extension`). |
| 15 | PROOF.md Consequence 1: a violation of MWF gives an explicit counterexample to FC, with explicit `q`, `k` | `FranklA.counterexample_transfer`, `FranklA.transfer_pos`, `FranklA.not_frankl_of_violation`, `FranklA.counterexample_transfer_real`; cross-check `AuditF8.frankl_imp_mwf_via_transfer` | Yes, unconditionally (no `Frankl` hypothesis). For `ω : members → ℕ` monotone, positive on a nonempty member, with `2·Σ_{A∋x} ω < Σ ω` for every `x`, the family `transferFamily0 F ω` is union-closed, has a nonempty member, and every point of its ground type lies in strictly fewer than half of its members. It is the cube extension of the `(k+1)`-fold product of the support of `ω` by `⌊(a A₀+⋯+a A_k)/q⌋`, with `q = 2^(14s+1)` (`s = Σ ω`), `k = m q`, `m = 2(|F|·2^D)^q·2^(qD)`, `D = a(⋃F)`. For real weights the family is that of the rounded weight `⌊Nω⌋` (`N` large), which exists by `real_of_nat`. The `q` here is a power of 2 with the exponent made odd at the top member, not the prime `q` of the written Lemma 3. |
| 16 | "For a fixed family, each [of MWF, HW, K] implies FC for that family and for each of its up-sets" | `FranklA.fc_upset_of_hereditary` (any ordered field), `FranklA.fc_upset_of_weighted` (real weights), `FranklA.fc_upset_of_kernel` | Yes, for nonempty up-sets `V`. Each such `V` is union-closed, contains the nonempty member `⋃F`, and has an element (of `⋃F` for HW and K) in at least half of its members. The empty up-set is excluded, as it must be: it has no nonempty member. |
| 17 | PROOF.md Consequence 3, first half: a mean condition strictly above `min` forces monotonicity on the support | `FranklA.monotone_of_mean`, `FranklA.monotone_of_geometric`, `FranklA.weighted_of_mean`, `FranklA.weighted_of_mean_frankl` | Yes. `M` is any function with `min a b < M a b` for distinct positive `a, b`; the geometric mean is one. With `min ≤ M` as well, the support is union-closed and the weighted conclusion follows from `MWFR`, hence from Frankl. The second half (the `min` version is false for every constant) is Wang, arXiv:2609.25101, not formalized. |
| 18 | PROOF.md Lemma 3, conclusion, with explicit parameters (natural-number weights) | `FranklA.lemma3_explicit`, `FranklA.lemma3_approx` | Yes for `ω : members → ℕ` positive and monotone on a union-closed `F` with at least two members, and `ε = 1/L`: `g = ⌊Σ a(Aᵢ)/q⌋` on `(k+1)`-tuples is monotone, symmetric, vanishes somewhere, and `|ω_g/C − ω| ≤ ω/L` for some `C > 0`. Proved by the contraction of `FranklB`, not by equidistribution. |
| 19 | The equidistribution step of the written Lemma 3 (prime `q`, Fourier inversion on `ℤ/q`) | `FranklA.norm_dft_lt_one`, `FranklA.convPow_tendsto`, `FranklA.expect_tendsto`, `FranklA.dft_convPow`, `FranklA.convPow_eq_sum_tuples` | Yes, as written: if `q` is prime and the law `ν` of `a(B₁) mod q` charges two residues, then `|E e^{2πi t a(B₁)/q}| < 1` for `t ≠ 0`, `Pr[S_m ≡ r] → 1/q`, and `E[h(c + S_m)] → (1/q) Σ_r h(r)`. The other steps of the written proof (rounding, the identity for `ω_{g_k}`, the error bookkeeping) are not formalized; see [F8](#item-4-the-written-lemma-3). |
| 20 | PROOF.md Consequence 4: HW for every union-closed family on at most 5 points | `FranklA.hwr_of_card_le_five`, `FranklA.upset_sum_cM_nonneg` | Yes, for `|⋃F| ≤ 5`, real `w`. A proof, not a computation: a member of size 1 or 2 gives Consequence 2; otherwise the uniform weight on a nonempty member of minimum size works. The 6-point case remains a computation. |
| 21 | PROOF.md Consequence 4: block power sets have optimal hereditary margin 0 | `FranklA.blockPower_imbalance_zero`, `FranklA.blockPower_hw`, `FranklA.two_mul_card_filter_blockPower`, `FranklA.card_blockPower` | Yes. For pairwise disjoint nonempty blocks `𝔅`, every point of a block lies in exactly half of the `2^|𝔅|` members; every probability vector gives imbalance exactly 0 on `V = F`; HW holds with the uniform weight on one block. `{∅, S}` is `𝔅 = {S}`. |
| 22 | ADDENDA §5: the matching `S ∪ φ(S) = U` ⇔ stochastic domination of complements; the up-set version fails | `FranklA.matching_iff_dominates`, `FranklA.cyc5Up_no_matching` (with `cyc5_unionClosed`, `cyc5_generated`, `cyc5Up_upset`) | Yes. The first is for any family of subsets of `U` (Hall's theorem). The second reads "the analogous matching restricted to up-sets is false" as: an up-set `V` of a vertex-transitive family need not have a bijection `φ : V → V` with `S ∪ φ(S) = U`. Example: on `ℤ/5`, the family generated by the translates of `{0,1}` and its up-set of members containing `{0,1}` (checked by `decide`). The observation itself (such `φ` exists for vertex-transitive families) is unproved. |

**Trivial or vacuous?** No. Rows 1–6 are equivalences between nontrivial open statements. Their
two sides do not hold trivially, and the hypotheses are satisfiable (`ω ≡ 1`; `F = 2^[n]`). Row 13's
hypotheses hold, for example, for `c = 1/2` and `H₀ = {∅,{a}}` if Frankl's conjecture is true (row
14). `Sanity.lean` and `Referee2.lean` (unchanged, still compiling) check degenerate and concrete
instances.

**Hidden options and unsafe code.** In the Frankl, EntIneq, Sharp1 and audit files there is no
`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `@[implemented_by]`, `extern` or `opaque`. The
only `set_option` lines are `set_option linter.unusedSectionVars false` in `FranklF.lean`,
`FranklLP.lean` and `FranklOpt.lean`. That option only silences a linter warning. `Classical` is
used only through `classical` and `Classical.choice`, which is standard Mathlib practice and shows in
the axiom lists.

**Kernel replay.** `lake env leanchecker` was run on FranklA–F, FranklLP, FranklDual, FranklKernel,
FranklStatement, FranklLocal, FranklOpt, FranklC1, FranklG, FranklH, EntIneq, FranklJ, Sharp1, FranklK
and FranklI, with exit 0 for every module. (2026-11-28: also FranklTransfer, FranklRemarks,
FranklSmall and FranklEquidist, one per invocation, exit 0 each; see [F8](#f8-formalizations).) Exact log:
* All 20 modules in one invocation (before the final `FranklE.lean` comment fix): exit 0, 65 s.
* After the fix: batches A–F, LP/Dual/Kernel/Statement/Local and Opt/C1 exit 0.
* The batch G/H/EntIneq/J/Sharp1/K/I was killed by SIGTERM (exit 143) after 28 s, as was a second
  all-modules invocation. The cause was not determined. It was not memory: systemd reports peaks
  under 400 MB per module.
* Each of the seven modules of that batch then ran on its own with exit 0.

No negative control was run this session. `REPLAY_AND_PRIOR_ART.md` documents one for the same
binary. The checker binaries ship with the toolchain, and their provenance was not verified.

## Findings and fixes

1. **Stale "not formalized" claims (documentation).**
   * `README.md` said real weights and the kernel form K were not formalized.
   * `notes/PROOF.md` said "Not formalized: real weights, and Section 1 (MWF ⇔ HW ⇔ K)", although
     MWF ⇔ HW was already in `FranklF.lean`.
   * `notes/ADDENDA.md` said "None of the statements below is formalized", although Theorem C was
     `FranklG.transfer` and C1 was `FranklK.union_closed_weighted`.
   * `notes/README.md` said the same about real weights and K.

   **Fixed:** all four now point to this file, and the formal objects exist.
2. **Dangling references (documentation).** `README.md`, `notes/PROOF.md` and `notes/README.md`
   refer to `THEOREM-A.md`, `NOTES.md`, `lean/README.md`, `checks/`, `RESEARCH-LOG.md`,
   `tensor_check.py`, `hw.py`, `hw_all5.py`, `hw_bin.py`, `enum_min.cpp`. None of these files is in
   this repository. As a result, **the computational evidence** (PROOF.md Consequence 4,
   ADDENDA §4–§5) **cannot be reproduced from this repository**, and it was not re-run.
   **Fixed:** the README now says so. Links that cannot be repaired are marked as pointing outside
   the repository.
   (Superseded 2026-11-28: the n ≤ 6 scripts are now in [`checks/`](checks/) and were re-run, see the
   [addendum](#addendum-2026-11-27-integration-pass); the n ≤ 5 case is now a theorem, row 20. The
   other rows of ADDENDA §4 remain not reproducible from this repository.)
3. **False packaging statement.** `notes/README.md` said the Lean files "are a standalone Lake
   package … not yet registered in the shared `lean/` package". They are registered in
   `lean/lakefile.toml`. **Fixed.**
4. **False comment in Lean.** The header of `FranklE.lean` said "The converse MWF → HW … is not
   formalized", but it is `FranklA.mwf_imp_hw` (in `FranklF.lean`). **Fixed** (comment only; all dependants rebuilt).
5. **Scope (no defect, now documented).** `FranklA.Frankl` quantifies over `β : Type` (universe 0),
   while formal-conjectures uses `Type*` and `A ≠ {∅}`. The two are proved equivalent
   (`frankl_iff_formalConjectures`, via an encoding of the finite ground set into `Option (Fin k)`).
   The weighted `(3 − √5)/2` theorem is stated for `Fintype α`. The unweighted one is now also
   available for arbitrary types (`union_closed_freq_any`). (2026-11-28: the weighted one and its
   dual form are now also available for arbitrary types, `union_closed_weighted_any` and
   `hereditary_golden_any`.)
6. **Previous partial attempt.** `FranklLP.lean`, `FranklDual.lean` and `FranklKernel.lean` were
   left uncommitted by an earlier run. I reviewed them line by line against the claims. They compile
   with standard axioms only, I found nothing incorrect, and I kept them. That run had appended
   `FranklLP` and `FranklDual` to `lean/lakefile.toml`. I kept those blocks and appended
   `FranklKernel`, `FranklStatement`, `FranklLocal`, `FranklC1` and `FranklOpt` (append only).
7. **Over-strong wording on novelty (documentation).** `notes/README.md` stated without
   qualification that the note "answers a question left open in Polymath11". **Fixed:** qualified as
   "not found answered in a bounded search; not refereed".
8. **Duplication (cost, not error).** `FranklOpt.lean` repeats several hundred lines of `FranklB`–`FranklD`
   with base `b` in place of 2 and constant `m/b` in place of 1/2 (pair bound constant `2b²`, window
   width `b − 1`). The original files were left untouched so that their verified statements do not
   move. A later cleanup could derive the base-2 files from the generic ones.

## Hand-proved statements: status

| Statement (source) | Status |
|---|---|
| Theorem A, FC ⇔ MWF ⇔ HW ⇔ K (PROOF.md) | Formalized (rows 2–6), with K in rational and in real form. The written Lemma 3 (equidistribution, prime `q`) is **not** the argument of the formal proof, which uses a finitary contraction with `q = 2^(n+1)`. Lemma 3's conclusion is a standalone theorem for natural-number weights (row 18), and the equidistribution step of the written proof is formalized as written (row 19). The written Lemma 3 as a whole (real weights, prime `q`) is not formalized; it is not needed (see [F8](#item-4-the-written-lemma-3)). |
| "For a fixed family MWF, HW, K are equivalent" (PROOF.md) | Formalized (`weighted_iff_hereditary` with `c = 1/2`, `kernel_iff_hereditary`). The clause "each implies FC for that family and each of its up-sets" is formalized for nonempty up-sets (row 16). |
| Consequence 1, counterexample transfer (PROOF.md) | Formalized as an explicit, unconditional construction with explicit `q`, `k` (row 15). |
| Consequence 2, local certificates; sizes 1 and 2 (PROOF.md) | Formalized (row 12). |
| Consequence 2, entropy bound (PROOF.md) | Formalized (rows 7–8). |
| Consequence 3, a mean above `min` forces monotonicity (PROOF.md) | First half formalized (row 17). Its second half (the min-version is false) is Wang, arXiv:2609.25101, an external result, not formalized. Its abstract confirms the statement. |
| Consequence 4, computational evidence (PROOF.md) | The `n ≤ 5` check is now a theorem (row 20) and the margin-0 property of block power sets is formalized (row 21). The `n = 6` check is an exact computation in [`checks/`](checks/), re-run 2026-11-28 (see the [addendum](#addendum-2026-11-27-integration-pass)), not formalized. The statement "the margin-0 classes are exactly the block power sets" is floating-point and not formalized. The sampled and structured searches are evidence only. |
| ADDENDA §4 (searches) | Not formalized. Row 1 (n ≤ 6) is the computation above; the other rows used scripts that are not in this repository and were not re-run. |
| ADDENDA §5 (vertex-transitive families) | The parenthetical equivalence and the last sentence are formalized (row 22). The observation itself is unproved. |
| Theorem C (ADDENDA §1) | Formalized (`FranklG.transfer`). |
| Corollary C1 (ADDENDA §1) | Formalized, both forms (rows 8, 10), for finite and for arbitrary ground types. The Lean proof goes through Boppana's inequality and the Chase–Lovett-style induction (`FranklH`), not through Sawin's Theorem 2 as the note cites. The statement is the same. |
| Corollary C2 (ADDENDA §1, conditional constants up to 0.38288525) | **Not formalized.** Obstacle: it needs the entropy inequalities of Yu, Cambie, Liu, Jiang and Costa–Sadhu (the last two computer-assisted, 2026 preprints) as statements `FranklG.E α c`. Given those, `FranklG.transfer` finishes the proof in one line. nuki019/union-closed-03830 claims a Lean proof of the unweighted 0.38288525. Whether its intermediate lemma has the form `E α c` (an arbitrary law with a self-coupling) was not checked. |
| Theorem B (ADDENDA §2) | Formalized (row 13). The hand proof is correct. One point is made explicit in Lean: `∅ ∈ H₀` is derived from the attainment (otherwise `H₀ ∪ {∅}` would beat `c*`), as in the note. |
| FC-family lemma (ADDENDA §3) | Formalized (rows 11, 11a). Row 11 is the lemma for certified configurations. Row 11a adds Poonen's characterization, so the claim "weighted FUNC holds for every family containing an FC-family" is formalized as stated (`FranklPoonen.weighted_of_fcFamily`). |

## Originality (bibliographic)

### Literature-audit note (2026-11-28)

An independent literature audit ([`review-lit/REVIEW.md`](review-lit/REVIEW.md), query log
[`review-lit/QUERIES.md`](review-lit/QUERIES.md)) corrected the credits below. The anchors, dates
and quotations were re-checked on the live blog pages on 2026-11-28.

* **The question.** W. T. Gowers asked it first, in comment
  [#comment-153830](https://gowers.wordpress.com/2016/01/21/frankls-union-closed-conjecture-a-possible-polymath-project/#comment-153830)
  of 26 January 2016 (1:09 pm) on "Frankl's union-closed conjecture — a possible Polymath project?":
  "I think it would be interesting to decide whether weighted FUNC follows from FUNC itself. I had
  tried it too without getting anywhere." He replied to T. Bloom's
  [#comment-153807](https://gowers.wordpress.com/2016/01/21/frankls-union-closed-conjecture-a-possible-polymath-project/#comment-153807)
  (25 January 2016, 10:21 pm), which records a failed proof ("I thought briefly that it easily
  followed from FUNC, before I realised my error"). Fritz's comment #155439 of 18 March 2016 on
  FUNC4 (quoted below) is a later restatement.
* **The construction.** `FranklA.cube_extension` (PROOF.md Lemma 1, paper Lemma `ext` with b = 2)
  is Fritz's "fibre bundle" construction with Boolean-algebra fibres:
  [#comment-154199](https://gowers.wordpress.com/2016/01/29/func1-strengthenings-variants-potential-counterexamples/#comment-154199)
  on FUNC1 (5 February 2016), described in "FUNC2 — more examples" (8 February 2016, section "More
  'twisted' products"). The Polymath wiki page *Lattice approach*, section "From strong FUNC to
  weighted FUNC" (Wayback snapshot 20250715223130, page last edited 21 March 2016), uses it to derive
  the power-of-two case from Poonen's strong FUNC. The step added here is the normalisation
  `min g = 0`, which makes every new point strictly rarer than half, so plain FC replaces strong
  FUNC. Products and k-fold Cartesian powers are Polymath11 tools (FUNC2 "Products"; the wiki page,
  "General observations"), not new ingredients.
* **Routine parts.** The layer-cake decomposition is Fritz's FUNC3 comment #154704 (21 February
  2016). The LP and its dual appear in Fritz's FUNC3 comment #154584 (18 February 2016) and Gowers'
  FUNC4 comment #154751 (22 February 2016). HW is the fractional relaxation of "uniform weighted
  FUNC", which A. Edgington disproved in FUNC3 comment #154685 (20 February 2016): in the family on
  ℤ/5 generated by the 2-intervals, the 7 members containing {2,3} carry weight 1, and the element 0
  lies in only 3 of them. After a rotation this is the up-set of `FranklA.cyc5Up_no_matching`
  (ADDENDA §5), so the example is Edgington's.
* **Poonen's theorem.** `FranklPoonen` is a Lean formalization, not the first formalization. F. Marić,
  B. Vučković and M. Živković, "Fully Automatic, Verified Classification of all Frankl-Complete (FC(6))
  Set Families", arXiv:1902.08765 (2019), formalize in Isabelle/HOL that a weight certificate implies
  FC (their Theorem 1) and that a dual certificate implies non-FC (their Theorem 2).
* **Other unweighted Lean proofs.** open-math-agents (github.com/lefttosolve2/open-math-agents,
  `proofs/`) merged `Constant6a.c6a_lower_bound_first`, `(3 − √5)/2 ≤ C6a` (PR #2846, 2026-11-27
  05:23 UTC), and `c6a_lower_bound_improved`, `0.38272 < C6a` proved as `0.38273 ≤ C6a` (PR #2871,
  2026-11-27 17:05 UTC), for the statements of formal-conjectures' `OptimizationConstants/6a.lean`.
  All are unweighted, and none was checked here.
* **Added references** (each checked against the record named): Pulaj–Raymond–Theis, EJC 23(3)
  (2016) P3.23, doi:10.37236/5749 (Crossref); Sarvate–Renaud, Ars Combin. 27 (1989) 149–154 (zbMATH
  0686.05001), for members of size 1 or 2; Pulaj–Wood, Exp. Math. 34(4) 719–727 (online 2024),
  doi:10.1080/10586458.2024.2410964 (Crossref); Pulaj, Math. Comp. 89(322) 829–857,
  doi:10.1090/mcom/3461 (Crossref); C. Harrafa, HAL hal-05727548 (26 August 2026; HAL API, abstract
  only), weighted FUNC with constant 1/2 for strictly positive monotone weights under an additional
  "hereditary correlation condition".
* **Open lead, not a result.** Yu (Entropy 2023, arXiv:2212.00658, p. 5) defines Γₙ(t) as an
  infimum over arbitrary laws with marginals at most t. If his bound holds for Γₙ(t) in that
  generality, Theorem C would give a weighted 0.38234. This was not checked.
* **Wording.** "May be new" and "the new ingredients" are replaced by "no prior proof found in the
  sources searched" in the paper, the READMEs and the notes.

Sources read in the session of 2026-11-27, with what they show:

* **Statement of weighted FUNC: known.** T. Gowers, "FUNC4 — further variants", 22 Feb 2016,
  <https://gowers.wordpress.com/2016/02/22/func4-further-variants/>. The post derives the monotone
  condition from Edgington's observation and calls weighted FUNC "a genuine strengthening" of
  FUNC. The Polymath wiki page "Frankl's union-closed conjecture" (Wayback snapshots of 2017 and
  2025-08-25, <https://web.archive.org/web/20250825004641/http://michaelnielsen.org/polymath1/index.php?title=Frankl%27s_union-closed_conjecture>)
  lists "Weighted FUNC" with exactly our hypotheses (`f ≥ 0`, `f(A) ≤ f(B)` for `A ⊆ B`) among the
  "conjectures that imply FUNC". Its "relationships" section gives no implication FUNC ⇒ weighted
  FUNC.
* **The open question: confirmed.** T. Fritz, comment #155439 on FUNC4, 18 March 2016, verbatim:
  "While I still don't know whether weighted FUNC follows from FUNC, there now is a proof that
  weighted FUNC with every weight a power of 2 follows from Poonen's strong FUNC". The fetched FUNC4
  page (≈390 comment anchors, the last dated 2023) has no later comment that answers it.
* **Bruhn–Schaudt survey**, "The journey of the union-closed sets conjecture", arXiv:1309.3297. Its
  only weights are Poonen/Knill weights on *elements* and Leck–Roberts–Simpson *size* weights
  (`w(A)` depending on `|A|`). It has no monotone family weights and no equivalence.
* **arXiv searches** ("union-closed" with "weighted"; "weighted FUNC") return Falgas-Ravry 2011
  (minimal weight), Pulaj 2017 (cutting planes for FC-families), Gendler 2025 (weighted cube,
  arXiv:2504.13347), Jafari 2026 (arXiv:2609.11358, layered version of the Leck–Roberts–Simpson
  weighted conjecture), and **Wang 2026** (arXiv:2609.25101, 19 Sep 2026: the *min*-type weighted
  conjecture of [Gow16] is false). Related but different: **Zargar 2023** (arXiv:2305.19338) proves
  Frankl-type statements for families drawn from Maxwell–Boltzmann distributions, a special class of
  monotone weights. None of these states FUNC ⇒ weighted FUNC.
* **Not re-read in this session:** Poonen 1992 (the FC-family weight criterion, the source of
  `Certified`), Pulaj–Raymond–Theis, Balla–Bollobás–Eccles, and the comment threads of FUNC1–FUNC3
  (an earlier session reports reading them; this session did not).

**Verdict on (A).**
* MWF ⇒ FC (take `ω ≡ 1`): trivial and known (Gowers 2016).
* MWF ⇔ HW: LP duality of the formulation recorded in FUNC4. Folklore level, not new.
* HW ⇔ K: Strassen / Hall. Routine.
* **FC ⇒ MWF for all monotone weights:** no prior proof found in the sources searched (those above
  and the 2026-11-28 audit). Its power-of-2 case is Fritz's wiki proof from Poonen's *strong* FUNC,
  and Lemma 1 is his fibre-bundle construction. The step added is the normalisation `min g = 0`,
  which lets plain FUNC replace strong FUNC. The k-fold product is a Polymath11 tool. The
  symmetrisation of Lemma 2 and the approximation of Lemma 3 were not found in the sources searched.
* The result is unrefereed. A bounded search that finds nothing is not proof of novelty.

**Verdict on (B).** No source discussing attainment of the optimal constant was found. The search
for this point was minimal: Theorem B was not searched separately beyond the queries above. Treat it
as unchecked for prior art.

**Verdict on (C).**
* The unweighted `(3 − √5)/2` bound is known: Alweiss–Huang–Sellke arXiv:2211.11731, Chase–Lovett
  arXiv:2211.11689, Sawin arXiv:2211.11504, and Pebody, all following Gilmer arXiv:2211.09055.
* The weighted form follows in a few lines from entropy theorems stated for arbitrary distributions,
  plus Gibbs' inequality (`REPLAY_AND_PRIOR_ART.md` reaches the same conclusion). We did not find it
  stated, but it is folklore level.
* **Other Lean formalizations exist:**
  * **nuki019/union-closed-03830** (GitHub, created 2026-11-26 10:33 UTC, Lean 4.36) claims
    kernel-checked unweighted bounds 0.38288525 (Costa–Sadhu, arXiv:2610.02295) and 0.3830, stated
    over `Fin n`. That is about 18 hours before this repository's union-closed commit (2026-11-27
    04:45 UTC). Not verified by me. The 0.3830 claim goes beyond the published literature.
  * **B. S. Ho**, "A generalization of Boppana's entropy inequality", arXiv:2601.19327 (27 Jan 2026),
    with Lean 4 code at <https://github.com/boonsuan/entropy-inequality> (`generalized_boppana`,
    real `k > 1`). Its case `k = 2` is Boppana's inequality, so `Sharp1.one_var_sharp` is **not** the
    first Lean proof of that inequality. Ho's repository does not contain a union-closed theorem.
  * **google-deepmind/formal-conjectures** states the conjecture and the 0.38234 variant (Yu) with
    `sorry`, and proves only small cases.
  * **kashiwabarakenji/frankl_lean** proves average rarity of ideal families, a different statement.
  * **Isabelle:** the AFP entry *Transitive_Union_Closed_Families* (Koutsoukou-Argyraki, Paulson,
    January 2025; the Aaronson–Ellis–Leader case); Marić–Živković–Vučković, "Formalizing Frankl's
    Conjecture: FC-families", arXiv:1207.3604; Marić–Vučković–Živković, arXiv:1902.08765, which
    formalizes both directions of Poonen's certificate criterion (added 2026-11-28); and an Isabelle
    preprint on a special case, arXiv:2609.20876 (title only seen).
  * **open-math-agents** (added 2026-11-28): merged Lean proofs of the unweighted bounds
    `(3 − √5)/2 ≤ C6a` (PR #2846) up to `0.38273 ≤ C6a` (PR #2871), 2026-11-27.
* In the sources searched, none of these formalizes a *weighted* union-closed bound, or results (A) or (B). The AFP was found
  through a web search, not browsed entry by entry.

## Still not formalized

1. Corollary C2 (conditional constants beyond `(3 − √5)/2`). It needs the external entropy
   inequalities stated as `FranklG.E α c`, and those rest on other authors' unverified 2026
   computer-assisted proofs. It stays conditional.
2. The written Lemma 3 of PROOF.md as a whole (real weights, prime `q`): only its equidistribution
   step is formalized (row 19); its conclusion is formalized for natural-number weights by the
   contraction argument (row 18). Theorem A does not need it (see [F8](#item-4-the-written-lemma-3)).
3. The second half of Consequence 3 (the `min` version is false): Wang, arXiv:2609.25101, external.
4. The computations: the `n = 6` exact check of Consequence 4 (scripts in [`checks/`](checks/)); the
   floating-point classification of the margin-0 families; the sampled and structured searches of
   Consequence 4 and ADDENDA §4. The `n ≤ 5` check and the margin-0 property of block power sets are
   now theorems (rows 20, 21).
5. ADDENDA §5: the observation that vertex-transitive families have the matching is unproved. Its
   parenthetical equivalence and its last sentence are formalized (row 22).

Formerly listed here and now formalized (2026-11-28, [F8 formalizations](#f8-formalizations)):
Consequence 1 as an explicit construction with explicit `q, k`; the up-set clause of "for a fixed
family …"; the first half of Consequence 3; the conclusion of Lemma 3 as a standalone statement and its
equidistribution step; the parts of Consequence 4 and ADDENDA §5 listed above.

Formerly listed here and now formalized (2026-11-28, [F2 formalizations](#f2-formalizations)):
Poonen's characterization of FC-families (`FranklPoonen.poonen`, `FranklPoonen.weighted_of_fcFamily`),
the weighted `(3 − √5)/2` theorem for ground types without `Fintype`
(`FranklC1.union_closed_weighted_any`, `FranklC1.hereditary_golden_any`), and the real-valued kernel
K (`FranklA.kernel_iff_hereditaryR`, `FranklA.frankl_iff_kfr`). The modules `FranklPoonen`,
`FranklKernelR` and `FranklC1Any` were compiled and audited (`AuditF2.lean`), but `leanchecker` was
not run on them.

## Reproduction

```sh
export PATH="$HOME/.elan/bin:$PATH"
cd lean
lake exe cache get        # once
lake build FranklA FranklB FranklC FranklD FranklE FranklF FranklLP FranklDual FranklKernel \
  FranklStatement FranklLocal FranklC1 FranklOpt FranklG FranklH EntIneq FranklI FranklJ Sharp1 FranklK
lake env lean AuditV.lean          # statements, definitions, axioms of every row above
lake env lean Audit.lean AuditK.lean Referee1.lean Referee2.lean Sanity.lean   # older audits, unchanged
lake env leanchecker FranklA FranklB FranklC FranklD FranklE FranklF FranklLP FranklDual \
  FranklKernel FranklStatement FranklLocal FranklOpt FranklC1 FranklG FranklH EntIneq FranklJ \
  Sharp1 FranklK FranklI           # kernel replay; run in smaller batches if it is interrupted
lake build FranklKernelR FranklC1Any FranklPoonen   # F2 modules (also built by a plain `lake build`)
lake env lean AuditF2.lean         # statements, definitions, axioms of the F2 modules
lake build FranklTransfer FranklRemarks FranklSmall FranklEquidist   # F8 modules (default targets)
lake env lean AuditF8.lean         # statements, definitions, axioms of the F8 modules
lake env leanchecker FranklTransfer   # likewise FranklRemarks, FranklSmall, FranklEquidist
```

On a machine shared with other jobs, I ran each step as one process under
`systemd-run --user --scope -p MemoryMax=7G`. `ulimit -v 7000000` does **not** work: Lean 4.35
cannot create its worker threads under a 7 GB address-space limit, even for a one-line file.

sha256 of the files added or changed in this session:

```
e7e59080ade92c83a8d30a231a1b35d5a4c9c6867c9058095484c08b40dcfe2d  FranklLP.lean
900f1f3f98d74eda6db5d7be529f4df3a9e126b6c0da8c6a67195e64e950eece  FranklDual.lean
564312a7c1c9b84bae14f303e476722dcb2cbd6c730979f6e1d49b0c6fb3a6e3  FranklKernel.lean
16384b6ea54f3cc7694b906d75c86589608a6a21e904649a29b680d298786937  FranklStatement.lean
ad95ef70fc719f32d143cf1a3398e38b1049128b996de26b7c1594520948eca8  FranklLocal.lean   (2026-11-28, header comment only; was 05664dee…1675)
18c54dfc1c670022f57da5c9edb85dfa8d0357bc6a9920fbffe3487eb060b205  FranklC1.lean
53eacf590f4ed508497681bbc2e1ac3a507ed371607ab0b2c61a68bce2b060ba  FranklOpt.lean
07b3e305e7f47a22a77108f94234b822e82f5fb36b303c5392758b68f186c5ce  FranklE.lean
9180e28661049de30c7aa9455ff274b3b9d32637d5c115633825abfaf6ee65bd  AuditV.lean
```

## Appendix A: definitions as printed by `#print`

```
def FranklA.UnionClosed : {β : Type} → [DecidableEq β] → Finset (Finset β) → Prop :=
fun {β} [DecidableEq β] F => ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def FranklA.Frankl : Prop :=
∀ (β : Type) [inst : DecidableEq β] (F : Finset (Finset β)),
  FranklA.UnionClosed F → (∃ A ∈ F, A.Nonempty) → ∃ x, #F ≤ 2 * #({A ∈ F | x ∈ A})
def FranklA.FormalConjecturesFrankl.{u} : Prop :=
∀ (n : Type u) [inst : DecidableEq n] [Nonempty n] (A : Finset (Finset n)),
  A ≠ {∅} → (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → ∃ i, 1 / 2 * ↑(#A) ≤ ↑(#({x ∈ A | i ∈ x}))
def FranklA.MWF : Prop :=
∀ (β : Type) [inst : DecidableEq β] (F : Finset (Finset β)) (ω : Finset β → ℕ),
  FranklA.UnionClosed F →
    (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
      (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) → ∃ x, ∑ A ∈ F, ω A ≤ 2 * ∑ A ∈ F with x ∈ A, ω A
def FranklA.MWFR : Prop :=
∀ (β : Type) [inst : DecidableEq β] (F : Finset (Finset β)) (ω : Finset β → ℝ),
  FranklA.UnionClosed F →
    (∀ A ∈ F, 0 ≤ ω A) →
      (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
        (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) → ∃ x, ∑ A ∈ F, ω A ≤ 2 * ∑ A ∈ F with x ∈ A, ω A
def FranklA.HW : Prop :=
∀ (β : Type) [inst : DecidableEq β] (F : Finset (Finset β)),
  FranklA.UnionClosed F →
    (∃ A ∈ F, A.Nonempty) →
      ∃ w,
        (∀ (x : β), 0 ≤ w x) ∧
          ∑ x ∈ F.biUnion id, w x = 1 ∧ ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1)
def FranklA.HWR : Prop :=
∀ (β : Type) [inst : DecidableEq β] (F : Finset (Finset β)),
  FranklA.UnionClosed F →
    (∃ A ∈ F, A.Nonempty) →
      ∃ w,
        (∀ (x : β), 0 ≤ w x) ∧
          ∑ x ∈ F.biUnion id, w x = 1 ∧ ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1)
def FranklA.IsKernel : {β : Type} → Finset (Finset β) → (β → ℚ) → (Finset β → Finset β → ℚ) → Prop :=
fun {β} F w K =>
  (∀ A ∈ F, ∀ B ∈ F, 0 ≤ K A B) ∧
    (∀ A ∈ F, ∀ B ∈ F, K A B ≠ 0 → A ⊆ B) ∧ (∀ A ∈ F, ∑ B ∈ F, K A B = 1) ∧ ∀ B ∈ F, ∑ A ∈ F, K A B ≤ 2 * ∑ x ∈ B, w x
def FranklA.KF : Prop :=
∀ (β : Type) [inst : DecidableEq β] (F : Finset (Finset β)),
  FranklA.UnionClosed F →
    (∃ A ∈ F, A.Nonempty) → ∃ w K, (∀ (x : β), 0 ≤ w x) ∧ ∑ x ∈ F.biUnion id, w x = 1 ∧ FranklA.IsKernel F w K
def FranklA.Certified : {β : Type} → [DecidableEq β] → Finset β → Finset (Finset β) → (β → ℝ) → Prop :=
fun {β} [DecidableEq β] X 𝔅 c =>
  (∀ x ∈ X, 0 ≤ c x) ∧
    0 < ∑ x ∈ X, c x ∧
      (∀ B ∈ 𝔅, B ⊆ X) ∧
        ∀ 𝒢 ⊆ X.powerset,
          (∀ A ∈ 𝒢, ∀ A' ∈ 𝒢, A ∪ A' ∈ 𝒢) →
            (∀ A ∈ 𝒢, ∀ B ∈ 𝔅, A ∪ B ∈ 𝒢) → 0 ≤ ∑ A ∈ 𝒢, (2 * ∑ x ∈ A, c x - ∑ x ∈ X, c x)
def FranklOpt.FUNC : ℝ → Prop :=
fun c =>
  ∀ (β : Type) [inst : DecidableEq β] (F : Finset (Finset β)),
    FranklA.UnionClosed F → (∃ A ∈ F, A.Nonempty) → ∃ x, c * ↑(#F) ≤ ↑(#({A ∈ F | x ∈ A}))
def FranklOpt.WR : ℝ → Prop :=
fun c =>
  ∀ (β : Type) [inst : DecidableEq β] (F : Finset (Finset β)) (ω : Finset β → ℝ),
    FranklA.UnionClosed F →
      (∀ A ∈ F, 0 ≤ ω A) →
        (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
          (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) → ∃ x, c * ∑ A ∈ F, ω A ≤ ∑ A ∈ F with x ∈ A, ω A
def FranklG.E : (α : Type) → [Fintype α] → [DecidableEq α] → ℝ → Prop :=
fun α [Fintype α] [DecidableEq α] c =>
  ∀ (P : Finset α → ℝ),
    FranklG.IsDist α P →
      0 < FranklG.ent α P →
        (∀ (x : α), FranklG.marg α P x < c) →
          ∃ π,
            (∀ (ab : Finset α × Finset α), 0 ≤ π ab) ∧
              (∀ (A : Finset α), ∑ B, π (A, B) = P A) ∧
                (∀ (B : Finset α), ∑ A, π (A, B) = P B) ∧ FranklG.ent α P < FranklG.ent α (FranklG.unionLaw α π)
def FranklG.W : (α : Type) → [DecidableEq α] → ℝ → Prop :=
fun α [DecidableEq α] c =>
  ∀ (F : Finset (Finset α)),
    FranklG.UnionClosed α F →
      ∀ (ω : Finset α → ℝ),
        (∀ A ∈ F, 0 ≤ ω A) →
          (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
            (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) → ∃ x, c * ∑ A ∈ F, ω A ≤ ∑ A ∈ F with x ∈ A, ω A
```

## Appendix B: `#check` output

Every theorem below also prints `depends on axioms: [propext, Classical.choice, Quot.sound]`.

```
FranklA.frankl_iff_formalConjectures : FranklA.Frankl ↔ FranklA.FormalConjecturesFrankl
FranklA.frankl_iff_mwf : FranklA.Frankl ↔ FranklA.MWF
FranklA.mwf_iff_hw : FranklA.MWF ↔ FranklA.HW
FranklA.frankl_iff_hw : FranklA.Frankl ↔ FranklA.HW
FranklA.frankl_iff_mwfr : FranklA.Frankl ↔ FranklA.MWFR
FranklA.frankl_iff_hwr : FranklA.Frankl ↔ FranklA.HWR
@FranklA.weighted_iff_hereditary : ∀ {β : Type} [inst : DecidableEq β] (c : ℝ) (F : Finset (Finset β)),
  FranklA.UnionClosed F →
    (∃ A ∈ F, A.Nonempty) →
      ((∀ (ω : Finset β → ℝ),
          (∀ A ∈ F, 0 ≤ ω A) →
            (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
              (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) → ∃ x, c * ∑ A ∈ F, ω A ≤ ∑ A ∈ F with x ∈ A, ω A) ↔
        ∃ w,
          (∀ (x : β), 0 ≤ w x) ∧
            ∑ x ∈ F.biUnion id, w x = 1 ∧
              ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → c * ↑(#V) ≤ ∑ A ∈ V, ∑ x ∈ A, w x)
@FranklA.kernel_iff_hereditary : ∀ {β : Type} [inst : DecidableEq β] (F : Finset (Finset β)) (w : β → ℚ),
  (∀ x ∈ F.biUnion id, 0 ≤ w x) →
    ((∃ K, FranklA.IsKernel F w K) ↔ ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1))
FranklA.frankl_iff_kf : FranklA.Frankl ↔ FranklA.KF
@FranklA.upset_of_certified : ∀ {β : Type} [inst : DecidableEq β] {X : Finset β} {𝔅 : Finset (Finset β)} {c : β → ℝ},
  FranklA.Certified X 𝔅 c →
    ∀ (F : Finset (Finset β)),
      FranklA.UnionClosed F →
        𝔅 ⊆ F → ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A ∩ X, c x - ∑ x ∈ X, c x)
@FranklA.weighted_of_certified : ∀ {β : Type} [inst : DecidableEq β] {X : Finset β} {𝔅 : Finset (Finset β)} {c : β → ℝ},
  FranklA.Certified X 𝔅 c →
    ∀ (F : Finset (Finset β)),
      FranklA.UnionClosed F →
        𝔅 ⊆ F →
          ∀ (ω : Finset β → ℝ),
            (∀ A ∈ F, 0 ≤ ω A) →
              (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) → 0 ≤ ∑ x ∈ X, c x * (2 * ∑ A ∈ F with x ∈ A, ω A - ∑ A ∈ F, ω A)
@FranklA.exists_of_certified : ∀ {β : Type} [inst : DecidableEq β] {X : Finset β} {𝔅 : Finset (Finset β)} {c : β → ℝ},
  FranklA.Certified X 𝔅 c →
    ∀ (F : Finset (Finset β)),
      FranklA.UnionClosed F →
        𝔅 ⊆ F →
          ∀ (ω : Finset β → ℝ),
            (∀ A ∈ F, 0 ≤ ω A) →
              (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) → ∃ x ∈ X, ∑ A ∈ F, ω A ≤ 2 * ∑ A ∈ F with x ∈ A, ω A
@FranklA.certified_small : ∀ {β : Type} [inst : DecidableEq β] (X : Finset β),
  X.Nonempty → #X ≤ 2 → FranklA.Certified X {X} fun x => 1
@FranklA.hwr_of_small_member : ∀ {β : Type} [inst : DecidableEq β] (F : Finset (Finset β)),
  FranklA.UnionClosed F →
    ∀ X ∈ F,
      X.Nonempty →
        #X ≤ 2 →
          ∃ w,
            (∀ (x : β), 0 ≤ w x) ∧
              ∑ x ∈ F.biUnion id, w x = 1 ∧
                ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1)
FranklG.transfer : ∀ (α : Type) [inst : Fintype α] [inst_1 : DecidableEq α], ∀ c ≤ 1, FranklG.E α c → FranklG.W α c
FranklK.union_closed_weighted : ∀ (α : Type) [Fintype α] [inst : DecidableEq α] (F : Finset (Finset α)),
  (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∀ (ω : Finset α → ℝ),
      (∀ A ∈ F, 0 ≤ ω A) →
        (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
          (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) → ∃ x, (3 - √5) / 2 * ∑ A ∈ F, ω A ≤ ∑ A ∈ F with x ∈ A, ω A
FranklK.union_closed_freq : ∀ (α : Type) [Fintype α] [inst : DecidableEq α] (F : Finset (Finset α)),
  (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A.Nonempty) → ∃ x, (3 - √5) / 2 * ↑(#F) ≤ ↑(#({A ∈ F | x ∈ A}))
FranklC1.hereditary_golden : ∀ (α : Type) [Fintype α] [inst : DecidableEq α] (F : Finset (Finset α)),
  (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
      ∃ w,
        (∀ (x : α), 0 ≤ w x) ∧
          ∑ x ∈ F.biUnion id, w x = 1 ∧
            ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → (3 - √5) / 2 * ↑(#V) ≤ ∑ A ∈ V, ∑ x ∈ A, w x
FranklC1.union_closed_freq_any : ∀ (n : Type u_1) [inst : DecidableEq n] [Nonempty n] (A : Finset (Finset n)),
  A ≠ {∅} → (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → ∃ i, (3 - √5) / 2 * ↑(#A) ≤ ↑(#({x ∈ A | i ∈ x}))
@FranklOpt.ext_of_attained : ∀ {γ : Type} [inst : DecidableEq γ] {H₀ : Finset (Finset γ)},
  (∀ A ∈ H₀, ∀ B ∈ H₀, A ∪ B ∈ H₀) →
    ∅ ∈ H₀ →
      ∀ {m : ℕ},
        0 < m →
          (∀ (y : γ), #({A ∈ H₀ | y ∈ A}) ≤ m) →
            (∀ (β : Type) [inst : DecidableEq β] (F : Finset (Finset β)),
                FranklA.UnionClosed F → (∃ A ∈ F, A.Nonempty) → ∃ x, m * #F ≤ #H₀ * #({A ∈ F | x ∈ A})) →
              FranklOpt.Ext m #H₀
FranklOpt.theorem_B : ∀ (c : ℝ),
  FranklOpt.FUNC c →
    ∀ {γ : Type} [inst : DecidableEq γ] (H₀ : Finset (Finset γ)),
      FranklA.UnionClosed H₀ →
        (∃ A ∈ H₀, A.Nonempty) → (∀ (y : γ), ↑(#({A ∈ H₀ | y ∈ A})) ≤ c * ↑(#H₀)) → FranklOpt.WR c
FranklOpt.theorem_B_optimal : ∀ (c : ℝ),
  FranklOpt.FUNC c →
    ∀ {γ : Type} [inst : DecidableEq γ] (H₀ : Finset (Finset γ)),
      FranklA.UnionClosed H₀ →
        (∃ A ∈ H₀, A.Nonempty) →
          (∀ (y : γ), ↑(#({A ∈ H₀ | y ∈ A})) ≤ c * ↑(#H₀)) → FranklOpt.WR c ∧ ∀ (c' : ℝ), FranklOpt.WR c' → c' ≤ c
```

## Addendum (2026-11-27, integration pass)

* The n ≤ 6 scripts were found in the earlier working tree and copied to [`checks/`](checks/). Re-run:
  `tensor_check.py` and `hw.py c5` reproduce the stated values; `enum_min 6 3` gives 415,408 classes
  (as stated); `hw_all5.py` (8 parts) checks 14,663 nontrivial classes on ≤ 5 points and `hw_bin.py`
  (10 parts) 415,407 on 6 points, with no violation. This supersedes Finding 2 and item 6 (renumbered 5 on 2026-11-28) of "Still not
  formalized" for those rows only; ADDENDA §4 rows n = 7, 8 and the transitive/orbit searches remain
  not reproducible from this repository.
* **Error found in PROOF.md Consequence 4 and corrected there:** it said the optimal hereditary margin
  is 0 only for two-member families. Block power sets (e.g. 2^[3]) also have margin exactly 0, since each
  block lies in half the members. The LP is floating-point (HiGHS), not exact; the text now says so. In the checked range the margin-0 classes are exactly the block power sets (18 on ≤ 5 points, 5 on 6 points; `checks/zero_margin.py`).

## F2 formalizations

Date: 2026-11-28. This section covers gaps G1 (Poonen's theorem), G5 (real kernel) and G6 (weighted
(3−√5)/2 bound for arbitrary ground types) of [`review-2/REVIEW.md`](review-2/REVIEW.md) §4. New Lean
files: `lean/FranklPoonen.lean`, `lean/FranklKernelR.lean`, `lean/FranklC1Any.lean` (each a
`[[lean_lib]]` in `lean/lakefile.toml`, included in `defaultTargets`), and the audit file
`lean/AuditF2.lean`.

Commands, run from `lean/` with the prefix
`flock <lockfile> systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0`:

* `lake build FranklKernelR FranklC1Any FranklPoonen`: `Build completed successfully (2429 jobs)`.
  The three new modules were compiled, and the old modules were replayed from cache.
* `lake env lean AuditF2.lean`: exit 0, with the output below.
* `python3 -I scripts/lean_forbidden.py lean` (from the repository root): no output, exit 0.

### G1: Poonen's theorem (`FranklPoonen`)

*Note added 2026-11-28:* this is a Lean formalization of Poonen's theorem. It was preceded by the
Isabelle/HOL formalization of both certificate directions by Marić, Vučković and Živković
(arXiv:1902.08765, Theorems 1 and 2). See the [literature-audit note](#literature-audit-note-2026-11-28).

* `FCFamily X 𝔅`: every union-closed `F` on any ground type `γ : Type` into which `α` embeds
  injectively, and which contains the image of every member of `𝔅`, has an `x ∈ X` with
  `|F| ≤ 2|F_x|`. No nontriviality hypothesis is needed. If `𝔅` has a nonempty member, then every test
  family `F` contains a nonempty set, so `F ≠ {∅}`. Otherwise `F = {∅}` is a legal test family, so
  `FCFamily` is false, and `Certified` is false as well (take 𝒢 = {∅}). So both sides of `poonen` agree.
  `FCFamily` formalizes the stronger reading of Bruhn–Schaudt's (i), "has an abundant element in [k]".
  That is the only reading under which their Theorem 16 is true. Poonen's 1992 text itself was not
  consulted (independent review: `review-3/REVIEW.md`).
* `poonen`: for `𝔅 ⊆ 2^X`, `FCFamily X 𝔅 ↔ ∃ c, Certified X 𝔅 c`. `Certified` is the definition
  already used by `FranklLocal` (paper Def. 7.1, ADDENDA §3). `poonen_rat` gives the same with a
  rational certificate.
  * ⇐: `certified_map` transports the certificate along the embedding. `exists_of_certified`
    with `ω ≡ 1` then finishes.
  * ⇒: if no certificate exists, `LPF.ville_finset` over `ℚ` gives `l ≥ 0` on the admissible
    families `𝒢`, with `∑_𝒢 l_𝒢 (2|𝒢_x| − |𝒢|) < 0` for every `x ∈ X`. Clearing denominators gives
    integers `n_𝒢`. Set `m = 2·2^|X| + 1`, let `I` be the set of tags (`m·n_𝒢` copies of each `𝒢`),
    and let `F` on `α ⊕ Tag α` consist of three parts: (union closure of `𝔅`) with tag `∅`, the
    copy `𝒢_j` with tag `I∖{j}` for each `j ∈ I`, and `2^X` with tag `I`. Then `F` is union-closed
    (`poonenFamily_unionClosed`) and contains `𝔅` (`poonenFamily_contains`). Its imbalance at
    `x ∈ X` is at most `2·2^|X| − m < 0` (`imb_poonenFamily`), so no element of `X` is abundant.
* `poonen_theorem`: the form of Bruhn–Schaudt, *The journey of the union-closed sets conjecture*,
  Theorem 16 (Poonen's original was not reachable). It uses universe `X = ⋃ℒ`, `c ≥ 0` with
  `∑ c_i = 1`, the condition `𝒦 = ℒ ⊎ 𝒦`, and the inequality `∑_i c_i|𝒦_i| ≥ |𝒦|/2`. Its hypothesis
  is `∅ ∈ ℒ`. Union-closedness of `ℒ` is not needed.
* `poonen_eq_form_needs_empty`: the hypothesis `∅ ∈ ℒ` cannot be dropped. `ℒ = {{0,1,2}}` is
  union-closed and satisfies the "=" condition with `c ≡ 1/3`, because the only admissible `𝒦` are
  `∅` and `{{0,1,2}}`. But `ℒ` is not an FC-family (`not_fcFamily_triangle`: the families
  `{∅, {i}, {0,1,2}}` force `2c_i ≥ c(X)` for i = 0, 1, 2).
* `weighted_of_fcFamily`: weighted FUNC, with an element of `X`, holds for every union-closed family
  that contains an FC-family. This was the claim of paper §7 and ADDENDA §3 that rested on Poonen.

**Comparison with the documents.** The documents' `Certified` uses closure under union
(`G ∪ B ∈ 𝒢`), allows any `X ⊇ ⋃𝔅` and any `𝔅`, and normalizes by `c(X) > 0`. `poonen` proves the
characterization in exactly this generality. It is equivalent to the Bruhn–Schaudt "=" form when
`∅ ∈ ℒ` (`poonen_theorem`) and strictly differs from it otherwise (`poonen_eq_form_needs_empty`). So
"the weight condition in Poonen's characterisation" is accurate for families containing ∅. The
literal "𝒦 = ℒ ⊎ 𝒦" quotation is only correct under the usual convention that ∅ belongs to every
union-closed family. The original 1992 text was not checked.

### G5: real kernel (`FranklKernelR`)

* `IsKernelR`, `hereditary_of_kernelR`: a real kernel gives the hereditary inequality, by the same
  double count as in the rational case.
* `kernel_of_hereditaryR` (paper Prop. HK for real `w`): for every `ε > 0`, round `w` up to a
  rational `w'` with `w ≤ w' < w + ε/(2(|U|+1))`. The hypothesis still holds for `w'`, so
  `kernel_of_hereditary` (Hall) gives a rational kernel, which has column slack at most `ε`. The
  slack-`1/(n+1)` kernel sets are closed, nested and nonempty inside the compact box `[0,1]^{F×F}`
  (`isCompact_univ_pi`), so they have a common point, which is a kernel with slack 0.
* `kernel_iff_hereditaryR`, `hwr_iff_kfr`, `frankl_iff_kfr : Frankl ↔ KFR`, `kf_iff_kfr`.

### G6: weighted (3−√5)/2 for arbitrary ground types (`FranklC1Any`)

* `union_closed_weighted_any`: any universe, only `DecidableEq α`, with the element in `⋃F`. The
  family is transported along `FranklA.encode`, and the weight along `pushWeight`, its fibre sum.
* `hereditary_golden_any`: the dual form in any universe. The probability vector is pulled back
  as `w ∘ encode`.

### Definitions (`#print`)

```
def FranklPoonen.FCFamily : {α : Type} → Finset α → Finset (Finset α) → Prop :=
fun {α} X 𝔅 =>
  ∀ (γ : Type) [inst : DecidableEq γ] (e : α → γ),
    Function.Injective e →
      ∀ (F : Finset (Finset γ)),
        FranklA.UnionClosed F → (∀ B ∈ 𝔅, Finset.image e B ∈ F) → ∃ x ∈ X, F.card ≤ 2 * {A ∈ F | e x ∈ A}.card
def FranklA.Certified : {β : Type} → [DecidableEq β] → Finset β → Finset (Finset β) → (β → ℝ) → Prop :=
fun {β} [DecidableEq β] X 𝔅 c =>
  (∀ x ∈ X, 0 ≤ c x) ∧
    0 < ∑ x ∈ X, c x ∧
      (∀ B ∈ 𝔅, B ⊆ X) ∧
        ∀ 𝒢 ⊆ X.powerset,
          (∀ A ∈ 𝒢, ∀ A' ∈ 𝒢, A ∪ A' ∈ 𝒢) →
            (∀ A ∈ 𝒢, ∀ B ∈ 𝔅, A ∪ B ∈ 𝒢) → 0 ≤ ∑ A ∈ 𝒢, (2 * ∑ x ∈ A, c x - ∑ x ∈ X, c x)
def FranklPoonen.uplus : {α : Type} → [DecidableEq α] → Finset (Finset α) → Finset (Finset α) → Finset (Finset α) :=
fun {α} [DecidableEq α] ℒ 𝒦 => Finset.image (fun p => p.1 ∪ p.2) (ℒ ×ˢ 𝒦)
def FranklPoonen.PoonenWeights : {α : Type} → [DecidableEq α] → Finset (Finset α) → (α → ℝ) → Prop :=
fun {α} [DecidableEq α] ℒ c =>
  (∀ i ∈ ℒ.biUnion id, 0 ≤ c i) ∧
    ∑ i ∈ ℒ.biUnion id, c i = 1 ∧
      ∀ 𝒦 ⊆ (ℒ.biUnion id).powerset,
        FranklA.UnionClosed 𝒦 →
          𝒦 = FranklPoonen.uplus ℒ 𝒦 → 1 / 2 * ↑𝒦.card ≤ ∑ i ∈ ℒ.biUnion id, c i * ↑{K ∈ 𝒦 | i ∈ K}.card
def FranklA.IsKernelR : {β : Type} → Finset (Finset β) → (β → ℝ) → (Finset β → Finset β → ℝ) → Prop :=
fun {β} F w K =>
  (∀ A ∈ F, ∀ B ∈ F, 0 ≤ K A B) ∧
    (∀ A ∈ F, ∀ B ∈ F, K A B ≠ 0 → A ⊆ B) ∧ (∀ A ∈ F, ∑ B ∈ F, K A B = 1) ∧ ∀ B ∈ F, ∑ A ∈ F, K A B ≤ 2 * ∑ x ∈ B, w x
def FranklA.KFR : Prop :=
∀ (β : Type) [inst : DecidableEq β] (F : Finset (Finset β)),
  FranklA.UnionClosed F →
    (∃ A ∈ F, A.Nonempty) → ∃ w K, (∀ (x : β), 0 ≤ w x) ∧ ∑ x ∈ F.biUnion id, w x = 1 ∧ FranklA.IsKernelR F w K
```

### Statements (`#check`)

```
@FranklPoonen.poonen : ∀ {α : Type} [inst : DecidableEq α] (X : Finset α) (𝔅 : Finset (Finset α)),
  (∀ B ∈ 𝔅, B ⊆ X) → (FranklPoonen.FCFamily X 𝔅 ↔ ∃ c, FranklA.Certified X 𝔅 c)
@FranklPoonen.poonen_rat : ∀ {α : Type} [inst : DecidableEq α] (X : Finset α) (𝔅 : Finset (Finset α)),
  (∀ B ∈ 𝔅, B ⊆ X) → (FranklPoonen.FCFamily X 𝔅 ↔ ∃ c, FranklA.Certified X 𝔅 fun x => ↑(c x))
@FranklPoonen.poonen_theorem : ∀ {α : Type} [inst : DecidableEq α] (ℒ : Finset (Finset α)),
  ∅ ∈ ℒ → (FranklPoonen.FCFamily (ℒ.biUnion id) ℒ ↔ ∃ c, FranklPoonen.PoonenWeights ℒ c)
FranklPoonen.not_fcFamily_triangle : ¬FranklPoonen.FCFamily {0, 1, 2} {{0, 1, 2}}
FranklPoonen.poonen_eq_form_needs_empty : (FranklPoonen.PoonenWeights {{0, 1, 2}} fun x => 1 / 3) ∧
  ¬FranklPoonen.FCFamily {0, 1, 2} {{0, 1, 2}}
@FranklPoonen.weighted_of_fcFamily : ∀ {α : Type} [inst : DecidableEq α] {X : Finset α} {𝔅 : Finset (Finset α)},
  (∀ B ∈ 𝔅, B ⊆ X) →
    FranklPoonen.FCFamily X 𝔅 →
      ∀ (F : Finset (Finset α)),
        FranklA.UnionClosed F →
          𝔅 ⊆ F →
            ∀ (ω : Finset α → ℝ),
              (∀ A ∈ F, 0 ≤ ω A) →
                (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) → ∃ x ∈ X, ∑ A ∈ F, ω A ≤ 2 * ∑ A ∈ F with x ∈ A, ω A
@FranklPoonen.certified_map : ∀ {α : Type} [inst : DecidableEq α] {γ : Type} [inst_1 : DecidableEq γ] (e : α → γ),
  Function.Injective e →
    ∀ {X : Finset α} {𝔅 : Finset (Finset α)} {c : α → ℝ},
      FranklA.Certified X 𝔅 c →
        FranklA.Certified (Finset.image e X) (Finset.image (Finset.image e) 𝔅) fun y => ∑ x ∈ X with e x = y, c x
@FranklA.hereditary_of_kernelR : ∀ {β : Type} (F : Finset (Finset β)) (w : β → ℝ) (K : Finset β → Finset β → ℝ),
  FranklA.IsKernelR F w K → ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1)
@FranklA.kernel_of_hereditaryR : ∀ {β : Type} [inst : DecidableEq β] (F : Finset (Finset β)) (w : β → ℝ),
  (∀ x ∈ F.biUnion id, 0 ≤ w x) →
    (∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1)) → ∃ K, FranklA.IsKernelR F w K
@FranklA.kernel_iff_hereditaryR : ∀ {β : Type} [inst : DecidableEq β] (F : Finset (Finset β)) (w : β → ℝ),
  (∀ x ∈ F.biUnion id, 0 ≤ w x) →
    ((∃ K, FranklA.IsKernelR F w K) ↔ ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1))
FranklA.hwr_iff_kfr : FranklA.HWR ↔ FranklA.KFR
FranklA.frankl_iff_kfr : FranklA.Frankl ↔ FranklA.KFR
FranklA.kf_iff_kfr : FranklA.KF ↔ FranklA.KFR
@FranklC1.union_closed_weighted_any : ∀ {α : Type u_1} [inst : DecidableEq α] (F : Finset (Finset α)),
  (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∀ (ω : Finset α → ℝ),
      (∀ A ∈ F, 0 ≤ ω A) →
        (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
          (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) → ∃ x ∈ F.biUnion id, (3 - √5) / 2 * ∑ A ∈ F, ω A ≤ ∑ A ∈ F with x ∈ A, ω A
@FranklC1.hereditary_golden_any : ∀ {α : Type u_1} [inst : DecidableEq α] (F : Finset (Finset α)),
  (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
      ∃ w,
        (∀ (x : α), 0 ≤ w x) ∧
          ∑ x ∈ F.biUnion id, w x = 1 ∧
            ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → (3 - √5) / 2 * ↑V.card ≤ ∑ A ∈ V, ∑ x ∈ A, w x
```

### Axioms

```
'FranklPoonen.poonen' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklPoonen.poonen_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklPoonen.poonen_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklPoonen.not_fcFamily_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklPoonen.poonen_eq_form_needs_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklPoonen.weighted_of_fcFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklPoonen.certified_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.hereditary_of_kernelR' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.kernel_of_hereditaryR' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.kernel_iff_hereditaryR' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.hwr_iff_kfr' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.frankl_iff_kfr' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.kf_iff_kfr' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklC1.union_closed_weighted_any' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklC1.hereditary_golden_any' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## F8 formalizations

Date: 2026-11-28. This section covers items 2–5 of the former list "Still not formalized" (item 1,
Corollary C2, stays conditional). New Lean files, each a `[[lean_lib]]` in `lean/lakefile.toml` and in
`defaultTargets` (Kazazi stays out): `lean/FranklTransfer.lean`, `lean/FranklRemarks.lean`,
`lean/FranklSmall.lean`, `lean/FranklEquidist.lean`, and the audit file `lean/AuditF8.lean`. No
existing Lean file was changed.

Commands, run from `lean/` with the prefix
`flock <lockfile> systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0`:

* `lake build`: `Build completed successfully (3548 jobs)`.
* `lake env lean AuditF8.lean`: exit 0, with the output below. All 32 `#print axioms` lines read
  `[propext, Classical.choice, Quot.sound]`.
* `lake env leanchecker M` for `M` = `FranklTransfer`, `FranklRemarks`, `FranklSmall`,
  `FranklEquidist`, one module per invocation: exit 0 each, no output.
* `python3 -I scripts/lean_forbidden.py lean` (from the repository root): no output, exit 0. Among the four F8
  modules, the only `decide` calls are in `FranklSmall` (the `cyc5` example); other modules
  (e.g. `FranklPoonen`, `AuditV`) also use kernel `decide` on small finite facts. There is no `native_decide`.
  F8 formalizes Lemma 3 for union-closed families; the written Lemma 3 allows any finite poset
  with a greatest element, a generality Theorem A does not need (independent review: `review-4/`).

### Item 2: Consequence 1, explicit counterexample transfer (`FranklTransfer`)

`counterexample_transfer` is unconditional. Hypotheses: `F` union-closed, `ω : Finset α → ℕ`
monotone on `F`, positive on a nonempty member, and `2 · Σ_{A ∈ F, x ∈ A} ω A < Σ_{A ∈ F} ω A` for
every `x : α` (a violation of MWF). Conclusion: `transferFamily0 F ω` is union-closed, has a nonempty
member, and every point `y` of its ground type has `2 · |{T : y ∈ T}| < |transferFamily0 F ω|`.

The family is explicit. Let `F'` be the support of `ω`, `s = Σ ω`, `L = 2s`.

* `q = qOf L = 2^(7L+1) = 2^(14s+1)`; `eight_le_qOf` gives `8 ≤ (1 + 1/L)^q`.
* `a = aOf F' ω L = aExp ω ω_min q (⋃F')`, the exponent `⌊log₂((ω B/ω_min)^q)⌋` of `FranklD`, plus 1
  at the top member when that value is even. `a(⋃F')` is odd, hence a unit modulo `q`.
* `D = a(⋃F')`, `m = mOf = 2 · (|F'| · 2^D)^q · 2^(qD)`, `k = kOf = m · q`. The value of `m` comes from
  `(1 − x)^m (1 + m x) ≤ 1` with `x = δ^q/2`, `δ = 1/(|F'| 2^D)`: it makes the window of
  `exists_bound_pow` narrower than `1/2^(qD)`.
* The family is `cubeExt (productFamily F' k) (floorExp a q k)`: the cube extension of the
  `(k+1)`-fold product family `{A₀ × {0} ∪ ⋯ ∪ A_k × {k}}` by `G = ⌊(a A₀ + ⋯ + a A_k)/q⌋`, on the
  ground type `(Σ _ : Fin (k+1), α) ⊕ ℕ`. `card_transferAux` and `card_filter_old` give its size and
  the frequency of an old point, `Σ_B T_k(a B)` and `Σ_{B ∋ x} T_k(a B)`, and
  `two_mul_card_filter_new` shows that every new point is in fewer than half of the members.
  `explicit_pair` gives `T_k(a B) ω(B') ≤ (1 + 1/L) T_k(a B') ω(B)`, so an old point in at least half
  of the members would give `s ≤ (1 + 1/(2s))² (s − 1)`, false.

This differs from the wording of Consequence 1 in one point: `q` is a power of 2 with the exponent
made odd at the top member, not the prime `q` and the `g_k` of the written Lemma 3. With the written
`g_k` the statement is also true, by the written Lemma 3 (row 19 checks its new step).
`counterexample_transfer_real` covers real weights: a real violation gives a violation by `⌊N ω⌋` for
large `N`, and then the family above. `N` comes from `real_of_nat` and is not given in closed form.
`AuditF8.frankl_imp_mwf_via_transfer` re-derives `Frankl → MWF` from the transfer.

### Item 3: the up-set clause and Consequence 3 (`FranklRemarks`)

* `fc_upset_of_hereditary` takes HW for one family `F` with a probability vector `w` over any ordered
  field. `fc_upset_of_weighted` takes MWF for `F` with real weights, and `fc_upset_of_kernel` takes a
  kernel for `(F, w)`. Each gives, for every nonempty up-set `V`: `V` is union-closed, `V` has a
  nonempty member (`⋃F ∈ V`), and some `x` has `|V| ≤ 2 |V_x|`. With HW or K, `x ∈ ⋃F`. Without
  "nonempty" the clause would be vacuous for `V = ∅`, which has no nonempty member, so the documents
  now say "nonempty up-set".
* `monotone_of_mean`: if `min a b < M a b` for distinct positive `a, b` and `μ(A ∪ B) ≥ M(μ A, μ B)`
  whenever `μ A, μ B > 0`, then `μ A ≤ μ B` for `A ⊆ B` in the support. `monotone_of_geometric` is the
  case `M = √(ab)` (Gowers' first condition, Edgington's remark). `weighted_of_mean` also assumes
  `min ≤ M`. Then the support is union-closed, and the weighted conclusion follows from `MWFR` (from
  Frankl in `weighted_of_mean_frankl`).

### Item 4: the written Lemma 3

**What the written argument proves.** Let `ω > 0` be a real monotone weight on a finite poset with a
greatest element and at least two elements, and let `ε > 0`. Then there are `k`, a symmetric monotone
`g : F^k → ℕ` with minimum 0, and `C > 0` with `|ω_g/C − ω| ≤ ε ω`. The argument uses a prime `q`
with `2^(2/q) ≤ 1 + ε/3` and `g_k = ⌊Σ a(Aᵢ)/q⌋`. I re-read the argument and found it correct. The final
bookkeeping is done for `ε ≤ 1`, as the text says, and the case `ε > 1` follows from `ε = 1`.

**What is formalized.**
* Its conclusion, for natural-number weights and `ε = 1/L`, with explicit `q, k` (`lemma3_explicit`
  gives the pairwise form, `lemma3_approx` the form with `C`). The proof is the contraction of
  `FranklB`, not equidistribution.
* Its one step that the formal proof does not share, the equidistribution modulo a prime, as written
  (`FranklEquidist`). `norm_dft_lt_one`: if `q` is prime and the law `ν` charges two residues, then
  `|𝓕ν(t)| < 1` for `t ≠ 0`. The proof uses the strict triangle inequality in `ℂ` and the injectivity
  of `ZMod.stdAddChar`. `dft_convPow` and Fourier inversion (`ZMod.dft`) give
  `convPow_tendsto: Pr[S_m ≡ r] → 1/q`, and then `expect_tendsto: E[h(c + S_m)] → (1/q) Σ_r h(r)`.
  The proof uses the latter with `h(s) = 2^{−(s mod q)/q}`. `convPow_eq_sum_tuples` checks that
  `convPow` is the law of `S_m`.

**Not formalized, and why it is not needed.** The other steps of the written proof (the rounding
`a = ⌊q log₂(ω/ω_min)⌋` with real logarithms, the identity
`ω_{g_k}(A) = ω'(A) Z^{k−1} E[h(a(A) + S_{k−1})]`, and the error bookkeeping) are not formalized, and
neither is Lemma 3 for real weights. Theorem A does not need them. The real-weight form of Theorem A
follows from the natural-number form by rounding (`real_of_nat`, `frankl_iff_mwfr`), and the
natural-number form uses the contraction argument.

### Item 5: computational claims (`FranklSmall`)

* `hwr_of_card_le_five`: HW, with real `w`, for every union-closed family with a nonempty member and
  `|⋃F| ≤ 5`. This is the `n ≤ 5` part of Consequence 4, now proved. If some member has size 1 or 2,
  `hwr_of_small_member` applies. Otherwise let `M` be a nonempty member of minimum size and `w` uniform
  on `M`. Put `c(A) = 2|A ∩ M| − |M|`.
  * If `|M| ≥ 4`, then `c ≥ 0` on nonempty members.
  * If `|M| = 3`, a nonempty member with `c < 0` has `|A ∩ M| = 1` and `A \ M = U \ M`. There are at
    most 3 such members, each with `c = −1`.
  * Hence the negative parts of the nonempty members sum to at least `−|M|`. The member `U` (and `M`,
    when `∅ ∈ V` and `M ≠ U`) pays for them (`upset_sum_cM_nonneg`).
  The proof matches the run: every class on ≤ 5 points was certified by the size-1/2 certificate or by
  the uniform weight on a minimal member. The `n = 6` check (415,407 classes, 3 of them certified by an
  LP vertex) stays a computation.
* `blockPower_imbalance_zero`, `blockPower_hw`, `two_mul_card_filter_blockPower`, `card_blockPower`:
  the block power set of pairwise disjoint nonempty blocks has `2^|𝔅|` members. Each point of a block
  lies in exactly half of them, every probability vector has imbalance exactly 0 on `V = F`, and HW
  holds with the uniform weight on one block. So the optimal hereditary margin is 0. The floating-point
  statement that these are the only margin-0 classes in the checked range is not formalized.
* `matching_iff_dominates` (ADDENDA §5, parenthetical) holds for any family `F` of subsets of `U`. A
  bijection `φ : F → F` with `S ∪ φ(S) = U` exists iff every up-set `𝒰` of `2^U` has
  `|{S ∈ F : U \ S ∈ 𝒰}| ≤ |F ∩ 𝒰|`. The proof uses Hall's theorem.
* `cyc5Up_no_matching` (ADDENDA §5, last sentence). `cyc5` is the family on `ℤ/5` generated by the
  translates of `{0,1}`: 16 members, union-closed, invariant under `x ↦ x + 1`, each member a union of
  translates (`cyc5_generated`). Its up-set `cyc5Up` of the members containing `{0,1}` has 7 members.
  Four of them miss `3` and three contain it, so no bijection `φ` of `cyc5Up` has `S ∪ φ(S) = ℤ/5`.
  The finite facts are checked by `decide`. This is one reading of "the analogous matching restricted
  to up-sets is false". The note does not define the statement.
* Not formalized: the `n = 6` check, the margin classification, the searches of ADDENDA §4, and the
  observation of ADDENDA §5 itself.

### Definitions and statements (`#print`, `#check` output of `AuditF8.lean`)

```
def FranklA.wminOf : {α : Type} → Finset (Finset α) → (Finset α → ℕ) → ℕ :=
fun {α} F ω => if h : F.Nonempty then F.inf' h ω else 0
def FranklA.qOf : ℕ → ℕ :=
fun L => 2 ^ (7 * L + 1)
def FranklA.aOf : {α : Type} → [DecidableEq α] → Finset (Finset α) → (Finset α → ℕ) → ℕ → Finset α → ℕ :=
fun {α} [DecidableEq α] F ω L => FranklA.aExp ω (FranklA.wminOf F ω) (FranklA.qOf L) (F.biUnion id)
def FranklA.mOf : {α : Type} → [DecidableEq α] → Finset (Finset α) → (Finset α → ℕ) → ℕ → ℕ :=
fun {α} [DecidableEq α] F ω L =>
  2 * (F.card * 2 ^ FranklA.aOf F ω L (F.biUnion id)) ^ FranklA.qOf L *
    2 ^ (FranklA.qOf L * FranklA.aOf F ω L (F.biUnion id))
def FranklA.kOf : {α : Type} → [DecidableEq α] → Finset (Finset α) → (Finset α → ℕ) → ℕ → ℕ :=
fun {α} [DecidableEq α] F ω L => FranklA.mOf F ω L * FranklA.qOf L
def FranklA.productFamily : {α : Type} →
  [DecidableEq α] → Finset (Finset α) → (k : ℕ) → Finset (Finset ((_ : Fin (k + 1)) × α)) :=
fun {α} [DecidableEq α] F k => Finset.image FranklA.tupleSet (Fintype.piFinset fun x => F)
def FranklA.floorExp : {α : Type} →
  [DecidableEq α] → (Finset α → ℕ) → ℕ → (k : ℕ) → Finset ((_ : Fin (k + 1)) × α) → ℕ :=
fun {α} [DecidableEq α] a q k T => (∑ i, a (FranklA.toTuple T i)) / q
def FranklA.transferAux : {α : Type} →
  [DecidableEq α] → Finset (Finset α) → (Finset α → ℕ) → ℕ → (k : ℕ) → Finset (Finset ((_ : Fin (k + 1)) × α ⊕ ℕ)) :=
fun {α} [DecidableEq α] F a q k => FranklA.cubeExt (FranklA.productFamily F k) (FranklA.floorExp a q k)
def FranklA.transferFamily : {α : Type} →
  [inst : DecidableEq α] →
    (F : Finset (Finset α)) →
      (ω : Finset α → ℕ) → Finset (Finset ((_ : Fin (FranklA.kOf F ω (2 * ∑ A ∈ F, ω A) + 1)) × α ⊕ ℕ)) :=
fun {α} [DecidableEq α] F ω =>
  FranklA.transferAux F (FranklA.aOf F ω (2 * ∑ A ∈ F, ω A)) (FranklA.qOf (2 * ∑ A ∈ F, ω A))
    (FranklA.kOf F ω (2 * ∑ A ∈ F, ω A))
def FranklA.transferFamily0 : {α : Type} →
  [inst : DecidableEq α] →
    (F : Finset (Finset α)) →
      (ω : Finset α → ℕ) →
        Finset (Finset ((_ : Fin (FranklA.kOf ({A ∈ F | 0 < ω A}) ω (2 * ∑ A ∈ F with 0 < ω A, ω A) + 1)) × α ⊕ ℕ)) :=
fun {α} [DecidableEq α] F ω => FranklA.transferFamily ({A ∈ F | 0 < ω A}) ω
def FranklA.inducedWeight : {α : Type} → Finset (Finset α) → (k : ℕ) → ((Fin (k + 1) → Finset α) → ℕ) → Finset α → ℕ :=
fun {α} F k g B => ∑ s ∈ Fintype.piFinset fun x => F, 2 ^ g (Fin.cons B s)
def FranklA.cM : {β : Type} → [DecidableEq β] → Finset β → Finset β → ℤ :=
fun {β} [DecidableEq β] M A => 2 * ↑(A ∩ M).card - ↑M.card
def FranklA.blockPower : {β : Type} → [DecidableEq β] → Finset (Finset β) → Finset (Finset β) :=
fun {β} [DecidableEq β] 𝔅 => Finset.image (fun I => I.sup id) 𝔅.powerset
def FranklA.cyc5 : Finset (Finset (Fin 5)) :=
{A | A.Nonempty ∧ ∀ x ∈ A, x + 1 ∈ A ∨ x - 1 ∈ A}
def FranklA.cyc5Up : Finset (Finset (Fin 5)) :=
{A ∈ FranklA.cyc5 | {0, 1} ⊆ A}
def FranklA.convPow : {q : ℕ} → [NeZero q] → (ZMod q → ℝ) → ℕ → ZMod q → ℝ :=
fun {q} [NeZero q] ν x => Nat.brecOn (motive := fun x => ZMod q → ℝ) x (FranklA.convPow._f ν)
-- (structural recursion; source: `| 0 => fun r => if r = 0 then 1 else 0`,
--  `| m + 1 => fun r => ∑ s, convPow ν m (r - s) * ν s`)
@FranklA.counterexample_transfer : ∀ {α : Type} [inst : DecidableEq α] (F : Finset (Finset α)),
  FranklA.UnionClosed F →
    ∀ (ω : Finset α → ℕ),
      (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
        (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) →
          (∀ (x : α), 2 * ∑ A ∈ F with x ∈ A, ω A < ∑ A ∈ F, ω A) →
            FranklA.UnionClosed (FranklA.transferFamily0 F ω) ∧
              (∃ T ∈ FranklA.transferFamily0 F ω, T.Nonempty) ∧
                ∀ (y : (_ : Fin (FranklA.kOf ({A ∈ F | 0 < ω A}) ω (2 * ∑ A ∈ F with 0 < ω A, ω A) + 1)) × α ⊕ ℕ),
                  2 * {T ∈ FranklA.transferFamily0 F ω | y ∈ T}.card < (FranklA.transferFamily0 F ω).card
@FranklA.transfer_pos : ∀ {α : Type} [inst : DecidableEq α] (F : Finset (Finset α)),
  FranklA.UnionClosed F →
    ∀ (ω : Finset α → ℕ),
      (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
        (∀ A ∈ F, 0 < ω A) →
          (∃ A ∈ F, A.Nonempty) →
            (∀ (x : α), 2 * ∑ A ∈ F with x ∈ A, ω A < ∑ A ∈ F, ω A) →
              FranklA.UnionClosed (FranklA.transferFamily F ω) ∧
                (∃ T ∈ FranklA.transferFamily F ω, T.Nonempty) ∧
                  ∀ (y : (_ : Fin (FranklA.kOf F ω (2 * ∑ A ∈ F, ω A) + 1)) × α ⊕ ℕ),
                    2 * {T ∈ FranklA.transferFamily F ω | y ∈ T}.card < (FranklA.transferFamily F ω).card
@FranklA.counterexample_transfer_real : ∀ {α : Type} [inst : DecidableEq α] (F : Finset (Finset α)),
  FranklA.UnionClosed F →
    ∀ (ω : Finset α → ℝ),
      (∀ A ∈ F, 0 ≤ ω A) →
        (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
          (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) →
            (∀ (x : α), 2 * ∑ A ∈ F with x ∈ A, ω A < ∑ A ∈ F, ω A) →
              ∃ ω',
                (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω' A ≤ ω' B) ∧
                  (∃ A ∈ F, A.Nonempty ∧ 0 < ω' A) ∧
                    (∀ (x : α), 2 * ∑ A ∈ F with x ∈ A, ω' A < ∑ A ∈ F, ω' A) ∧
                      FranklA.UnionClosed (FranklA.transferFamily0 F ω') ∧
                        (∃ T ∈ FranklA.transferFamily0 F ω', T.Nonempty) ∧
                          ∀
                            (y :
                              (_ : Fin (FranklA.kOf ({A ∈ F | 0 < ω' A}) ω' (2 * ∑ A ∈ F with 0 < ω' A, ω' A) + 1)) ×
                                  α ⊕
                                ℕ),
                            2 * {T ∈ FranklA.transferFamily0 F ω' | y ∈ T}.card < (FranklA.transferFamily0 F ω').card
@FranklA.not_frankl_of_violation : ∀ {α : Type} [inst : DecidableEq α] (F : Finset (Finset α)),
  FranklA.UnionClosed F →
    ∀ (ω : Finset α → ℕ),
      (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
        (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) → (∀ (x : α), 2 * ∑ A ∈ F with x ∈ A, ω A < ∑ A ∈ F, ω A) → ¬FranklA.Frankl
@FranklA.explicit_pair : ∀ {α : Type} [inst : DecidableEq α] {F : Finset (Finset α)} {ω : Finset α → ℕ},
  FranklA.UnionClosed F →
    (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
      (∀ A ∈ F, 0 < ω A) →
        (∃ A ∈ F, A.Nonempty) →
          2 ≤ F.card →
            ∀ {L : ℕ},
              1 ≤ L →
                ∀ B ∈ F,
                  ∀ B' ∈ F,
                    ↑(FranklA.T F (FranklA.aOf F ω L) (FranklA.qOf L) (FranklA.kOf F ω L) (FranklA.aOf F ω L B)) *
                        ↑(ω B') ≤
                      (1 + 1 / ↑L) *
                        (↑(FranklA.T F (FranklA.aOf F ω L) (FranklA.qOf L) (FranklA.kOf F ω L) (FranklA.aOf F ω L B')) *
                          ↑(ω B))
@FranklA.card_transferAux : ∀ {α : Type} [inst : DecidableEq α] (F : Finset (Finset α)) (a : Finset α → ℕ) (q k : ℕ),
  (FranklA.transferAux F a q k).card = ∑ B ∈ F, FranklA.T F a q k (a B)
@FranklA.card_filter_old : ∀ {α : Type} [inst : DecidableEq α] (F : Finset (Finset α)) (a : Finset α → ℕ) (q k : ℕ)
  (c : Fin (k + 1)) (x : α),
  {T ∈ FranklA.transferAux F a q k | Sum.inl ⟨c, x⟩ ∈ T}.card = ∑ B ∈ F with x ∈ B, FranklA.T F a q k (a B)
@FranklA.two_mul_card_filter_new : ∀ {α : Type} [inst : DecidableEq α] (F : Finset (Finset α)) (a : Finset α → ℕ)
  (q k : ℕ),
  (∃ B₀ ∈ F, a B₀ = 0) →
    ∀ (i : ℕ), 2 * {T ∈ FranklA.transferAux F a q k | Sum.inr i ∈ T}.card < (FranklA.transferAux F a q k).card
AuditF8.frankl_imp_mwf_via_transfer : FranklA.Frankl → FranklA.MWF
@FranklA.fc_upset_of_hereditary : ∀ {β : Type} [inst : DecidableEq β] {𝕜 : Type u_1} [inst_1 : Field 𝕜]
  [inst_2 : LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (F : Finset (Finset β)),
  FranklA.UnionClosed F →
    (∃ A ∈ F, A.Nonempty) →
      ∀ (w : β → 𝕜),
        (∀ (x : β), 0 ≤ w x) →
          ∑ x ∈ F.biUnion id, w x = 1 →
            (∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1)) →
              ∀ V ⊆ F,
                (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) →
                  V.Nonempty →
                    FranklA.UnionClosed V ∧
                      (∃ A ∈ V, A.Nonempty) ∧ ∃ x ∈ F.biUnion id, V.card ≤ 2 * {A ∈ V | x ∈ A}.card
@FranklA.fc_upset_of_weighted : ∀ {β : Type} [inst : DecidableEq β] (F : Finset (Finset β)),
  FranklA.UnionClosed F →
    (∃ A ∈ F, A.Nonempty) →
      (∀ (ω : Finset β → ℝ),
          (∀ A ∈ F, 0 ≤ ω A) →
            (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
              (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) → ∃ x, ∑ A ∈ F, ω A ≤ 2 * ∑ A ∈ F with x ∈ A, ω A) →
        ∀ V ⊆ F,
          (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) →
            V.Nonempty → FranklA.UnionClosed V ∧ (∃ A ∈ V, A.Nonempty) ∧ ∃ x, V.card ≤ 2 * {A ∈ V | x ∈ A}.card
@FranklA.fc_upset_of_kernel : ∀ {β : Type} [inst : DecidableEq β] (F : Finset (Finset β)),
  FranklA.UnionClosed F →
    (∃ A ∈ F, A.Nonempty) →
      ∀ (w : β → ℚ),
        (∀ (x : β), 0 ≤ w x) →
          ∑ x ∈ F.biUnion id, w x = 1 →
            ∀ (K : Finset β → Finset β → ℚ),
              FranklA.IsKernel F w K →
                ∀ V ⊆ F,
                  (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) →
                    V.Nonempty →
                      FranklA.UnionClosed V ∧
                        (∃ A ∈ V, A.Nonempty) ∧ ∃ x ∈ F.biUnion id, V.card ≤ 2 * {A ∈ V | x ∈ A}.card
@FranklA.monotone_of_mean : ∀ {β : Type} [inst : DecidableEq β] (F : Finset (Finset β)) (μ : Finset β → ℝ)
  (M : ℝ → ℝ → ℝ),
  (∀ (a b : ℝ), 0 < a → 0 < b → a ≠ b → min a b < M a b) →
    (∀ A ∈ F, ∀ B ∈ F, 0 < μ A → 0 < μ B → M (μ A) (μ B) ≤ μ (A ∪ B)) →
      ∀ A ∈ F, ∀ B ∈ F, 0 < μ A → 0 < μ B → A ⊆ B → μ A ≤ μ B
@FranklA.monotone_of_geometric : ∀ {β : Type} [inst : DecidableEq β] (F : Finset (Finset β)) (μ : Finset β → ℝ),
  (∀ A ∈ F, ∀ B ∈ F, 0 < μ A → 0 < μ B → √(μ A * μ B) ≤ μ (A ∪ B)) →
    ∀ A ∈ F, ∀ B ∈ F, 0 < μ A → 0 < μ B → A ⊆ B → μ A ≤ μ B
@FranklA.weighted_of_mean : ∀ {β : Type} [inst : DecidableEq β],
  FranklA.MWFR →
    ∀ (F : Finset (Finset β)),
      FranklA.UnionClosed F →
        ∀ (μ : Finset β → ℝ),
          (∀ A ∈ F, 0 ≤ μ A) →
            ∀ (M : ℝ → ℝ → ℝ),
              (∀ (a b : ℝ), 0 < a → 0 < b → min a b ≤ M a b) →
                (∀ (a b : ℝ), 0 < a → 0 < b → a ≠ b → min a b < M a b) →
                  (∀ A ∈ F, ∀ B ∈ F, 0 < μ A → 0 < μ B → M (μ A) (μ B) ≤ μ (A ∪ B)) →
                    (∃ A ∈ F, A.Nonempty ∧ 0 < μ A) → ∃ x, ∑ A ∈ F, μ A ≤ 2 * ∑ A ∈ F with x ∈ A, μ A
@FranklA.weighted_of_mean_frankl : ∀ {β : Type} [inst : DecidableEq β],
  FranklA.Frankl →
    ∀ (F : Finset (Finset β)),
      FranklA.UnionClosed F →
        ∀ (μ : Finset β → ℝ),
          (∀ A ∈ F, 0 ≤ μ A) →
            ∀ (M : ℝ → ℝ → ℝ),
              (∀ (a b : ℝ), 0 < a → 0 < b → min a b ≤ M a b) →
                (∀ (a b : ℝ), 0 < a → 0 < b → a ≠ b → min a b < M a b) →
                  (∀ A ∈ F, ∀ B ∈ F, 0 < μ A → 0 < μ B → M (μ A) (μ B) ≤ μ (A ∪ B)) →
                    (∃ A ∈ F, A.Nonempty ∧ 0 < μ A) → ∃ x, ∑ A ∈ F, μ A ≤ 2 * ∑ A ∈ F with x ∈ A, μ A
@FranklA.lemma3_explicit : ∀ {α : Type} [inst : DecidableEq α] (F : Finset (Finset α)),
  FranklA.UnionClosed F →
    ∀ (ω : Finset α → ℕ),
      (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
        (∀ A ∈ F, 0 < ω A) →
          (∃ A ∈ F, A.Nonempty) →
            2 ≤ F.card →
              ∀ {L : ℕ},
                1 ≤ L →
                  have q := FranklA.qOf L;
                  have k := FranklA.kOf F ω L;
                  have g := fun A => (∑ i, FranklA.aOf F ω L (A i)) / q;
                  (∀ A ∈ Fintype.piFinset fun x => F,
                      ∀ B ∈ Fintype.piFinset fun x => F, (∀ (i : Fin (k + 1)), A i ⊆ B i) → g A ≤ g B) ∧
                    (∀ (σ : Equiv.Perm (Fin (k + 1))) (A : Fin (k + 1) → Finset α), g (A ∘ ⇑σ) = g A) ∧
                      (∃ A ∈ Fintype.piFinset fun x => F, g A = 0) ∧
                        ∀ B ∈ F,
                          ∀ B' ∈ F,
                            ↑(FranklA.inducedWeight F k g B) * ↑(ω B') ≤
                              (1 + 1 / ↑L) * (↑(FranklA.inducedWeight F k g B') * ↑(ω B))
@FranklA.lemma3_approx : ∀ {α : Type} [inst : DecidableEq α] (F : Finset (Finset α)),
  FranklA.UnionClosed F →
    ∀ (ω : Finset α → ℕ),
      (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
        (∀ A ∈ F, 0 < ω A) →
          (∃ A ∈ F, A.Nonempty) →
            2 ≤ F.card →
              ∀ {L : ℕ},
                1 ≤ L →
                  ∃ C,
                    0 < C ∧
                      ∀ B ∈ F,
                        |↑(FranklA.inducedWeight F (FranklA.kOf F ω L)
                                    (fun A => (∑ i, FranklA.aOf F ω L (A i)) / FranklA.qOf L) B) /
                                C -
                              ↑(ω B)| ≤
                          1 / ↑L * ↑(ω B)
@FranklA.convPow_eq_sum_tuples : ∀ {q : ℕ} [inst : NeZero q] (ν : ZMod q → ℝ) (m : ℕ) (r : ZMod q),
  FranklA.convPow ν m r = ∑ x, if ∑ i, x i = r then ∏ i, ν (x i) else 0
@FranklA.dft_convPow : ∀ {q : ℕ} [inst : NeZero q] (ν : ZMod q → ℝ) (m : ℕ) (t : ZMod q),
  ZMod.dft (fun r => ↑(FranklA.convPow ν m r)) t = ZMod.dft (fun r => ↑(ν r)) t ^ m
@FranklA.norm_dft_lt_one : ∀ {q : ℕ} [inst : NeZero q],
  Nat.Prime q →
    ∀ (ν : ZMod q → ℝ),
      (∀ (r : ZMod q), 0 ≤ ν r) →
        ∑ r, ν r = 1 →
          ∀ {r₁ r₂ : ZMod q}, r₁ ≠ r₂ → 0 < ν r₁ → 0 < ν r₂ → ∀ {t : ZMod q}, t ≠ 0 → ‖ZMod.dft (fun r => ↑(ν r)) t‖ < 1
@FranklA.convPow_tendsto : ∀ {q : ℕ} [inst : NeZero q],
  Nat.Prime q →
    ∀ (ν : ZMod q → ℝ),
      (∀ (r : ZMod q), 0 ≤ ν r) →
        ∑ r, ν r = 1 →
          ∀ {r₁ r₂ : ZMod q},
            r₁ ≠ r₂ →
              0 < ν r₁ →
                0 < ν r₂ → ∀ (r : ZMod q), Filter.Tendsto (fun m => FranklA.convPow ν m r) Filter.atTop (nhds (1 / ↑q))
@FranklA.expect_tendsto : ∀ {q : ℕ} [inst : NeZero q],
  Nat.Prime q →
    ∀ (ν : ZMod q → ℝ),
      (∀ (r : ZMod q), 0 ≤ ν r) →
        ∑ r, ν r = 1 →
          ∀ {r₁ r₂ : ZMod q},
            r₁ ≠ r₂ →
              0 < ν r₁ →
                0 < ν r₂ →
                  ∀ (h : ZMod q → ℝ) (c : ZMod q),
                    Filter.Tendsto (fun m => ∑ s, FranklA.convPow ν m s * h (c + s)) Filter.atTop
                      (nhds (1 / ↑q * ∑ s, h s))
@FranklA.hwr_of_card_le_five : ∀ {β : Type} [inst : DecidableEq β] (F : Finset (Finset β)),
  FranklA.UnionClosed F →
    (∃ A ∈ F, A.Nonempty) →
      (F.biUnion id).card ≤ 5 →
        ∃ w,
          (∀ (x : β), 0 ≤ w x) ∧
            ∑ x ∈ F.biUnion id, w x = 1 ∧
              ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1)
@FranklA.upset_sum_cM_nonneg : ∀ {β : Type} [inst : DecidableEq β] (F : Finset (Finset β)),
  FranklA.UnionClosed F →
    (∃ A ∈ F, A.Nonempty) →
      (F.biUnion id).card ≤ 5 →
        (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
          ∀ {M : Finset β},
            M ∈ F →
              M.Nonempty →
                (∀ A ∈ F, A.Nonempty → M.card ≤ A.card) →
                  ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, FranklA.cM M A
@FranklA.card_blockPower : ∀ {β : Type} [inst : DecidableEq β] {𝔅 : Finset (Finset β)},
  (↑𝔅).PairwiseDisjoint id → (∀ B ∈ 𝔅, B.Nonempty) → (FranklA.blockPower 𝔅).card = 2 ^ 𝔅.card
@FranklA.unionClosed_blockPower : ∀ {β : Type} [inst : DecidableEq β] {𝔅 : Finset (Finset β)},
  FranklA.UnionClosed (FranklA.blockPower 𝔅)
@FranklA.two_mul_card_filter_blockPower : ∀ {β : Type} [inst : DecidableEq β] {𝔅 : Finset (Finset β)},
  (↑𝔅).PairwiseDisjoint id →
    (∀ B ∈ 𝔅, B.Nonempty) →
      ∀ {B : Finset β},
        B ∈ 𝔅 → ∀ {x : β}, x ∈ B → 2 * {A ∈ FranklA.blockPower 𝔅 | x ∈ A}.card = (FranklA.blockPower 𝔅).card
@FranklA.blockPower_imbalance_zero : ∀ {β : Type} [inst : DecidableEq β] {𝔅 : Finset (Finset β)},
  (↑𝔅).PairwiseDisjoint id →
    (∀ B ∈ 𝔅, B.Nonempty) →
      ∀ (w : β → ℝ),
        ∑ x ∈ (FranklA.blockPower 𝔅).biUnion id, w x = 1 → ∑ A ∈ FranklA.blockPower 𝔅, (2 * ∑ x ∈ A, w x - 1) = 0
@FranklA.blockPower_hw : ∀ {β : Type} [inst : DecidableEq β] {𝔅 : Finset (Finset β)},
  (↑𝔅).PairwiseDisjoint id →
    (∀ B ∈ 𝔅, B.Nonempty) →
      ∀ {B₁ : Finset β},
        B₁ ∈ 𝔅 →
          ∃ w,
            (∀ (x : β), 0 ≤ w x) ∧
              ∑ x ∈ (FranklA.blockPower 𝔅).biUnion id, w x = 1 ∧
                ∀ V ⊆ FranklA.blockPower 𝔅,
                  (∀ A ∈ V, ∀ B ∈ FranklA.blockPower 𝔅, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1)
@FranklA.matching_iff_dominates : ∀ {β : Type} [inst : DecidableEq β] (F : Finset (Finset β)) (U : Finset β),
  (∀ A ∈ F, A ⊆ U) →
    ((∃ φ, ∀ (S : ↥F), ↑S ∪ ↑(φ S) = U) ↔
      ∀ (𝒰 : Finset (Finset β)), (∀ A ∈ 𝒰, ∀ B ⊆ U, A ⊆ B → B ∈ 𝒰) → {S ∈ F | U \ S ∈ 𝒰}.card ≤ {T ∈ F | T ∈ 𝒰}.card)
FranklA.cyc5_card : FranklA.cyc5.card = 16
FranklA.cyc5_unionClosed : FranklA.UnionClosed FranklA.cyc5
FranklA.cyc5_generated : (∀ (i : Fin 5), {i, i + 1} ∈ FranklA.cyc5) ∧
  (∀ A ∈ FranklA.cyc5, A = {i | {i, i + 1} ⊆ A}.biUnion fun i => {i, i + 1}) ∧
    ∀ A ∈ FranklA.cyc5, Finset.image (fun x => x + 1) A ∈ FranklA.cyc5
FranklA.cyc5Up_upset : FranklA.cyc5Up ⊆ FranklA.cyc5 ∧
  ∀ A ∈ FranklA.cyc5Up, ∀ B ∈ FranklA.cyc5, A ⊆ B → B ∈ FranklA.cyc5Up
FranklA.cyc5Up_no_matching : ¬∃ φ, ∀ (S : ↥FranklA.cyc5Up), ↑S ∪ ↑(φ S) = Finset.univ
```

### Axioms

```
'FranklA.counterexample_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.transfer_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.counterexample_transfer_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.not_frankl_of_violation' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.explicit_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'AuditF8.frankl_imp_mwf_via_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.fc_upset_of_hereditary' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.fc_upset_of_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.fc_upset_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.monotone_of_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.monotone_of_geometric' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.weighted_of_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.weighted_of_mean_frankl' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.lemma3_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.lemma3_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.convPow_eq_sum_tuples' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.dft_convPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.norm_dft_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.convPow_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.expect_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.hwr_of_card_le_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.upset_sum_cM_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.card_blockPower' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.two_mul_card_filter_blockPower' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.blockPower_imbalance_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.blockPower_hw' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.matching_iff_dominates' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.cyc5_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.cyc5_unionClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.cyc5_generated' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.cyc5Up_upset' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklA.cyc5Up_no_matching' depends on axioms: [propext, Classical.choice, Quot.sound]
```

sha256 of the new files:

```
b83dbcb25cf609b16bf25f0c103d46a98800247ef9ebfdcd35183e12523837f2  FranklTransfer.lean
0df69315378f596b711365f258c9cd59e9c8e3daa34280f67cbcb3c6e7bf713d  FranklRemarks.lean
f4498eb05bdb011c2adf98cd9e0ed696252b0d7d73dc9248effa37ed9997aa90  FranklSmall.lean
7d4f99d7a2ab68794299b2db140026140afe9e79a88f47e0449703eeb3a5760a  FranklEquidist.lean
8ef392199797bf847556020b5973029000c8ed852728e25157b3ddd23b19fcd4  AuditF8.lean
```
