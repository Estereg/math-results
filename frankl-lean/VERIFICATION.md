# Verification of the union-closed (Frankl) results

Date: 2026-11-27. Toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0` (the pins of `lean/`).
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
* **Hand proofs.** The proof of Theorem B in ADDENDA §2 is correct: the formal proof follows it.
  No hand proof was found wrong.
* **Errors found.** These are errors in the documentation, not in the mathematics:
  stale "not formalized" statements, dangling links to files that are not in this repository, a
  false header comment in `FranklE.lean`, and a false packaging statement in `notes/README.md`.
  Details are in [Findings](#findings-and-fixes).
* **Originality.** The weighted statement is Polymath11's "weighted FUNC" (Gowers, 2016). The
  direction **FUNC ⇒ weighted FUNC** was an open question there (T. Fritz, 18 March 2016). We did
  not find it answered anywhere, so it is the only part that may be new. MWF ⇔ HW ⇔ K are routine
  LP-duality and flow statements. The weighted `(3 − √5)/2` bound is a few-line corollary of
  published entropy theorems. Other Lean formalizations exist: **nuki019/union-closed-03830**
  (2026-11-26) claims stronger unweighted constants, and B. S. Ho (2026-01) formalized a
  generalization of Boppana's inequality. See [Originality](#originality-bibliographic).

## Per-theorem table

"Faithful?" compares the Lean statement, with every definition it uses unfolded (listing in the
[appendix](#appendix-a-definitions-as-printed-by-print)), against the claim in words. Every row has
axioms `[propext, Classical.choice, Quot.sound]` (`lake env lean AuditV.lean`, output in
[Appendix B](#appendix-b-check-output)).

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
and FranklI, with exit 0 for every module. Exact log:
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
3. **False packaging statement.** `notes/README.md` said the Lean files "are a standalone Lake
   package … not yet registered in the shared `lean/` package". They are registered in
   `lean/lakefile.toml`. **Fixed.**
4. **False comment in Lean.** The header of `FranklE.lean` said "The converse MWF → HW … is not
   formalized", but it is `FranklF.mwf_imp_hw`. **Fixed** (comment only; all dependants rebuilt).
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
| Theorem A, FC ⇔ MWF ⇔ HW ⇔ K (PROOF.md) | Formalized (rows 2–6), with K in rational and in real form. The written Lemma 3 (equidistribution, prime `q`) is **not** the formal argument. The Lean proof uses a finitary contraction with `q = 2^(n+1)`, so the written Lemma 3 itself is unverified, but the theorem it serves is verified. |
| "For a fixed family MWF, HW, K are equivalent" (PROOF.md) | Formalized (`weighted_iff_hereditary` with `c = 1/2`, `kernel_iff_hereditary`). The clause "each implies FC for that family and each of its up-sets" follows by taking `ω = 1_V`, but it is **not** stated as a separate Lean theorem. |
| Consequence 1, counterexample transfer (PROOF.md) | Formal content: the contrapositive of `frankl_imp_mwf`. The explicit family (cube extension of a symmetric power) is built inside the proof of `FranklA.mwf_pos` but is **not exported** as a theorem with explicit `q, k`. |
| Consequence 2, local certificates; sizes 1 and 2 (PROOF.md) | Formalized (row 12). |
| Consequence 2, entropy bound (PROOF.md) | Formalized (rows 7–8). |
| Consequence 3, a mean above `min` forces monotonicity (PROOF.md) | **Not formalized** (a one-line remark). Its second half (the min-version is false) is Wang, arXiv:2609.25101, an external result. Its abstract confirms the statement. |
| Consequence 4, computational evidence (PROOF.md); ADDENDA §4, §5 | **Not formalized, not re-run.** The scripts are not in this repository (Finding 2). §5 is an unproved observation. |
| Theorem C (ADDENDA §1) | Formalized (`FranklG.transfer`). |
| Corollary C1 (ADDENDA §1) | Formalized, both forms (rows 8, 10), for finite and for arbitrary ground types. The Lean proof goes through Boppana's inequality and the Chase–Lovett-style induction (`FranklH`), not through Sawin's Theorem 2 as the note cites. The statement is the same. |
| Corollary C2 (ADDENDA §1, conditional constants up to 0.38288525) | **Not formalized.** Obstacle: it needs the entropy inequalities of Yu, Cambie, Liu, Jiang and Costa–Sadhu (the last two computer-assisted, 2026 preprints) as statements `FranklG.E α c`. Given those, `FranklG.transfer` finishes the proof in one line. nuki019/union-closed-03830 claims a Lean proof of the unweighted 0.38288525. Whether its intermediate lemma has the form `E α c` (an arbitrary law with a self-coupling) was not checked. |
| Theorem B (ADDENDA §2) | Formalized (row 13). The hand proof is correct. One point is made explicit in Lean: `∅ ∈ H₀` is derived from the attainment (otherwise `H₀ ∪ {∅}` would beat `c*`), as in the note. |
| FC-family lemma (ADDENDA §3) | Formalized (rows 11, 11a). Row 11 is the lemma for certified configurations. Row 11a adds Poonen's characterization, so the claim "weighted FUNC holds for every family containing an FC-family" is formalized as stated (`FranklPoonen.weighted_of_fcFamily`). |

## Originality (bibliographic)

Sources read in this session (2026-11-27), with what they show:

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
* **FC ⇒ MWF for all monotone weights:** not found in the sources above, so possibly new, within a
  bounded search. Its power-of-2 case is close to Fritz's 2016 remark (there from Poonen's *strong*
  FUNC). The new ingredients are the normalisation that uses plain FUNC, the symmetric-power trick
  (Lemma 2) and the approximation (Lemma 3).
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
    Conjecture: FC-families", arXiv:1207.3604; and an Isabelle preprint on a special case,
    arXiv:2609.20876 (title only seen).
* None of these formalizes a *weighted* union-closed bound, or results (A) or (B). The AFP was found
  through a web search, not browsed entry by entry.

## Still not formalized

1. Corollary C2 (conditional constants beyond `(3 − √5)/2`). It needs the external entropy
   inequalities stated as `FranklG.E α c`.
2. PROOF.md Consequence 1 as an explicit construction with explicit `q, k`. Only the contrapositive
   statement is formal.
3. PROOF.md Consequence 3, and the up-set clause of "for a fixed family …" (both short remarks).
4. The written Lemma 3 of PROOF.md (equidistribution argument). Its conclusion is formalized by a
   different argument.
5. All computational evidence: PROOF.md Consequence 4, ADDENDA §4. These are scripts outside this
   repository, not re-run. ADDENDA §5 is an unproved observation.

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
`flock /tmp/mr-lake.lock systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0`:

* `lake build FranklKernelR FranklC1Any FranklPoonen`: `Build completed successfully (2429 jobs)`.
  The three new modules were compiled, and the old modules were replayed from cache.
* `lake env lean AuditF2.lean`: exit 0, with the output below.
* `python3 -I scripts/lean_forbidden.py lean` (from the repository root): no output, exit 0.

### G1: Poonen's theorem (`FranklPoonen`)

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
