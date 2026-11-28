# Review 2: the union-closed (Frankl) results in `math-results`

Date: 2026-11-28. Hostile, independent referee pass. I worked from the definitions and trusted none of
the earlier conclusions (`REFEREE.md`, `REPLAY_AND_PRIOR_ART.md`, `VERIFICATION.md`). Nothing outside
this directory was edited, and nothing was committed.

Files in this directory:

| file | what it is |
|---|---|
| `REVIEW.md` | this report |
| `Review2.lean` | my own Lean checks: the verbatim formal-conjectures statement, consistency of the two constant-`c` formulations, monotonicity of `WR`, and axioms of every headline theorem |
| `exact_hw.py` | exact rational certificates for HW on every union-closed family with at most 6 points (integer max-flow, no floating point in the verdict) |
| `test_mincut.py` | cross-checks the exact min-cut against brute-force up-set enumeration, plus a negative control |
| `canon_reps.py`, `list_lp_cases.py` | orbit representatives; lists the families that need an LP-derived certificate |
| `logs/` | raw output of every run quoted below |

**Bottom line.** I found no mathematical error in any claimed theorem, and no Lean statement that is
vacuous or says something different from its claim. I tried degenerate cases (`∅`, `{∅}`, zero weights,
weights supported on `∅`, `c ≤ 0`, `c > 1`, universes) and quantifier order. Everything holds. The
problems are about what is not formalized, documentation that has gone stale or overstates, a
bibliography with errors and gaps, and a CI configuration that does not build the newer modules. One
result is stronger than its documents say: the n ≤ 6 hereditary-form evidence can be certified exactly
(§1.7).

---

## 0. Verdict table

| # | Claim | Math | Lean statement faithful? | Formalized? | Verdict |
|---|---|---|---|---|---|
| A1 | FC ⇒ MWF/weighted FUNC, integer and real weights (Theorem A, (a)⇒(b),(c)) | correct (paper §4 proof checked line by line; PROOF.md Lemma 3, the older version, also correct) | yes (`frankl_iff_mwf`, `frankl_iff_mwfr`) | yes | **accept** |
| A2 | MWF ⇒ FC | trivial (ω ≡ 1) | yes | yes | accept |
| A3 | per family: W_F(c) ⇔ HW_F(c), every real c | correct (minimax / Ville) | yes (`weighted_iff_hereditary`) | yes | accept |
| A4 | per family: HW_F(1/2) with w ⇔ a kernel exists | correct (cut argument checked) | yes for ℚ-valued w, K (`kernel_iff_hereditary`) | ℚ only, see G5 | accept, with a caveat |
| A5 | FC ⇔ HW ⇔ K (global) | correct | yes (`frankl_iff_hw`, `frankl_iff_hwr`, `frankl_iff_kf`) | yes (K over ℚ) | accept |
| A6 | `FranklA.Frankl` = formal-conjectures `UnionClosed.union_closed` | — | yes. Re-checked against the verbatim text fetched today (`Review2.fcVerbatim_iff`) | yes | accept |
| B | Theorem B: FUNC(c) + an H₀ attaining c ⇒ W(c), and no larger constant | correct | yes (`theorem_B`, `theorem_B_optimal`) | yes | accept (conditional theorem; the hypothesis is not known to be satisfiable unless FC holds) |
| C | Theorem C: E(c) ⇒ W(c) (Gibbs transfer) | correct | yes (`FranklG.transfer`) | yes | accept |
| C1 | weighted (3−√5)/2 bound; its LP-dual form | correct (via Sawin Thm 2 in the paper; via Boppana and the Chase–Lovett induction in Lean) | yes (`union_closed_weighted`, `hereditary_golden`), `Fintype α : Type` | yes, finite types only (G6) | accept |
| C1′ | unweighted (3−√5)/2, any ground type | known theorem (2022) | yes (`union_closed_freq_any`) | yes | accept (formalization of a known result; not first, see §4) |
| C2 | W(0.38288525), conditional | **not established**: the transfer needs each cited inequality in the form E(c), which nobody has checked | — | no (G2) | **reject as stated in ADDENDA**; the paper's hedged remark is acceptable |
| L | certified configuration ⇒ weighted inequality; HW for families with a member of size 1 or 2 | correct | yes (`weighted_of_certified`, `exists_of_certified`, `hwr_of_small_member`) | yes, assuming a certificate | accept |
| L′ | "weighted FUNC for every family containing an FC-family" | correct only granting Poonen's theorem | — | no (G1) | accept as conditional |
| LP | HW holds for every UC family on ≤ 6 points | correct. **Now exact**: rational certificates for all 14,663 + 415,407 classes (§1.7) | — | no (Python) | accept; upgrade the wording |
| Z | block power sets have hereditary margin 0; in the checked range only they do | first part proved (paper Example). Second part numerical only, and on 6 points it covers only min-size ≥ 3 families | — | no | accept the first part; reword the second |
| E | ADDENDA §4 rows n = 7, 8, transitive and orbit searches; §5 | not reproducible from the repository | — | no | **unverifiable**, as the docs already say |

---

## 1. Mathematics

### 1.1 Theorem A, FC ⇒ weighted FUNC (paper §4; PROOF.md §3)

I checked every step of the paper's base-b proof.

* **Lemma ext.** The extension is union-closed: fibres at j > g(A) are absent, and the coordinates in
  (max(g(A), g(A′)), g(A ∪ A′)] are filled with ∅ ∈ H₀. Φ is injective. The count of a new element
  (j, y) is `|(H₀)_y| · Σ_{g(A) ≥ j} b^{g(A)−1} ≤ (m/b)(T − b^{g(A₀)}) < (m/b)T`. The normalization
  g(A₀) = 0 is exactly what makes the inequality strict, so plain FC suffices. Correct.
* **Symmetric power.** The coordinate swap preserves G and moves `x ∈ A_i` to `x ∈ A_0`. The element
  produced by Ext lies in the ground set automatically: otherwise the right side is 0 and the left side
  is positive. Correct.
* **Mixing lemma.** (i) and (ii) are immediate. In (iii), the induction (P_i) uses two things:
  T_{k+i}(c + a₁) ≥ T_{k+i}(c), and eq. (delta) at each level. Since a₁ is a unit mod q, every residue
  is reached in fewer than q steps, which gives the contraction factor 1 − δ^q. Correct (δ is crude but
  valid).
* **Exponents and comparison.** I re-derived the sandwich `b^{a−1} ≤ (ω/w₀)^q ≤ b^{a+1}`. a(U) is
  odd and maximal, and a(s₀) = 0 with s₀ ≠ U because ω is not constant. In the comparison the exponents
  2 − j and j + 2 combine to the constant 2b² in both cases. With ε = 1/(2qD) and q a power of 2 with
  ρ^q ≥ 2b², the final chain `s ≤ ρ b d_x ≤ (1 + 1/(2s))(s − 1) < s` closes. Correct.
* **Steps 2 and 3.** Restricting to the support: the support is an up-set, hence union-closed and
  nontrivial. Rounding ⌊Nω⌋ with a pigeonhole on x. Correct.
* **PROOF.md Lemma 3** (the older equidistribution argument, no longer used). I also checked it. Its
  claims hold: q prime, two residues charged after the +1 at the top, and the stated sandwich. So
  "unverified" in VERIFICATION.md means unformalized, not wrong.

### 1.2 Dualities (paper §3)

* **Prop. WH (⇒).** The empty up-set column of N is 0, so λ charges a nonempty up-set, which contains U.
  Hence ω(U) > 0. Correct.
* **Prop. WH (⇐).** Averaging over w. Correct. For c > 1 both sides are false; for c ≤ 0 both are true.
  Consistent.
* **Prop. HK.** Both directions are correct. In the cut argument, finite capacity forces the up-closure
  of X to lie in S, and `|F∖X| + 2w[V] ≥ |F∖X| + |V| ≥ |F|`.

### 1.3 Theorem B (paper §5, ADDENDA §2, `FranklOpt`)

I checked: ∅ ∈ H₀ (otherwise H₀ ∪ {∅} beats c); `m = cb` is an integer; b ≥ 2; FUNC(c) is the
hypothesis of Lemma ext with c = m/b; optimality comes from ω ≡ 1 on H₀; and the hypotheses are
equivalent to "c = c* and H₀ attains it". When c ≤ 0 the hypotheses are contradictory, and the Lean
proof handles this case directly. Correct.

### 1.4 Theorem C and Corollary C1 (paper §6, ADDENDA §1)

* **Theorem C.** Correct. Q is supported on V = {ω > 0} because ω(A ∪ B) ≥ ω(A) > 0. Q ≪ P, and
  Gibbs' inequality gives `H(Q) ≤ log Z − E_Q log ω ≤ log Z − E_P log ω = H(P)`. If c ≤ 0, the
  hypothesis of E is never met and W(c) is trivially true.
* **C1 via Sawin.** Sawin's Theorem 2 is quoted correctly. The fetch agent confirmed the text:
  "independent samples from a distribution over subsets of [n] … Pr[i ∈ A] ≤ u". The claim
  "h(2u−u²) > h(u) for 0 < u < ψ" is true.
  * Nit: "is equivalent to u² − 3u + 1 > 0" holds on (0, 1/2), not for all u. Below u = 1 − 1/√2 the
    absolute-value inequality holds for a different reason. Harmless.

### 1.5 Corollary C2 (ADDENDA §1): finding F1

ADDENDA says: "The couplings in Yu, Cambie, Liu, Jiang and Costa–Sadhu are couplings of an arbitrary law
with itself, so their constants transfer: W(0.38288525) holds if the computer-assisted proofs of the two
2026 preprints are correct." The abstracts do not support this as written:

* **Jiang** (arXiv:2609.08291) builds "a global coupling by balancing inverse union multiplicities". That
  coupling depends on the family, not only on the law. The 0.38288525 bound comes from the *pointwise*
  part, independent plus conditionally independent sampling, which may well have the form E(c). Nobody
  has checked.
* **Liu** (arXiv:2306.08824) says part of the improvement holds "under numerically verified hypotheses".
  Costa–Sadhu (arXiv:2610.02295) say "the best previously proved lower bound is due to Liu and is above
  0.3823455" and work "within Liu's framework". So C2 is conditional on more than "the two 2026
  preprints".
* **Yu** (arXiv:2212.00658) states its Theorem 1 for OR-closed families. Its general-distribution bounds
  are in optimization form.

The paper's Remark ("larger constants, conditional") is properly hedged. ADDENDA §1 C2 and
VERIFICATION.md ("Given those, `FranklG.transfer` finishes the proof in one line") are not.

* **Severity:** medium (overclaim).
* **Fix:** reword C2 as "conditional on each inequality being proved for arbitrary laws, unchecked".
* **Suggestion:** Theorem C only needs E(c) for laws P = ω/Z with ω monotone on a union-closed
  support. Stating that weaker hypothesis, `E_mono`, would let results whose proofs use union-closed
  support (but not uniformity) transfer too. The Lean proof of `transfer` already only uses such P.

### 1.6 Local certificates (paper §7, ADDENDA §3, PROOF.md Consequence 2)

I checked the fibre argument, including closure under union with 𝔅 (which uses 𝔅 ⊆ X) and the layer
cake. Degenerate check: the weight supported on ∅ cannot occur for 𝔅 ⊆ F unless F = {∅}, and then
`Certified` fails at 𝒢 = {∅}, so there is no inconsistency. Prop. small is correct (sums +1/−1 and
+2/0/−2). Correct.

### 1.7 Computational evidence (paper §8, PROOF.md Consequence 4): exact re-check

I compiled `checks/enum.cpp` and `enum_min.cpp` and re-enumerated.

* **Counts.** `enum n` gives 2, 7, 61, 2,480, 1,385,552 union-closed families containing ∅ on [n] for
  n = 1…5. `canon_reps.py` gives 2, 5, 19, 184, 14,664 orbit representatives. These are the known counts
  of (non-isomorphic) Moore families, so the enumeration is right. `enum_min 6 3` gives 415,408
  representatives, as stated.
* **Exact certificates.** `exact_hw.py` does not decide by floating point. For each class it tries
  candidate rational w and verifies `min_V Σ_{A∈V}(2w(A) − 1) ≥ 0` exactly, by integer max-flow
  (max-weight closure). The checker matches brute force on 7,437 random instances, and a negative
  control is rejected (`logs/` and `test_mincut.py`).
* **Results** (`logs/exact5.log`, `logs/exact6_*.log`): no family failed.
  * ≤ 5 points: 14,663 nontrivial classes. 14,538 are certified by the size-1/2 local certificate and
    125 by the uniform w on a minimal nonempty member.
  * 6 points, nonempty members of size ≥ 3: 415,407 nontrivial classes. 415,404 are certified by the
    uniform w on a minimal nonempty member. The other 3 are certified by a rounded LP vertex
    (`list_lp_cases.py`): w = δ_x in two cases and w = (1/3)(δ₀ + δ₂ + δ₃) in one.

So "HW holds for every union-closed family on at most 6 points" is a theorem verified by exact rational
arithmetic. It rests on the enumeration code and my max-flow code, not on Lean. The documents can drop
"floating-point, evidence not proof" for this row, and keep a caveat about the trusted code.

**Unstated observation.** "Put uniform weight on a minimal nonempty member" fails only 3 times among
about 430,000 classes.

**Zero margin.** The block-power-set example is proved correctly (paper Example 8.1). The claim "in the
checked range these are exactly the families with margin 0" is numerical (tolerance 1e-7). On 6 points
the checked range is only the families whose nonempty members have size ≥ 3. That is why the count is 5
(block sizes {3}, {4}, {5}, {6}, {3,3}). On ≤ 5 points the count is 18, the number of partitions of
1, …, 5, which is consistent. PROOF.md Consequence 4 and the VERIFICATION addendum should say "on 6
points, among families with all nonempty members of size ≥ 3".

### 1.8 Other remarks checked

* **PROOF.md Consequence 3** ("a mean strictly above min forces monotonicity"): correct, and the
  converse holds for means ≤ max. "*The* weighted form equivalent to FC" (paper Remark 4.8) overstates
  this: it is one of the mean-type forms. Nit.
* **"These are checks of Frankl's conjecture on families far outside the known ranges"** (PROOF.md
  Consequence 4): justified. W_F(1/2) gives FC for every cube extension of a symmetric power of F with a
  symmetric monotone exponent, because the marginal weight M is monotone.
* **ADDENDA §5**: AEL (arXiv:2010.08795) proves the conjecture for "the union-closed family generated by
  the cyclic translates of any fixed set" (abstract; AFP entry says the same). ADDENDA's "settle one
  orbit of generators in an abelian group" is broader than the abstract. Reword to "cyclic translates",
  or cite where the abelian generalization appears.

---

## 2. Lean fidelity

### 2.1 Build and runs

All commands were run from `lean/` with the prescribed prefix
(`flock /tmp/mr-lake.lock systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0 lake …`).

* `lake build FranklA … FranklK FranklLP FranklDual FranklKernel FranklStatement FranklLocal FranklC1 FranklOpt`:
  `Build completed successfully (2442 jobs)`, mostly replayed from cache. That is not a fresh
  compilation; see §2.5.
* `lake env lean` on each audit file:

  | file | exit | log |
  |---|---|---|
  | Audit.lean | 0 | `logs/Audit.log` |
  | AuditG.lean | 0 | `logs/AuditG.log` |
  | AuditI.lean | 0 | `logs/AuditI.log` |
  | AuditK.lean | 0 | `logs/AuditK.log` |
  | AuditV.lean | 0 | `logs/AuditV.log` |
  | Referee1.lean | 0 | `logs/Referee1.log` |
  | Referee2.lean | 0 | `logs/Referee2.log` |
  | Sanity.lean | 0 | `logs/Sanity.log` |
  | `../frankl-lean/review-2/Review2.lean` (mine) | 0 | `logs/Review2.log` |

* **Axioms.** Every `depends on axioms` line in every log is `[propext, Classical.choice, Quot.sound]`.
  `grep` for any other list, for `sorryAx` and for `error` finds nothing. Re-printed independently in
  `Review2.lean`: `frankl_iff_mwf`, `frankl_iff_mwfr`, `mwf_iff_hw`, `frankl_iff_hw`, `frankl_iff_hwr`,
  `weighted_iff_hereditary`, `kernel_iff_hereditary`, `frankl_iff_kf`, `weighted_of_certified`,
  `exists_of_certified`, `hwr_of_small_member`, `FranklG.transfer`, `union_closed_weighted`,
  `union_closed_freq`, `hereditary_golden`, `union_closed_freq_any`, `theorem_B`,
  `theorem_B_optimal`, `ext_of_attained`, `cube_extension`, `symmetric_power`, and my
  `frankl_iff_fcVerbatim` and `frankl_iff_func_half`.
* `python3 -I scripts/lean_forbidden.py lean`: no output, exit 0.
* **Extra scan** (the forbidden-token script does not look for these): `set_option`, `macro`,
  `syntax`, `elab`, `notation`, `attribute`, `instance`, `@[…]`, `csimp`, `run_cmd`, `#eval`,
  `ofReduceBool`, `skipKernelTC` in every Frankl, EntIneq, Sharp1, Audit, Referee and Sanity file. The
  only hits are `set_option linter.unusedSectionVars false` (FranklLP.lean:22), `set_option pp.explicit
  true in` (Referee1, printing only) and kernel `decide` in concrete examples. Nothing affects checking.
  * Doc nit: VERIFICATION.md says FranklF and FranklOpt also have `set_option` lines. They no longer
    do.

### 2.2 Definitions, unfolded and compared with the claims

* **`UnionClosed`**: `∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F`. Correct.
* **`Frankl`**: β : Type, nontriviality "∃ A ∈ F, A.Nonempty", conclusion `|F| ≤ 2|F_x|` in ℕ, no
  truncated subtraction. An x outside ⋃F gives `|F| ≤ 0`, which is false, so x lies in the ground set
  automatically. The empty family and {∅} are excluded by the nontriviality hypothesis. Correct.
* **MWF / MWFR / WR**: ω monotone and nonnegative only on F, which makes these stronger than requiring
  it globally. Positive on a nonempty member. Correct. The polymath wiki (Wayback snapshot of
  2025-08-25, fetched and read today) states weighted FUNC with exactly f ≥ 0 and f(A) ≤ f(B) for
  A ⊆ B. Unlike the Lean versions, it has no nontriviality clause, so the wiki's literal form is false
  for {∅}.
* **HW / HWR**: `∃ w, (∀ x, 0 ≤ w x) ∧ Σ_{⋃F} w = 1 ∧ ∀ up-set V ⊆ F, 0 ≤ Σ_V (2w(A) − 1)`.
  Quantifier order is ∀F ∃w ∀V, which is the hereditary content. Up-sets are taken relative to F.
  Values of w off ⋃F are irrelevant, since every A ⊆ ⋃F. Correct.
* **`IsKernel` / `KF`**: K ≥ 0 on F × F; `K A B ≠ 0 → A ⊆ B`; rows sum to 1 over F; column sums
  ≤ 2w(B). ℚ-valued. Correct for the rational form.
* **`Certified`**: the ADDENDA definition, word for word. I did not compare it with Poonen's paper line
  by line (not fetched).
* **`FUNC c`, `WR c`, `Ext m b`**: as in the paper. `Review2.frankl_iff_func_half` proves
  `Frankl ↔ FUNC (1/2)` and `mwfr_iff_wr_half` proves `MWFR ↔ WR (1/2)`. So the two families of
  definitions (FranklA and FranklOpt) agree.
* **`FranklG.E`, `W`, `ent`, `marg`, `unionLaw`**: correct on distributions (`eta` is junk only
  outside [0, 1], and is never used there). `Review2.W_of_WR` checks that `WR c` specializes to
  `FranklG.W α c`.
* **formal-conjectures.** I fetched `FormalConjectures/Wikipedia/UnionClosed.lean` (main, today). The
  statement is `[Nonempty n] (h : A ≠ {∅}) (h : IsUnionClosed A) : ∃ i : n, (1/2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x}`,
  with `variable {n : Type*} [DecidableEq n] {A}` and `abbrev IsUnionClosed := ∀ᵉ (X ∈ A) (Y ∈ A), X ∪ Y ∈ A`.
  `Review2.FCVerbatim` copies it with its binder order and notation, and `fcVerbatim_iff` /
  `frankl_iff_fcVerbatim` compile. So `frankl_iff_formalConjectures` is faithful to the current text.
  The equivalence is against a copy, not an import, so it can drift if formal-conjectures changes.

### 2.3 Headline theorems: no hidden hypotheses, no vacuity

* `frankl_iff_*`: biconditionals between unconditional definitions. There are no extra hypotheses to
  hide. The sides are not trivially true or false: Sanity and Referee2 instantiate both.
* `theorem_B`: the hypotheses are exactly as the documents say. They are satisfiable at c = 1/2 if FC
  holds (`AuditV.frankl_imp_mwfr_via_B`). Otherwise satisfiability is the open attainment question, and
  every document says so.
  * The docstring of `theorem_B_optimal` says the weighted and unweighted statements "hold for exactly
    the same constants c′ ≤ c". The theorem only proves `WR c ∧ (WR c′ → c′ ≤ c)`. Downward
    monotonicity is true but not stated; `Review2.WR_mono` proves it in 3 lines. Nit.
* `union_closed_weighted`: needs `Fintype α`, α : Type. `union_closed_freq_any` removes both
  restrictions for the unweighted form only.
* `exists_of_certified` gives `x ∈ X`. The paper's Corollary 7.3 promises an x with `c(x) > 0`, which
  is a stronger conclusion than the Lean proves. Nit: add `0 < c x` to the Lean statement (easy from
  the sum), or weaken the paper.
* `symmetric_power` (internal) requires G to be permutation-invariant on *all* tuples, not just on Fᵏ⁺¹.
  This hypothesis is stronger than the paper's but is discharged for the G that is used. Harmless.
* `kernel_iff_hereditary` needs w ≥ 0 only on ⋃F and works for any F (not necessarily union-closed),
  as in Prop. HK.

### 2.4 Statement scope, by universe and type

| theorem | ground type |
|---|---|
| `Frankl`, `MWF*`, `HW*`, `KF`, `FUNC`, `WR` | `Type` (universe 0) |
| `frankl_iff_formalConjectures`, `union_closed_freq_any` | any universe |
| `union_closed_weighted`, `hereditary_golden`, `FranklG.*` | `Type` with `Fintype` |

The documents state these restrictions accurately. They lose no mathematical generality, because only
the finite set ⋃F matters.

### 2.5 What I did not re-run

* `leanchecker` or `nanoda` replay. I relied on the kernel check performed when the `.olean` files were
  built. The build was a cache replay, so this review adds no fresh kernel check of the library modules.
  My `Review2.lean` was elaborated fresh.
* A from-scratch recompile.

---

## 3. Findings, with severity and fixes

| id | severity | where | finding | fix |
|---|---|---|---|---|
| F1 | **medium** | ADDENDA §1 C2; VERIFICATION.md table row "Corollary C2" | Asserts that the Yu, Cambie, Liu, Jiang and Costa–Sadhu constants transfer, conditional only on the 2026 computer-assisted proofs. This is unverified (§1.5): Jiang's global coupling is family-dependent, and Liu's improvement partly rests on numerically verified hypotheses. | Reword as conditional on each inequality being proved in E(c) form; list Liu's numerical hypotheses as an extra condition. Optionally weaken Theorem C's hypothesis to monotone-density laws. |
| F2 | **medium** | `.github/workflows/ci.yml`, `lean/lakefile.toml` | The step "Build every library" runs `lake build`, which builds only `defaultTargets`. FranklLP, FranklDual, FranklKernel, FranklStatement, FranklLocal, FranklC1, FranklOpt (and Liu, LiuHead, Graffiti343, Kazazi) are not default targets. `check_lean_hygiene.sh` then runs `lake env lean` on every file containing `#print axioms`, including `AuditV.lean`, which imports the non-built modules. On a fresh runner that step should fail with missing `.olean` files, and the newer modules are never compiled in CI. This is from reading the files; I could not run CI. | Add all libraries to `defaultTargets`, or make the CI step `lake build` with every library name. |
| F3 | **medium** (publication blocker) | git | The paper, `VERIFICATION.md`, `checks/`, `AuditV.lean` and seven Lean modules (FranklLP, FranklDual, FranklKernel, FranklStatement, FranklLocal, FranklC1, FranklOpt) are untracked, and the lakefile change is uncommitted. The paper cites `[Repo]` for files that are not in the public repository. | Commit them together before circulating the paper. |
| F4 | medium | paper bibliography | See §6: the AHS title is wrong; five entries have no title; venues are missing; Frankl's 1979 attribution has no reference. | As listed in §6. |
| F5 | low | PROOF.md Cons. 4, paper §8, README, VERIFICATION addendum | The ≤ 6-point evidence is called "floating-point, evidence not proof", but it can be certified exactly (§1.7). The zero-margin "exactly" claim is numerical, and on 6 points it covers only families with all members of size ≥ 3. | Adopt the exact check (this directory) and reword the zero-margin sentence. |
| F6 | low | VERIFICATION.md | Internally stale: Finding 2, the table row for Consequence 4, and "Still not formalized" item 6 say the scripts are absent or not re-run, which the file's own addendum contradicts. The `set_option` list is out of date. | Edit the body, not only the addendum. |
| F7 | low | notes/README.md | "[Tracking issue #530]" links to 1337isnot1337/solved-conjectures#530. That is a general Frankl tracking issue about an audit of Demontis's claimed proof. Neither it nor its comments (read today) mention weighted FUNC or this work. | Remove the link or describe it accurately. |
| F8 | low | PROOF.md status line | "a retry is scheduled for 2026-11-28" (today). This will go stale. | Date it, or update after the retry. |
| F9 | nit | paper §2 after Def. 2.1 | "excludes only ω ≡ 0 and weights supported on {∅}". For a monotone weight on a nontrivial F, ω(∅) > 0 forces ω > 0 everywhere, so the second case is empty. | "excludes only ω ≡ 0". |
| F10 | nit | paper Cor. 7.3 vs `exists_of_certified` | The paper promises x with c(x) > 0; Lean gives x ∈ X. | Strengthen the Lean statement or weaken the text. |
| F11 | nit | paper Remark 4.8 | "*the* weighted form equivalent to FC" | "a weighted form". |
| F12 | nit | paper §9 | "The proofs written in this paper follow the formal ones step by step". They differ in the windows, the case split, ρ², and the choice of q (the paper says so two sentences earlier). | "follow the formal ones closely". |
| F13 | nit | paper §1 | "Their arguments use an inequality … due to Boppana [Bop23]". Boppana's own abstract says he used the inequality in the 1980s, and arXiv:2301.09664 (2023) is a new proof. I did not check that all four 2022 papers use it. | "an inequality of Boppana (1980s; new proof in [Bop23]), used by Alweiss–Huang–Sellke". Check the CL, Sawin and Pebody usage before keeping "their arguments". |
| F14 | nit | ADDENDA §5 | AEL described as covering one orbit in an abelian group; the abstract says cyclic translates. | Reword. |
| F15 | nit | `theorem_B_optimal` docstring | Claims more than the statement (§2.3). | Add `WR_mono`, or trim the docstring. |
| F16 | nit | README | "B. S. Ho … `generalized_boppana`, real k > 1". The arXiv abstract confirms real k > 1 and a Lean 4 formalization; the declaration name was not checked. | None needed beyond care. |

No finding affects the truth of a formal theorem.

---

## 4. Gap list: claimed but not formalized, or formalized only in a weaker form

| # | claim (source) | status | what it would need |
|---|---|---|---|
| G1 | **Poonen's theorem** (FC-family ⇒ certificate), used for "weighted FUNC holds for every family containing an FC-family" (ADDENDA §3, paper §7) | **Not formalized: confirmed.** Only "certified configuration ⇒ …" is proved. The converse direction (certificate ⇒ FC-family) is essentially `exists_of_certified` with ω ≡ 1. | (1) A Lean definition of FC-family: 𝔅 on X such that every union-closed F ⊇ 𝔅, on any ground type, has x ∈ X with \|F\| ≤ 2\|F_x\|. (2) The hard direction: Ville/Farkas over the finite set of 𝔅-closed union-closed 𝒢 ⊆ 2^X (`LPF.ville_finset` already exists), giving either a certificate c or a nonnegative rational combination of such 𝒢 with Σ_x c_x-imbalance < 0 for every c. Then Poonen's construction realizes such a combination as the fibres of one union-closed F ⊇ 𝔅 over a fresh ground set, with no abundant element of X; this needs counting lemmas like those of `cube_extension`. (3) Clearing denominators. (4) A word-for-word comparison of `Certified` with Poonen's 1992 Theorem 1 (not done by anyone so far). Rough size: several hundred lines. |
| G2 | **Corollary C2** (conditional constants up to 0.38288525) | **Not formalized: confirmed.** Also not established on paper (F1). | First, mathematics: read Yu, Cambie, Liu, Jiang and Costa–Sadhu and decide, theorem by theorem, whether the entropy inequality is proved for an arbitrary law (or a monotone-density law on a union-closed support) with marginals < c. List Liu's numerically verified hypotheses. Then Lean: a statement `FranklG.E α c₀` for the chosen c₀, with Sawin-type mixtures of the independent and max-entropy couplings or conditionally IID couplings, the binary-entropy kernel bounds, and certified numerics (interval arithmetic) for the computer-assisted constants. `FranklG.transfer` then finishes in one line. Check whether nuki019's Lean proof (Lean 4.36) contains its key lemma in E-form; porting it to 4.35 would be the shortest route. |
| G3 | PROOF.md Consequence 1 / paper Remark 4.7 (explicit counterexample transfer with explicit q, k) | only the contrapositive (`frankl_imp_mwf`) | Export the construction from `mwf_pos` as a definition, with a theorem bounding k via `contract`. |
| G4 | "W_F(1/2) ⇒ FC for F and its up-sets"; "a mean above min forces monotonicity" | not formalized (both short) | About 10 lines each. |
| G5 | Kernel form with **real** w, K (paper Def. 2.1(iv) is real-valued) | only ℚ. The ℚ ⇒ ℝ direction is trivial. **ℝ-K ⇒ FC is not derivable from the existing Lean**, because `hereditary_of_kernel` is ℚ-only and `hw_iff_hwr` does not apply to K. VERIFICATION's "follows through `hw_iff_hwr`" is too quick. | A real-valued copy of `hereditary_of_kernel` (the easy direction, about 20 lines) and `frankl_iff_kfr`. |
| G6 | Weighted (3−√5)/2 for arbitrary ground types | `Fintype`, `Type` only | Transport ω along `encode` as in `union_closed_freq_any` (about 40 lines). |
| G7 | PROOF.md Lemma 3 (equidistribution version) | not formalized and not used | Nothing; mark it historical. |
| G8 | n ≤ 6 HW evidence | Python only (now exact, §1.7) | Optional: a Lean `decide` check is impractical at 430k classes. A certificate file of (family, w), checked by a small verified checker, is possible. |
| G9 | ADDENDA §4 rows n = 7, 8 and the transitive and orbit searches; §5 matching observation | scripts absent; not reproducible | Add the scripts and logs, or drop the rows. |
| G10 | `exists_of_certified` with `c(x) > 0` | weaker form (F10) | One extra conjunct. |
| G11 | Theorem B phrased with c* = inf (paper's "Equivalently") | stated through hypotheses, not with an inf definition | Optional: define c* as an `sInf` and prove the reformulation. |

---

## 5. Originality

Sources consulted in this review:

* **Fetched by me:** the arXiv API (metadata and abstracts of all cited arXiv IDs, and keyword searches
  `abs:"weighted FUNC"`, `abs:"union-closed" AND monotone AND weight`, `… AND equivalent AND weighted`,
  `… AND "up-set"`); the zbMATH open API ("union-closed monotone", "Frankl conjecture weight",
  "union-closed sets conjecture weighted"); the Polymath wiki Wayback snapshot of 2025-08-25 (read);
  Crossref; the AFP entry page; GitHub (formal-conjectures file, nuki019 repository metadata,
  solved-conjectures #530).
* **Fetched by a delegated agent:** the FUNC4 page with Fritz's comment; the full texts of Sawin, Yu,
  Gilmer, AHS, Chase–Lovett, Pebody, Cambie and Liu (keyword searches); the nuki019 contents; the
  boonsuan repository listing.
* **Not reached:** Google Scholar, Poonen 1992 full text.

No personal data was sent.

| result | verdict | evidence |
|---|---|---|
| Statement of weighted FUNC (monotone weights) | **confirmed known** | Gowers, FUNC4, 22 Feb 2016; Polymath wiki §5.1.3 (snapshot read: "f(A) ≥ 0 … f(A) ≤ f(B) whenever A ⊆ B") |
| weighted FUNC ⇒ FUNC | confirmed known (trivial) | same |
| **FUNC ⇒ weighted FUNC** (Fritz's question) | **no prior art found** | Fritz, FUNC4 comment-155439, 18 Mar 2016, verified verbatim: "While I still don't know whether weighted FUNC follows from FUNC, there now is a proof that weighted FUNC with every weight a power of 2 follows from Poonen's strong FUNC, i.e. …". Wiki "Relationships": only injection-to-superset ⇒ uniform weighted FUNC ⇒ weighted FUNC, and uniform weighted FUNC ⇒ injection-to-larger. Nothing in arXiv or zbMATH searches, Bruhn–Schaudt, Zargar, Gendler or Wang. Bounded search; Scholar not reached. |
| Power-of-2 case from plain FC (Lemma 1) | partly anticipated | Fritz derived it from Poonen's *strong* FUNC; the normalization min g = 0 that gets it from plain FUNC was not found |
| MWF ⇔ HW per family (LP dual form) | no prior art found; routine | the LP itself is in FUNC4; the dual "probability vector on elements, every up-set" form was not found stated |
| HW ⇔ K (kernel) | no prior art found; routine (Strassen/Gale/Hall) | — |
| Theorem B (attained optimum transfers) | no prior art found (minimal search) | no search hit discusses attainment of c* |
| Theorem C / weighted (3−√5)/2 (C1) | no prior art found; folklore-level corollary | Sawin Thm 2 is for arbitrary laws (verified). No paper in the list states a weighted-family version (keyword search of the full texts by the agent). |
| Unweighted (3−√5)/2 | **confirmed known** | AHS (arXiv:2211.11731; EJC 31(3) 2024 P3.35), Chase–Lovett, Sawin, Pebody, Nov 2022 |
| Lean formalization of unweighted family-level bounds | **others exist (claims)** | nuki019/union-closed-03830: created 2026-11-26T10:33:14Z (GitHub API), description "Formally verified 0.3830 lower bound … (Lean 4.36.0 + Mathlib)"; README claims `baseline_uc_2610_02295` (0.38288525) and `target_uc_03830`. Not audited. The 0.3830 claim exceeds every published bound and should be treated as unverified. Its "weighted" lemma (`weighted_unionClosed_fiber_le`) is an internal fibre inequality, not a weighted-family theorem. Its creation precedes this repository's first union-closed commit (ca64beb, 2026-11-27T01:45:32−03:00 = 04:45 UTC) by about 18 h, as VERIFICATION.md says. |
| Boppana's inequality in Lean | **confirmed known** | B. S. Ho, arXiv:2601.19327 (27 Jan 2026), abstract: "holds for real k > 1 … We also formalize our proof in Lean 4"; github.com/boonsuan/entropy-inequality exists (created 2026-01-27, contains `entropy.lean`) |
| Weighted Lean bound of any kind | no prior art found | formal-conjectures has only unweighted statements (verified file); AFP has only the AEL case (verified page, 20 Jan 2025) |
| Local certificates, unweighted; sizes 1 and 2 | confirmed known (classical) | Poonen 1992; Bruhn–Schaudt survey |
| Local certificates transfer to monotone weights | no prior art found | — |
| Block power sets have hereditary margin 0 | not searched; elementary | — |
| HW on ≤ 6 points | no prior art found; minor | FC itself is known for \|U\| ≤ 12 and \|F\| ≤ 50 |
| Min-type weighted conjecture is false | confirmed known (external) | Wang, arXiv:2609.25101 (abstract: w(∅) = 0, w(A∪B) ≥ min) |

---

## 6. Paper (`papers/frankl/weighted-union-closed.tex`)

**Mathematics.** No errors found (§1). Overclaims and nits: F9, F10, F11, F12, F13.

**Abstract.** It says the kernel form is formalized. Only the rational kernel is (G5).

**Bibliography**, checked one by one:

| key | status | correction |
|---|---|---|
| AEL20 | title correct ("A note on transitive union-closed families") | add *Electron. J. Combin.* **28**(2) (2021), P2.3, doi:10.37236/9956 |
| AHS22 | **title wrong** | "Improved lower bound for Frankl's union-closed sets conjecture"; *Electron. J. Combin.* **31**(3) (2024), P3.35, doi:10.37236/12232 |
| Bop23 | correct ("A useful inequality for the binary entropy function") | see F13 on attribution |
| BS15 | correct (Graphs Combin. 31 (2015) 2043–2074) | doi:10.1007/s00373-014-1515-0 |
| Cam22 | no title | "Better bounds for the union-closed sets conjecture using the entropy approach" |
| Cam23 | correct | — |
| CL22 | correct ("Approximate union closed conjecture") | — |
| CS26 | no title, no first names | S. Costa and A. Sadhu, "Beyond Liu's 0.382709 threshold for the union-closed sets conjecture" |
| FormalConj | correct (file `FormalConjectures/Wikipedia/UnionClosed.lean`) | add the path |
| Fri16 | verified (comment-155439, 18 Mar 2016) | — |
| Gen25 | correct | — |
| Gil22 | correct; **0.01 confirmed** by the abstract | — |
| Gow16a/c/d | URLs consistent with dates | — |
| Ho26 | correct | — |
| Jia26 | no title, no first name | Y. Jiang, "Entropy bounds and global couplings for union-closed families" |
| AFP | verified (20 January 2025) | — |
| Liu23 | no title | J. Liu, "Improving the lower bound for the union-closed sets conjecture via conditionally IID coupling"; CISS 2024, doi:10.1109/CISS59072.2024.10480167 |
| MZV12 | correct | — |
| Nuki | verified existence and date | — |
| Peb22 | correct | — |
| PolyWiki | verified (snapshot read) | — |
| Poo92 | verified via Crossref (JCTA 59 (1992) 253–268) | doi:10.1016/0097-3165(92)90068-6 |
| Repo | origin is `github.com/Estereg/math-results` | the cited files are uncommitted (F3) |
| Saw22 | correct | — |
| Wan26 | correct | Y. Wang |
| Yu22 | no title | L. Yu, "Dimension-free bounds for the union-closed sets conjecture", *Entropy* **25**(5) (2023), 767, doi:10.3390/e25050767 |
| Zar23 | correct | — |
| missing | the 1979 attribution has no source | Bruhn–Schaudt give 1979 (Frankl); the first printed statement is usually credited to D. Duffus in I. Rival (ed.), *Graphs and Order*, NATO ASI Ser. C 147, Reidel, 1985 (attribution from the fetch agent; check before citing). Ville 1938 was **not** verified (Crossref did not find it); if the paper cites Ville, verify the reference first. |

**Points checked as asked.** The Aaronson–Ellis–Leader title is correct. Gilmer's 0.01 is correct. The
1979 date is correct per the survey, but the paper gives no source for it.

---

## 7. Mathlib candidates

| lemma | file | assessment |
|---|---|---|
| `LPF.ville_finset` (Ville's theorem of the alternative over a linearly ordered field, by Fourier–Motzkin) | FranklLP.lean | **best candidate.** Mathlib v4.35 has Farkas only for proper cones in locally convex real spaces (`ProperCone.hyperplane_separation`, Analysis/Convex/Cone/Dual.lean); `grep` finds no finite-dimensional ordered-field version. Before submitting, check current Mathlib master and the pending linear-programming duality work (M. Dvořák) to avoid duplication. Needs restating with `Matrix`/`Fin`-indexed data and Mathlib naming. |
| finite Strassen / supply–demand theorem (`kernel_iff_hereditary`, via Hall) | FranklKernel.lean | **good candidate** after generalization: for a finite preorder and two nonnegative measures μ, ν, a kernel transporting μ upward into ν exists iff μ(V) ≤ ν(V) for every up-set V. The current statement is specialized to set families and ℚ. |
| Boppana's inequality `φ·x·h(x) ≤ h(x²)` (`Sharp1.one_var_sharp`) | Sharp1.lean | **good candidate**, restated with Mathlib's `Real.binEntropy` (Analysis/SpecialFunctions/BinaryEntropy.lean) instead of the package's `FranklG.bin`/`eta`. Ho's generalization exists in Lean outside Mathlib; coordinate with it. |
| finite Gibbs inequality (`FranklG.gibbs`, `eta_add_mul_log_le`) | FranklG.lean | possible, using `Real.negMulLog`. Check for overlap with Mathlib's `InformationTheory` KL-divergence material first. |
| layer cake for monotone functions on a finite poset (`layer_cake_real`) | FranklDual.lean | niche; maybe as a `Finset` lemma next to `IsUpperSet`. |
| transport of set families along an injective-on map (`transport_*`, `encode`) | FranklStatement.lean | small API, borderline. |
| the (3−√5)/2 theorem itself | FranklK, FranklC1 | more suited to **formal-conjectures** than Mathlib: it has `union_closed.variants.yu` (0.38234) as a `sorry`; a solved `(3 − √5)/2` variant with this proof would fit their "research solved" category. |

---

## 8. Reproduction

```sh
cd lean
export PATH=$HOME/.elan/bin:$PATH
P='flock /tmp/mr-lake.lock systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0'
$P lake build FranklA FranklB FranklC FranklD FranklE FranklF FranklG FranklH EntIneq FranklI FranklJ Sharp1 FranklK \
  FranklLP FranklDual FranklKernel FranklStatement FranklLocal FranklC1 FranklOpt
for f in Audit AuditG AuditI AuditK AuditV Referee1 Referee2 Sanity; do $P lake env lean $f.lean; done
$P lake env lean ../frankl-lean/review-2/Review2.lean
python3 -I ../scripts/lean_forbidden.py .

# exact HW check (needs numpy, scipy; my runs used a venv)
g++ -O2 -o enum ../frankl-lean/checks/enum.cpp && g++ -O2 -o enum_min ../frankl-lean/checks/enum_min.cpp
./enum 5 > fam5.bin && ./enum_min 6 3 > fam6_min3.bin
python canon_reps.py fam5.bin 5 fam5_reps.bin
python exact_hw.py fam5_reps.bin 5 0 1
for p in 0 1 2 3 4 5; do python exact_hw.py fam6_min3.bin 6 $p 6; done
python test_mincut.py fam4.bin      # after ./enum 4 > fam4.bin
```

Run the Python scripts from this directory: they import `exact_hw`, so do not use `-I`.
