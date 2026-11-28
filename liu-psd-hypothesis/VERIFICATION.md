# Verification: proof of Liu's positive-semidefiniteness hypothesis

Date: 2026-11-27. Object: `REPORT.md`, Part A (Theorems 1 and 2 and the Corollary), which claims a proof of the positive-semidefiniteness (PSD) hypothesis in J. Liu, *Improving the Lower Bound for the Union-closed Sets Conjecture via Conditionally IID Coupling*, arXiv:2306.08824v1, Section V-A.

> **Use of AI and review status (note added 2026-11-28).** This verification report was produced by an AI system (a Claude model, Anthropic), directed by the repository owner, like everything in this folder. The work has been reviewed only by AI referee agents (`referee/`, `review-2/`). No human mathematician has checked it, and it has not been peer reviewed. See [`README.md`](README.md).

> **Note added 2026-11-28: prior work on Section 5(a) and Section 10.** A literature audit ([`review-lit/REVIEW.md`](review-lit/REVIEW.md)) found an anonymous, unrefereed Zenodo note of 2026-08-14, [doi:10.5281/zenodo.21938497](https://doi.org/10.5281/zenodo.21938497) (source: github.com/ipitchford/frankl-concavity-obstruction), that this report does not cite.
>
> - **Section 5(a).** The note's Thm 2.2 was the first public account of the gap in the proof of Liu's Theorem 12. It covers p(x) = 1 − x and every 0 < l ≤ 1, with a different direction from ours. Section 5(a) confirms the gap independently. It is not the first account.
> - **Section 10.** The note's Thm 3.3 gives the repair for general laws, conditional on a PSD statement that it proves only for l² ≤ 123/500. With Theorem A, it holds at l = 1. What Section 10 adds is the Lean proof of the finitely supported version (`repair`) and the necessity of the hypothesis `∃ a ∈ A, a ≤ c` in that version (`not_repairAsPrinted`). The note's general statement does not need that hypothesis.
> - **Section 3.** The note's Thm 4.1 is the closest partial result to Theorem A: a coercive bound for l² ≤ 123/500, after the same first step of dropping the Gram terms. It does not cover l = 1. No earlier proof at l = 1 was found.

## Verdict

1. **The PSD hypothesis is true. It is now proved in Lean 4 + Mathlib with no `sorry`, no `native_decide` and no added axioms.** `Liu.psd_hypothesis : Liu.PSDHypothesis` depends only on `propext`, `Classical.choice` and `Quot.sound`. The Lean statement `Liu.PSDHypothesis` covers finitely supported signed measures (details in Section 4). **Since 2026-11-28 the statement for arbitrary finite signed Borel measures on `[0,1]` is also proved in Lean:** `Liu.psd_hypothesis_measure : Liu.PSDHypothesisMeasure`, with the same three axioms (Section 7). **Also since 2026-11-28, REPORT.md's Theorem 1 (the paper's Theorem A) is proved in Lean in full for finite signed Borel measures:** the coercivity constant 49/100, strict positivity, and the exact zero set (Section 8). **REPORT.md's Theorem 2 (every finite section of Liu's `[O_mn]_{m,n≥3}` is positive definite, printed as Theorem C in the paper) and the paper's divergence proposition are also proved in Lean,** with `O_mn` defined as the Taylor coefficients of the integrand of (78) and `t₀` as the real root of `t³ − t² + t + 1` (Section 9).
2. **REPORT.md, Part A, is correct.** It proves a stronger statement than Liu's: only `∫x dμ = ∫x² dμ = 0` is needed, and it gives a coercivity constant 49/100. I found no mathematical error in Theorems 1 and 2 or in the Corollary. The inaccuracies are in remarks only (Section 2.3). They are the ones the earlier referee found, and I re-confirmed each one independently.
3. **The Lean proof does not copy REPORT.md's analytic step.** REPORT.md bounds the Taylor coefficients by a two-variable Cauchy estimate. The Lean proof replaces this with an elementary weighted-ℓ² contraction for a one-variable recursion, and it uses a different gluing argument. This independently confirms the mathematics.
4. **Two problems in Liu's own paper are confirmed (Section 5).**
   - **(a) Theorem 12's proof has a real gap.** Even with the PSD hypothesis proved, the step "Lemma 11 ⇒ the objective is concave on the constraint set of Theorem 12" is false when `0 < q < 1`. So the reduction to the 9-dimensional problem used for Theorem 13 is not established as written.
   - **(b) Liu's formula (80) gives the coefficients of the wrong function.** It gives the coefficients of `log(1 − xy x̄ȳ)`, not of `log(1 − I)`.
5. **Prior art:** I found no earlier proof of the hypothesis (Section 3).
6. **Numerical anomaly, resolved.** One adversarial run first reported `min L/R ≈ 0.179`, which is below 0.49. This was a 0/0 artifact: the reported eigenvector has all moments ≈ 10⁻²⁰⁰, and the "eigenvalue" came from inverting an ill-conditioned matrix. Redone with whitening and closed-form `R`, the value is 1.0002. No counterexample exists in any test.

---

## 1. The exact statement

### 1.1 Liu's text (verbatim, from the arXiv source `main.tex` of 2306.08824v1; PDF equation numbers)

Example 5: "let f() be a measurable function on [0,1] satisfying 0 ≤ f(s̄) ≤ s∧s̄. […] Then Π_{s,t}(0,0) = s̄t̄ + f(s̄)f(t̄)."

Lemma 11: "Fix p(·) a polynomial satisfying p(1)=0. Consider Π in Example 5, with f(x)=lxp(x). For sufficiently small l>0, the following holds: For any c,d∈[0,1], the map μ ↦ ∫ h(Π_{s,r}(0,0))μ(ds)μ(dt) restricted to the set of probability measures satisfying E_μ(S)=c; (48) E_μ[f(S̄)]=d, (49) is concave." Its proof restates the goal as "showing −∫h(I)μ(dx)μ(dy) ≥ 0 for measures μ on [0,1] satisfying ∫dμ=0, ∫xμ(dx)=0 and ∫f(x)μ(dx)=0" (with `x = s̄`).

Section V: "we focus on a basic instance of Example 5, f(x)=xx̄".

Section V-A (the hypothesis): "Theorem 12 is based on Lemma 11, which states that the quadratic form μ ↦ −∫h(Π_{s,r}(0,0))μ(ds)μ(dt) is positive semidefinite in the codimension-2 subspace specified by (48)-(49), if f(x)=lxp(x), l is sufficiently small, and p is a polynomial with p(1)=0. For l=1, we verify the positive semidefiniteness of this quadratic form by numerically computing the eigenvalues of the matrix [−h(Π_{s,r}(0,0))]_{s,t∈G} on the codimension-2 subspace, where G is a grid on [0,1] with separation 0.0004. […] The min eigenvalue is −2.3685×10⁻¹⁴". It continues: "Now if the integrand in (78) can be expanded as Σ O_mn x^m y^n then the required condition is that [O_mn]_{m,n≥3} is a positive semidefinite matrix. […] We numerically verified that [O]_{2≤m,n≤L} is positive semidefinite for L=29. For L≥30 […] up to L=90".

Section V-B: "Under the positive semidefiniteness hypothesis (Section V-A), it is sufficient to consider distribution of the form (74)-(75)." Theorem 13: "Under the positive-semidefiniteness hypothesis in Section V-A and the hypothesis of the global minimizer structure in Section V-B, the constant in the union-closed sets conjecture can be improved to c′ in (93)."

### 1.2 What the hypothesis is

- **Kernel:** `f(x) = x(1−x)`, which is Lemma 11's `f = l·x·p(x)` with `l = 1` and `p(x) = 1 − x`. With `x = s̄`, `Π_{s,t}(0,0) = I(x,y) = xy(1 + x̄ȳ)`.
- **Role of `l = 1`:** Lemma 11 is proved by Liu only for "sufficiently small l". The numerics of Section V use `l = 1`, which is outside what Liu proves. The hypothesis is the single case `l = 1`, `p = 1 − x`.
- **Assertion:** `−∫∫ h(Π_{s,t}(0,0)) μ(ds)μ(dt) ≥ 0` for every signed measure `μ` on `[0,1]` with `∫dμ = 0`, `∫s dμ = 0` and `∫f(s̄) dμ = 0`. These are the differences of probability measures satisfying (48)–(49), so the assertion is equivalent to Lemma 11's concavity at `l = 1`. In the `x` coordinate the constraints read `M₀ = M₁ = M₂ = 0`, where `M_k = ∫x^k dμ`.
- **Use in Theorem 13:** the chain is hypothesis ⇒ Lemma 11 at `l = 1` ⇒ Theorem 12 at `l = 1` (reduction to (74)–(75)) ⇒ the 9-dimensional problem (81)–(82) of Section V-B ⇒ Theorem 13, together with the global-minimizer hypothesis.
- **The matrix form `[O_mn]_{m,n≥3}` is not an equivalent statement.** Liu's monomial series does not converge on all of `[0,1]²`. For example, the diagonal coefficient of `G(I)` is about 1.5·10¹⁷ at `n = 40`, as the earlier referee showed. So PSD of `[O]` does not, by itself, imply the measure statement. The measure statement is the hypothesis.

### 1.3 What REPORT.md proves

- **Theorem 1** covers every finite signed Borel measure with `M₁ = M₂ = 0`. It proves `−∫∫h(I)dμdμ ≥ (49/100) Σ_{k≥3} M_k²/(k(k−1))`, with strict positivity when also `M₀ = 0` and `μ ≠ 0`.
  - This is **stronger** than the hypothesis: a weaker constraint set, a quantitative bound and strictness.
  - The Corollary turns it into Lemma 11 at `l = 1` with strict concavity. That is exactly Liu's statement.
- **Theorem 2** says every finite section of `[O_mn]_{m,n≥3}` is positive definite. This is a separate statement about Liu's matrix, not the hypothesis (see 1.2).
- No mismatch with Liu's statement. The one caveat: REPORT.md calls the matrix condition "a sufficient form", which it is not (Section 2.3, item 2).

### 1.4 Our formal version (Lean, `lean/Liu/Defs.lean`)

```lean
def h (t : ℝ) : ℝ := -t * log t - (1 - t) * log (1 - t)          -- log 0 = 0 in Mathlib
def f (x : ℝ) : ℝ := x * (1 - x)                                  -- l = 1, p(x) = 1 - x
def Pi00 (s t : ℝ) : ℝ := (1 - s) * (1 - t) + f (1 - s) * f (1 - t)   -- Example 5
def negForm {ι} [Fintype ι] (s c : ι → ℝ) : ℝ := -∑ i, ∑ j, c i * c j * h (Pi00 (s i) (s j))
def IsTangent {ι} [Fintype ι] (s c : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ ∑ i, c i = 0 ∧ ∑ i, c i * s i = 0 ∧ ∑ i, c i * f (1 - s i) = 0
def PSDHypothesis : Prop := ∀ (ι : Type) [Fintype ι] (s c : ι → ℝ), IsTangent s c → 0 ≤ negForm s c
```

`μ = Σ c_i δ_{s_i}` is an arbitrary finitely supported signed measure on `[0,1]`, and repeated atoms are allowed. On a grid this is exactly Liu's numerical claim. Lemma 11 at `l = 1` is formalized as concavity along segments (`lemma11_l1`). The general-measure versions, `PSDHypothesisMeasure` and `lemma11_l1_measure`, are in Section 7.

## 2. Hostile review of REPORT.md, Part A

### 2.1 Re-derivation, step by step

I re-derived every step from scratch.

| Step | Claim | Check |
|---|---|---|
| 1 | `−h(I) = I log x + I log y + f(x)f(y) + xyφ(x̄ȳ) − I + G(I)`, with `φ(q) = (1+q)log(1+q) − q` and `G(t) = (1−t)log(1−t) + t` | Correct, including the boundary `x = 0` or `y = 0` (all terms vanish with `0·log 0 = 0`). **Lean: `kernel_identity`.** |
| 1 | Under `M₁ = M₂ = 0` the first five terms integrate to 0 | Correct: `I(x,·) ∈ span{y, f(y)}` and `∫f dμ = M₁ − M₂`. `I log x` is bounded, so Fubini applies. `M₀ = 0` is not needed. **Lean: `negForm_split`.** |
| 1 | `∫∫G(I) ≥ Σ_k M_k²/(k(k−1))` (Gram term discarded) | Correct: `Σ c c I^K = Σ_l C(K,l)(Σ c x^K x̄^l)² ≥ M_K²`. **Lean: `gram_pow`, `gram_ge`** (exact `HasSum` comparison, `t = 1` included). |
| 2 | Lemma 2: `F(a,b) = φ((1−a)(1−b))` is holomorphic for `|a|,|b| < √2` | The algebra is correct (`g(0) = −1 < 0 < g(1)`, `g` convex ⇒ `g > 0` on `[1,∞)`). Not used in Lean. |
| 2 | `M = 7092/175` bounds `|F|` on the torus `r = 7/5` | Correct: `2B + (22/7)B + (1+r)²` with `B = 169/25`. Very loose; the true maximum is ≈ 7.16. Not used in Lean. |
| 3 | Closed formulas for `W_mn` | Correct: checked against two new derivations (Section 2.2, A). |
| 4 | Head `((1/2)D + W)_{2≤m,n<40}` is positive definite | Correct: independent exact LDLᵀ gives 38 positive pivots, the smallest scaled pivot 0.45325. **Lean: `head_psd`.** |
| 5 | Hilbert–Schmidt tail `ε₁² ≤ 9.06·10⁻⁵`, `ε₂² ≤ 8.5·10⁻¹⁴`; gluing to `(1/2 − ε₁)|v_H|² + (1 − ε₁ − ε₂)|v_T|² ≥ 0.49|v|²` | Correct. Needs `ε₁ ≤ 0.01`, and `√(9.06·10⁻⁵) = 0.0095`. The bounds sum over the whole infinite tail, so every truncation is covered. |
| 5 | Passage `N → ∞` | Correct: `Σ|E_mn||M_{m+1}||M_{n+1}| ≤ ‖μ‖²(Σ D_m + M Σ(5/7)^{m+n}) < ∞`. **Lean: `inf_form_nonneg`**, which works for every *bounded* moment vector. Moment vectors of measures with an atom at `x = 1` are not in ℓ², so ℓ² would be the wrong space here. |
| 5 | Strictness | Correct: `R = 0` forces `M_k = 0` for all `k ≥ 1`, so `x·μ = 0`, so `μ = cδ₀`, and `M₀ = 0` gives `μ = 0`. Not formalized. |
| Cor. | Lemma 11 at `l = 1` | Correct. **Lean: `lemma11_l1`** (finitely supported `P`, `Q`). |
| Thm 2 | `O_mn = W_{m−1,n−1} + δ_mn/(m(m−1)) + Gram_mn` for `m,n ≥ 3`; every finite section of `[O]_{m,n≥3}` is PD | The identity holds exactly for `3 ≤ m,n ≤ 30` (independent brute-force expansion of (78)). `[O]_{3≤m,n≤30}` is PD by exact LDLᵀ. The proof is correct. Not formalized. |

### 2.2 Independent computations (`verify/exact_checks.py`: standard library only, exact rationals; output in `verify/exact_checks.out`)

- **A. Three independent derivations of `W` agree for `2 ≤ m,n < 44`:**
  - (A1) the one-variable recursion used in Lean: `2t⁽ᵐ⁺¹⁾_n − t⁽ᵐ⁺¹⁾_{n−1} = t⁽ᵐ⁾_n − t⁽ᵐ⁾_{n−1}`, with `W_mn = t⁽ᵐ⁾_n/(m(m−1))`;
  - (A2) the PDE `(2−a−b+ab)F_aa = (1−b)²` used as a two-dimensional recurrence (not used by REPORT.md or the earlier referee);
  - (A3) brute-force bivariate expansion through `p = a + b − ab`.

  `W` is symmetric, and `W₂₂ = 1/16`, `W₂₃ = 1/32`, `W₃₃ = 1/96`.
- **B. Head:** 38 LDLᵀ pivots, all positive.
- **C. LiuHead matrix:** `LiuHead.B(m,n) = c_m c_n((1/2)D_m δ_mn + W_mn)` for all `2 ≤ m,n < 40`, and `LiuHead.Nmn(m,n) = 2^{m+n−1} t⁽ᵐ⁾_n`.
  - Hash `Σ(41m+n+1)B(m,n) mod 2⁶¹−1 = 1786655807363868939` in Python.
  - **Lean `#eval` in `lean/Liu/Audit.lean` gives the same value.**
- **D. Lean tail constants:**
  - `max_{m,n≤120} (t⁽ᵐ⁾_n)²ρⁿ/κ^{2(m−1)} = 2.21`, against the Lean bound `15926/225 = 70.8`;
  - `|W_mn| ≤ (9/2)κ^{m−1}(5/7)ⁿ` holds for `m,n ≤ 120`;
  - the row-sum absorption conditions hold.
- **E.** The identity of Theorem 2, plus `O₃₃ = 211/48`, `O₃₄ = −95/32`, `O₄₄ = 187/32` and `O₂₂ = 5/2`.
- **F.** Liu's (80) against the true coefficients of `log(1 − I)` (Section 5).

### 2.3 Adversarial numerics (`verify/numeric_checks.py`: mpmath at 40–200 digits; output in `verify/numeric_checks.out`)

- **Spectrum of `1 + X = D^{−1/2}(D+W)D^{−1/2}`:** sections of size 38, 78 and 158 all give min eigenvalue 0.828460352854 and max eigenvalue 1.6032.
- **Directions concentrated at large indices:** 200 random vectors on each window `[K, K+30]`, for `K = 40, 100, 200`. The Rayleigh quotient of `D+W` relative to `D` is ≥ 0.99999999999995. The tail behaves like the identity.
- **The measure form itself:** min of `L/R` on `{M₀ = M₁ = M₂ = 0}`, where `L = −ΣΣ c c h(I)` and `R = Σ_{k≥3} M_k²/(k(k−1))`, the latter in closed form `G(t) − t²/2`.

  | Node set | min L/R |
  |---|---|
  | uniform, 14 nodes | 1.026 |
  | clusters `1 − 2^{−j}` (j ≤ 11, j ≤ 15) plus atoms at 0 and 1 | 1.0002, 1.00001 |
  | cluster at 1 with spacing 10⁻⁴ | 1.00003 |
  | cluster at 0 | 1.232 |
  | cluster at 0.69 | 1.029 |
  | 40 random node sets | 1.0044 |

  - No violation. The infimum appears to be 1, approached near `x = 1`, against the claimed 0.49.
  - Min eigenvalues of `L` on the subspace are ≥ −6·10⁻²⁰⁴ at 200 digits, i.e. roundoff.
  - **The 0.179 anomaly from the Verdict:** the first version of this test reported `min L/R = 0.179` for the near-1 cluster. Its "eigenvector" has all moments ≈ 10⁻²⁰⁰ (0/0), from inverting an ill-conditioned `R`. The final script whitens `R` with a symmetric eigendecomposition and drops its null directions.
- **End-to-end check:** a measure with atoms at 0 and 1 satisfies `L = Q*(truncated) + Gram`, up to the expected `O(1/K)` truncation of `Σ D_m M_{m+1}²` (the atom at 1 makes it slowly convergent).

### 2.4 Errors found in REPORT.md

None in the theorems. The inaccuracies, all in remarks and confirmed independently:

1. "Row `m = 2` of `O` involves `log 2`" is false. The row is rational, for example `O₂₂ = 5/2`.
2. Calling `[O]_{m,n≥3}` PSD "a sufficient form" of the hypothesis is not justified. Liu's monomial series diverges on part of `[0,1]²`. Theorem 1 does not use this implication.
3. "Any `L ≥ 28` works" is true for nonnegativity but not for the constant 49/100, which needs `L = 40`.
4. REPORT.md says the Lean file `LiuHead.lean` checks "only the finite arithmetic" and that "elimination with positive pivots implies positive definiteness is used as standard linear algebra". That was true then. It is now proved in Lean (`elim_psd`).
5. REPORT.md's assessment that "Theorem 12 … is now rigorous for `f = xx̄`" is an overclaim, because of the gap in Liu's Theorem 12 (Section 5a).

## 3. Prior art (searched 2026-11-27)

> See the note of 2026-11-28 at the top: this search missed an anonymous Zenodo note with a partial PSD result (its Thm 4.1, for l² ≤ 123/500).

- **arXiv still has only v1 of Liu's paper** ([abs page](https://arxiv.org/abs/2306.08824)). The abstract says "under numerically verified hypotheses".
- **Costa–Sadhu, [arXiv:2610.02295](https://arxiv.org/abs/2610.02295)** (1 Oct 2026), *Beyond Liu's 0.382709 threshold for the union-closed sets conjecture*, with [Zenodo record 22640479](https://zenodo.org/records/22640479).
  - They prove `c_UC ≥ c_L > 0.382709087918735` (Liu's conjectured value) and `c_UC ≥ 0.3828852549667978`.
  - Their method is pointwise two-variable product inequalities ("mean-weighted product form").
  - The full HTML text, which I downloaded, contains no occurrence of "semidefinite" or "PSD". **They bypass the hypothesis and do not prove it.**
- **Jiang, [arXiv:2609.08291](https://arxiv.org/abs/2609.08291)** (*Entropy bounds and global couplings for union-closed families*) cites Liu's value as conditional.
- **Public research logs** say the hypothesis is unproved: [wustep/maths, union-closed ATTACK.md](https://github.com/wustep/maths/blob/main/problems/union-closed/ATTACK.md) and [WALKTHROUGH.md](https://github.com/wustep/maths/blob/main/problems/union-closed/WALKTHROUGH.md). [MathWorld](https://mathworld.wolfram.com/Union-ClosedSetsConjecture.html) describes Liu's bound as "conditional on two numerically verified hypotheses".
- **Cambie ([arXiv:2212.12500](https://arxiv.org/abs/2212.12500)) and Yu ([arXiv:2212.00658](https://arxiv.org/abs/2212.00658))** predate Liu and concern a different coupling; they do not imply the hypothesis.
- **Searches with no hit:**
  - four web searches for a proof of the hypothesis;
  - the arXiv listing "papers citing 2306.08824" via the earlier referee's Semantic Scholar list (14 citers, none on this hypothesis);
  - a GitHub repository search for "union-closed liu semidefinite" (0 results). GitHub code search needs authentication and was not run.

**Conclusion: the proof in REPORT.md and its Lean formalization appear to be original.** I cannot exclude an unindexed proof. **Theorem 13's numerical conclusion `c_UC ≥ c′` is already known to be true**, by Costa–Sadhu by another route. What is new is the PSD statement itself, Lemma 11 at `l = 1`, which also answers whether Liu's grid eigenvalue computation reflects a true fact.

## 4. Lean formalization

### 4.1 Files

All files are in `lean/`, library `Liu`, Lean v4.35.0, Mathlib v4.35.0, about 1440 new lines.

| File | Content |
|---|---|
| `Liu/Defs.lean` | the statement (Section 1.4) |
| `Liu/Series.lean` | `G(t) = Σ t^{k+2}/((k+2)(k+1))` on `[0,1]` (including `t = 1`); the expansion `φ((1−a)(1−b)) = α(b) − a(1−b)log(2−b) + Σ_k A_k(b) a^{k+2}` |
| `Liu/Coeff.lean` | the recursion `tc` for the coefficients of `(1−b)^{k+1}(2−b)^{−k}`; the weighted-ℓ² inequalities `‖(2−b)s‖ ≥ (2−r)‖s‖` and `‖(1−b)s‖ ≤ κ‖(2−b)s‖` (`ρ = r² = 49/25`, `κ = 12/17`), proved on finite sections by completing squares; the decay `|tc k n| ≤ 9κᵏ(5/7)ⁿ`; `HasSum` identities; `|W_{m+2,n+2}| ≤ 2κᵐ(5/7)ⁿ`. No complex analysis. |
| `Liu/HeadData.lean` | kernel-checked (`decide +kernel`, Boolean checkers): `Nmn` (root namespace, module `LiuHead`) satisfies the recurrence of `2^{m+n−1}t⁽ᵐ⁾_n` on `m ≤ 39`, `n ≤ 39` |
| `Liu/Head.lean` | `schur` (Schur complement); **`elim_psd`**: success of LiuHead's fraction-free elimination on a square symmetric integer matrix implies its quadratic form is ≥ 0 |
| `Liu/HeadPSD.lean` | `Nmn_eq_tc`; `B_eq` (LiuHead's integer matrix entries are `c_m c_n((1/2)D_m δ + W_mn)`); **`head_psd`**, from `head_pd` and `head_symm` (root namespace, module `LiuHead`) |
| `Liu/Tail.lean` | **`section_psd`**: every section `N ≥ 38` of `(D_m δ_mn + W_mn)_{m,n≥2}` is PSD (head plus row/column absorption); **`inf_form_nonneg`**: the infinite form is ≥ 0 for every bounded `v` (limit of sections) |
| `Liu/Main.lean` | `kernel_identity`, `negForm_split`, `gram_ge`, `phi_part`, `R_shift`, `psd_x`, **`negForm_nonneg`**, **`psd_hypothesis`**, `Phi_segment`, **`lemma11_l1`** |
| `Liu/Audit.lean` | `#print` and `#check` of the statement, `#print axioms`, and the head-matrix hash |
| `Liu/Measure.lean` | (added 2026-11-28) the statement and proof for finite signed Borel measures, **`psd_hypothesis_measure`**; the Jordan-decomposition form `psd_hypothesis_signed`; `negFormM_eq_prod` (product-measure form); `psdHypothesis_of_measure` (finite case as a corollary). Section 7 |
| `Liu/Lemma11Measure.lean` | (added 2026-11-28) **`lemma11_l1_measure`**: Lemma 11 at `l = 1` for finite Borel measures. Section 7 |
| `Liu/AuditMeasure.lean` | (added 2026-11-28) `#print`, `#check` and `#print axioms` for the two files above |

`LiuHead.lean` (pre-existing) is unchanged.

### 4.2 Exact `#check` and `#print axioms` output (from `verify/lean_audit.out`)

```
def Liu.PSDHypothesis : Prop :=
∀ (ι : Type) [inst : Fintype ι] (s c : ι → ℝ), IsTangent s c → 0 ≤ negForm s c
psd_hypothesis : PSDHypothesis
@negForm_nonneg : ∀ {ι : Type u_1} [inst : Fintype ι] (s c : ι → ℝ), IsTangent s c → 0 ≤ negForm s c
@lemma11_l1 : ∀ {ι : Type u_1} [inst : Fintype ι] (s p q : ι → ℝ),
  (∀ (i : ι), 0 ≤ s i ∧ s i ≤ 1) →
    ∑ i, p i = ∑ i, q i →
      ∑ i, p i * s i = ∑ i, q i * s i →
        ∑ i, p i * f (1 - s i) = ∑ i, q i * f (1 - s i) →
          ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → (1 - t) * Phi s p + t * Phi s q ≤ Phi s fun i => (1 - t) * p i + t * q i
@psd_x : ∀ {ι : Type u_1} [inst : Fintype ι] (x c : ι → ℝ),
  (∀ (i : ι), 0 ≤ x i ∧ x i ≤ 1) → mom x c 1 = 0 → mom x c 2 = 0 → 0 ≤ -∑ i, ∑ j, c i * c j * h (Ixy (x i) (x j))
@gram_ge : ∀ {ι : Type u_1} [inst : Fintype ι] (x c : ι → ℝ),
  (∀ (i : ι), 0 ≤ x i ∧ x i ≤ 1) →
    ∑' (k : ℕ), mom x c (k + 2) ^ 2 / ((↑k + 2) * (↑k + 1)) ≤ ∑ i, ∑ j, c i * c j * G (Ixy (x i) (x j))
@phi_part : ∀ {ι : Type u_1} [inst : Fintype ι] (x c : ι → ℝ),
  (∀ (i : ι), 0 ≤ x i ∧ x i ≤ 1) → mom x c 1 = 0 → mom x c 2 = 0 →
        ∑ i, ∑ j, c i * c j * (x i * x j * φ ((1 - x i) * (1 - x j))) =
          ∑' (m : ℕ), mom x c (m + 3) * ∑' (n : ℕ), Wz m n * mom x c (n + 3)
inf_form_nonneg : ∀ (v : ℕ → ℝ) (V : ℝ),
  (∀ (i : ℕ), |v i| ≤ V) → 0 ≤ ∑' (i : ℕ), Dz i * v i ^ 2 + ∑' (i : ℕ), v i * ∑' (j : ℕ), Wz i j * v j
section_psd : ∀ (N : ℕ), 38 ≤ N → ∀ (v : ℕ → ℝ),
      0 ≤ ∑ i ∈ Finset.range N, Dz i * v i ^ 2 + ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * Wz i j * v j
head_psd : ∀ (v : ℕ → ℝ),
  0 ≤ ∑ i ∈ Finset.range 38, ∑ j ∈ Finset.range 38, v i * ((if i = j then Liu.Dz i / 2 else 0) + Liu.Wz i j) * v j
elim_psd : ∀ (fuel : ℕ) (prev : ℤ) (M : List (List ℤ)) (n : ℕ),
  0 < prev → IsSq n M → IsSym n M → elim fuel prev M = true → ∀ (v : ℕ → ℝ), 0 ≤ qf n (ent M) v
B_eq : ∀ (i j : ℕ), i < 38 → j < 38 → ↑(B (i + 2) (j + 2)) = cc i * cc j * ((if i = j then Dz i / 2 else 0) + Wz i j)
Nmn_eq_tc : ∀ k ≤ 38, ∀ n ≤ 39, ↑(Nmn (k + 1) n) = 2 ^ (k + n) * tc k n
hasSum_Wfull : ∀ (m : ℕ) {b : ℝ},
  0 ≤ b → b ≤ 1 → HasSum (fun n => Wfull m n * b ^ n) ((1 - b) ^ (m + 2) / (2 - b) ^ (m + 1) / ((↑m + 2) * (↑m + 1)))
Wz_abs_le : ∀ (m n : ℕ), |Wz m n| ≤ 2 * κ ^ m * (5 / 7) ^ n
tc_abs_le : ∀ (k n : ℕ), |tc k n| ≤ 9 * κ ^ k * (5 / 7) ^ n
'Liu.psd_hypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.lemma11_l1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.head_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
'head_pd' depends on axioms: [propext, Classical.choice, Quot.sound]
'head_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
1786655807363868939
```

A grep of `lean/Liu/`, `lean/Liu.lean` and `lean/LiuHead.lean` finds no `sorry`, `admit`, `native_decide` or `axiom`.

### 4.3 How the Lean proof differs from REPORT.md

- **Coefficient decay.** REPORT.md uses a two-variable Cauchy estimate (holomorphy on the bidisc of radius √2). Lean instead uses: `(2−b)·t⁽ᵐ⁺¹⁾ = (1−b)·t⁽ᵐ⁾` as power series; on `|b| = r = 7/5`, `|1−b| ≤ κ|2−b|` with `κ = (1+r)/(2+r) = 12/17`; this inequality is proved for coefficient sequences in the weight `ρⁿ` by completing squares on finite sections. The result is `|W_mn| ≲ κᵐ(5/7)ⁿ`.
- **Gluing.** Lean uses AM-GM and row sums (a Schur test) instead of Hilbert–Schmidt norms.
- **Head.** It is the same LiuHead computation, but its interpretation is now proved: elimination correctness and the integer-matrix identity.

### 4.4 What is not formalized

**No named hypotheses remain.** `psd_hypothesis` is a theorem with no assumptions.

1. **General measures.** Formalized on 2026-11-28, after this section was first written. See Section 7 (`Liu/Measure.lean`, `Liu/Lemma11Measure.lean`).
2. **REPORT.md's quantitative constant and strictness.** Formalized on 2026-11-28. See Section 8 (`Liu/Coercive.lean`).
3. **REPORT.md Theorem 2** (sections of Liu's matrix `[O_mn]`) is not formalized. `section_psd` is the analogous statement for `(D + W)`. *Formalized on 2026-11-28, Section 9 (`theoremB`).*
4. **Liu's Theorems 12 and 13** are not formalized.

### 4.5 Build note (deviation from the task's resource instruction)

*Superseded on 2026-11-28.* `verify/build_lean.sh` then ran every Lean process as `lake env lean …` under a global lock (`flock`) and `systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0`. (This wrapper is now optional, through `LEAN_WRAP`; see `README.md`.) That caps resident memory, not address space, so the `ulimit -v`, `-j1` and `--tstack` workarounds below are no longer used. The original note follows.

- **The 7 GB cap is too low.** Under `ulimit -v 7000000`, Lean fails with "failed to read file …/Mathlib/…/ToInt.ir", because Mathlib's `.olean`/`.ir` files cannot be mapped in 7 GB of virtual address space. I therefore used `ulimit -v 8000000`. This is virtual address space; resident memory stays far lower.
- **Thread stack:** `--tstack=262144` was needed, because the default stack reservation fails under the cap.
- **No `lake build`:** it cannot create threads under the cap, and the shared lakefile (not mine to edit) passes no `-j1`. So `verify/build_lean.sh` runs the same per-module `lean -o` compile that lake runs, one process at a time under a global lock (`flock`). A clean rebuild of `LiuHead` plus all `Liu` modules plus the audit takes about 100 s.

## 5. The two issues the earlier referee raised about Liu's paper

### (a) Theorem 12: the gap is real

> Note added 2026-11-28: this gap was first shown in an anonymous Zenodo note of 2026-08-14, doi:10.5281/zenodo.21938497, Thm 2.2. See the note at the top.

- **Setting.** Theorem 12's proof fixes `c′`, `d` and restricts to `(P₀, P₁)` satisfying (76)–(77). These fix only the moments of the mixture `q̄P₀ + qP₁`. It then claims "From Lemma 11, … this is a concave functional on a convex set".
- **The relevant term** is `β(q̄Φ(P₀) + qΦ(P₁))`, with `Φ(P) = ∫∫h(Π)dPdP`.
- **A bad direction.** Take the perturbation `(δ, −(q̄/q)δ)` with `δ` of mass 0.
  - It keeps the mixture, and hence (76)–(77) and the `β̄` term, fixed.
  - Its second variation is `β(q̄/q)·Φ(δ)`.
  - Lemma 11 says nothing about `Φ(δ)` when only `∫dδ = 0` holds. Indeed, for `δ = δ_{x=0.7} − δ_{x=0.1}` we get `−∫∫h(I)dδdδ = −0.18140`, so `Φ(δ) > 0`; for `δ_{x=0.5} − δ_{x=0}` it is −0.62109 (`verify/numeric_checks.out`, block 4).
- **Consequence.** For `0 < q < 1` and `β > 0`, the objective is strictly convex along an admissible segment, so the concavity claim is false. Liu's "alternative argument" has the same flaw: it applies the signature bound to `μ = q̄P₀ + qP₁`.
- **Effect.** The reduction of Theorem 13 to the 9-parameter family (74)–(75) is not established. This is a gap in the proof, not a disproof of Theorem 12's conclusion.
- **Repair.** Fix the two moments of each component separately. Then `Φ(P₀)` and `Φ(P₁)` are concave by the (now proved) hypothesis. The `β̄` term is concave by Alweiss–Huang–Sellke, since the mixture mean is fixed. Extreme points give `P₀` and `P₁` with at most 3 atoms each, but with **independent** weights: 11 parameters instead of 9.
- **Status of Theorem 13's conclusion.** It is now known to be true by Costa–Sadhu's independent proof. Liu's own route still needs the repaired reduction and a global-minimizer statement over the 11-parameter family. That family contains the 9-parameter one, and Liu's conjectured minimizer has `q = 0`.

### (b) Formula (80): confirmed wrong as printed

- **What it gives.** As printed, (80) does not give `[x^m y^n] log(1 − I)`. At `(1,1)` it gives −1, and the true value is −2.
- **What it matches.** It agrees exactly with the coefficients of `log(1 − xy x̄ȳ)` for all `1 ≤ m,n < 16` (`exact_checks.out`, F).
- **Consequence.** Liu's `[O]` matrix experiment (`frankl7.m`) was therefore run on a different matrix. This does not affect the hypothesis, which is about the measure form, or its proof here.
- **Formula (79)** (coefficients of `log(1 − (x+y−xy)/2)`) is correct: it was checked by the earlier referee, and my expansion E reproduces `O` from the true integrand.

## 6. How to reproduce

```sh
cd liu-psd-hypothesis/verify
python3 -I exact_checks.py                       # ~2 s, stdlib only      -> exact_checks.out
PY=/path/to/python-with-mpmath
$PY -I numeric_checks.py                          # ~10 min, mpmath 1.3    -> numeric_checks.out
OUT=. ./build_lean.sh                             # minutes                -> lean_audit.out, lean_audit_measure.out,
                                                  #   lean_audit_coercive.out, lean_audit_theoremB.out,
                                                  #   lean_audit_repair.out (added 2026-11-28)
python3 -I check_frankl7.py                       # <1 s, stdlib only      -> check_frankl7.out (added 2026-11-28)
```

**Downloads** (untrusted; read only with `python3 -I`):

- `dl/`: fresh arXiv download of 2306.08824v1, PDF and source. It is byte-identical to the previous attempt's copy (PDF sha256 `e7463fcb…7d5b`); that copy was moved out of the repository.
- `dl-priorart/`: Costa–Sadhu HTML, Jiang PDF, Liu abstract page, Zenodo record JSON.

**Previous attempt's script.** `verify/indep_exact.py` from the previous attempt was set aside, not reused. My checks were written from scratch.

**Repository state.** Nothing was committed or pushed. Changed or new paths: `liu-psd-hypothesis/{VERIFICATION.md, verify/, dl/, dl-priorart/}`, `lean/Liu.lean`, `lean/Liu/*.lean`.

## Erratum (2026-11-27, found while writing `liu-psd-hypothesis/paper/liu-psd.tex`)

* **Section 5a, the bad direction.** The example P₀ = P₁ = ½(δ_{x=0.7} + δ_{x=0.1}) is admissible only
  for c ≥ 0.6, not at the relevant c ≈ 0.383. A correct admissible example for every c > 0 is
  (1−2η)δ_{x=1} + η(δ_{x=0.7} + δ_{x=0.1}); see the paper, Section 7. The conclusion of 5a (the
  concavity step of Liu's Theorem 12 fails for 0 < q < 1) stands, and the paper shows the failure
  also for every sufficiently small l, the range in which Theorem 12 is stated.
* **Tail constants.** The paper uses the Lean decay bound |W_mn| ≤ 2(5/7)^{m+n−4}, which gives
  ε₁² ≤ 3.3·10⁻⁶ instead of REPORT's 9.06·10⁻⁵; `liu-psd-hypothesis/paper/check_paper_numbers.py` recomputes it.
* **New in the paper:** a rigorous proof that Liu's monomial series diverges at (ρ, ρ) for every
  ρ > |t₀| ≈ 0.5437 (t₀ the real root of t³ − t² + t + 1), replacing the numerical evidence of §1.2.

## 7. General measures (added 2026-11-28)

The headline `Liu.PSDHypothesis` (Section 1.4) covers only finitely supported signed measures `Σ c_i δ_{s_i}`. This section proves the hypothesis in Lean for every finite signed Borel measure on `[0,1]`, with exactly Liu's three constraints. It also proves Lemma 11 at `l = 1` for finite Borel measures. Nothing in Sections 1 to 6 was changed, apart from cross-references and the build note.

### 7.1 The right general statement

- **The kernel is continuous and bounded. There is no singularity.**
  - `K(s,t) = h(Π_{s,t}(0,0))`, with `Π_{s,t}(0,0) = I(x,y) = xy(1 + x̄ȳ)`, `x = s̄`, `y = t̄`.
  - `I` maps `[0,1]²` into `[0,1]` (`Ixy_nonneg`, `Ixy_le_one`).
  - `h` is the binary entropy. With `0 log 0 = 0` (Mathlib's `log 0 = 0` gives exactly this), `h` is continuous on `[0,1]`, with `h(0) = h(1) = 0` and `0 ≤ h ≤ log 2`.
  - So `K` is continuous on the compact square, and `0 ≤ K ≤ log 2`. At the corners, `K(1,·) = K(·,1) = h(0) = 0`, because `I = 0` when `x = 0` or `y = 0`.
  - Logarithms appear only in the pieces of the proof's decomposition, `I log x` and `I log y`. These are continuous too, because `I ≤ 2xy` and `u log u` is continuous on `[0,1]` (`Real.continuous_mul_log`).
- **Natural class: all finite signed Borel measures on `[0,1]`.**
  - For such `μ`, `∫∫ K dμ dμ` is defined, finite, and independent of the order of integration. No integrability hypothesis is needed.
  - A finite signed measure is the same thing as a difference `μ⁺ − μ⁻` of two finite Borel measures (Jordan decomposition).
  - Liu's measures are differences of probability measures, and they are scaled tangent vectors. They are in this class.
  - Signed "measures" of infinite total variation are not σ-additive set functions with finite values, so they are not signed measures in Liu's sense. Liu does not consider them, and they are outside this statement.
- **The constraints are exactly Liu's:** `∫ dμ = 0`, `∫ s dμ = 0` (48) and `∫ f(s̄) dμ = 0` (49), with `f(x) = x(1−x)`. They come from the proof of Lemma 11: "−∫h(I)μ(dx)μ(dy) ≥ 0 for measures μ on [0,1] satisfying ∫dμ=0, ∫xμ(dx)=0 and ∫f(x)μ(dx)=0".
  - In the proof, `∫ dμ = 0` is used only to get `M₁ = ∫x dμ = 0` from (48).
  - As in REPORT.md, Theorem 1, the argument needs only `M₁ = M₂ = 0`.
  - The Lean statement nevertheless keeps all three of Liu's constraints, and no others.
- **Conclusion:** the general statement is true as Liu states it, with no extra hypothesis.

### 7.2 Lean statement (`lean/Liu/Measure.lean`)

```lean
abbrev I01 := Set.Icc (0 : ℝ) 1          -- [0,1], subspace topology, Borel σ-algebra
def sint (μp μm : Measure I01) (g : I01 → ℝ) : ℝ := (∫ s, g s ∂μp) - ∫ s, g s ∂μm   -- ∫ g d(μp − μm)
def negFormM (μp μm : Measure I01) : ℝ := -sint μp μm (fun s => sint μp μm (fun t => h (Pi00 s t)))
def IsTangentM (μp μm : Measure I01) : Prop :=
  sint μp μm (fun _ => 1) = 0 ∧ sint μp μm (fun s => s) = 0 ∧ sint μp μm (fun s => f (1 - s)) = 0
def PSDHypothesisMeasure : Prop :=
  ∀ (μp μm : Measure I01) [IsFiniteMeasure μp] [IsFiniteMeasure μm],
    IsTangentM μp μm → 0 ≤ negFormM μp μm
theorem psd_hypothesis_measure : PSDHypothesisMeasure
```

`h`, `f` and `Pi00` are the definitions of `Liu/Defs.lean` (Section 1.4), unchanged. How the statement matches Liu:

- **Measure.** `μ = μp − μm`, with `μp` and `μm` arbitrary finite Borel measures on `[0,1]`. `psd_hypothesis_signed` restates the theorem for an arbitrary `σ : SignedMeasure I01`, using its Jordan parts. `sint_one_signed` checks that `∫ 1 dσ` defined this way is `σ([0,1])`. The value of each `sint` depends only on `μp − μm`. The theorem holds for every pair, so the choice of decomposition does not matter.
- **Double integral.** `negFormM` uses the iterated integral `∫(∫K(s,t)μ(dt))μ(ds)`. `negFormM_eq_prod` proves that it equals the integral of `K` against `μp⊗μp − μp⊗μm − μm⊗μp + μm⊗μm`, i.e. `∫ K d(μ⊗μ)`.
- **Constraints.** `IsTangentM` is `∫ dμ = 0`, `∫ s dμ = 0` (the tangent form of (48), `E S = c`) and `∫ f(s̄) dμ = 0` (the tangent form of (49), `E f(S̄) = d`). These are the constraints of Liu's proof of Lemma 11, i.e. of the codimension-2 subspace in Section V-A.
- **Lemma 11** (`lean/Liu/Lemma11Measure.lean`).
  - `PhiM P = ∫∫ h(Π) dP dP`, and `segM P Q u = (1−u)P + uQ`.
  - `lemma11_l1_measure`: for finite Borel measures `P` and `Q` on `[0,1]` with equal mass, equal `∫ s` and equal `∫ f(s̄)`, and for `u ∈ [0,1]`, `(1−u)Φ(P) + uΦ(Q) ≤ Φ((1−u)P + uQ)`.
  - For probability measures with `E S = c` and `E f(S̄) = d` (Liu's constraint set), this is concavity along every segment, which is what Lemma 11 asserts.
  - The proof is the segment identity `PhiM_segment`: `Φ((1−u)P+uQ) − (1−u)Φ(P) − uΦ(Q) = u(1−u)·negFormM Q P`.
- **Finite case as a check.** `psdHypothesis_of_measure : PSDHypothesisMeasure → PSDHypothesis` takes `μ± = Σ_i max(±c_i, 0) δ_{s_i}`. Then `sint` equals `Σ c_i g(s_i)` (`sint_atoms`), and `negFormM` equals `negForm`. `psd_hypothesis'` rederives `PSDHypothesis` through general measures. The original `psd_hypothesis` and every other theorem of Sections 1 to 6 are unchanged.

### 7.3 Proof (the direct route: moments, Fubini-free, termwise integration)

The finite proof of `Liu/Main.lean` generalizes with sums replaced by integrals. Write `x = 1 − s` (`X s`), `M_k = ∫ x^k dμ` (`momM`) and `V = μp([0,1]) + μm([0,1])` (`tv`), so `|M_k| ≤ V`. The constraints give `M₁ = 0`, `∫ f(x) dμ = 0` and `M₂ = M₁ − ∫ f(x) dμ = 0`. Every integrand is continuous on the compact space `I01`, so it is integrable for finite measures. `continuous_sint` shows that `s ↦ ∫ K(s,t) μ(dt)` is continuous for continuous `K`, by `continuous_parametric_integral_of_continuous`. Termwise integration is `hasSum_sint`: dominated convergence with a summable constant bound.

1. **Split (`negFormM_split`).**
   - Pointwise, by `kernel_identity`: `−h(I) = xyφ(x̄ȳ) + G(I) + R`, with `R = x·(y log y) + f(x)·(1−y)(y log y) + (log x − 1)·I + f(x)f(y)`.
   - Since `I(x,y) = xy + f(x)f(y)`, the inner integral of `R` in `y` is `x·a + f(x)·b`, with `a = ∫ y log y dμ` and `b = ∫ (1−y) y log y dμ`. The other terms vanish because `∫ I(x,y) μ(dy) = x M₁ + f(x)∫f dμ = 0`.
   - The outer integral is `a M₁ + b ∫ f dμ = 0`.
   - This step uses only linearity, with no exchange of the order of integration.
2. **Gram part (`gram_geM`).**
   - `G(t) = Σ_k t^{k+2}/((k+2)(k+1))`, with `0 ≤` each term `≤ 1/((k+2)(k+1))` on `[0,1]`. This is summable, so the series is integrated termwise twice: first in `t`, then in `s` with the bound times `V`.
   - `I^K = Σ_l C(K,l)(x^K x̄^l)(y^K ȳ^l)` gives `∫∫ I^K dμ dμ = Σ_l C(K,l)(∫x^K x̄^l dμ)² ≥ M_K²` (`gram_powM`).
3. **`φ` part (`phi_partM`).**
   - For fixed `s`, `phi_expand` expands `φ((1−x_t)(1−x_s))` in powers of `x_t`. The coefficients satisfy `0 ≤ A_k(b) ≤ 1/((k+2)(k+1))` (`Acoef_nonneg`, `Acoef_le`).
   - `M₁ = M₂ = 0` remove the `α(b)` term and the `log(2−b)` term. The inner integral is `Σ_k x_s A_k(x_s) M_{k+3}`.
   - The outer integral is taken termwise with the bound `V/((k+2)(k+1))`. Then `∫ x A_m(x) dμ = Σ_n Wfull_{m,n} M_{n+1}`, using `hasSum_Wfull` and the summable bound `|Wfull_{m,n}| ≤ 9κ^{m+1}(5/7)ⁿ/((m+2)(m+1))` (`summable_abs_Wfull`, from `tc_abs_le`).
   - `M₁ = M₂ = 0` shift this to `Σ_n Wz_{m,n} M_{n+3}`.
   - The double series is never rearranged. The order of summation is the iterated order of `inf_form_nonneg`.
4. **Conclusion (`negFormM_nonneg`).** `R_shiftM` rewrites the Gram bound as `Σ'_m D_{m+2} M_{m+3}²`. Then `inf_form_nonneg` (unchanged) applies to `v_m = M_{m+3}`, with `|v_m| ≤ V`.

The approximation route (weak density of finitely supported measures with the constraints imposed exactly) was not used.

### 7.4 Exact `#check` and `#print axioms` output (from `verify/lean_audit_measure.out`)

```
@[reducible] def Liu.I01 : Set ℝ :=
Set.Icc 0 1
def Liu.sint : MeasureTheory.Measure ↑I01 → MeasureTheory.Measure ↑I01 → (↑I01 → ℝ) → ℝ :=
fun μp μm g => ∫ (s : ↑I01), g s ∂μp - ∫ (s : ↑I01), g s ∂μm
def Liu.negFormM : MeasureTheory.Measure ↑I01 → MeasureTheory.Measure ↑I01 → ℝ :=
fun μp μm => -sint μp μm fun s => sint μp μm fun t => h (Pi00 ↑s ↑t)
def Liu.IsTangentM : MeasureTheory.Measure ↑I01 → MeasureTheory.Measure ↑I01 → Prop :=
fun μp μm => (sint μp μm fun x => 1) = 0 ∧ (sint μp μm fun s => ↑s) = 0 ∧ (sint μp μm fun s => f (1 - ↑s)) = 0
def Liu.PSDHypothesisMeasure : Prop :=
∀ (μp μm : MeasureTheory.Measure ↑I01) [MeasureTheory.IsFiniteMeasure μp] [MeasureTheory.IsFiniteMeasure μm],
  IsTangentM μp μm → 0 ≤ negFormM μp μm
psd_hypothesis_measure : PSDHypothesisMeasure
@negFormM_nonneg : ∀ {μp μm : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure μp]
  [MeasureTheory.IsFiniteMeasure μm], IsTangentM μp μm → 0 ≤ negFormM μp μm
psd_hypothesis_signed : ∀ (σ : MeasureTheory.SignedMeasure ↑I01),
  IsTangentM σ.toJordanDecomposition.posPart σ.toJordanDecomposition.negPart →
    0 ≤ negFormM σ.toJordanDecomposition.posPart σ.toJordanDecomposition.negPart
sint_one_signed : ∀ (σ : MeasureTheory.SignedMeasure ↑I01),
  (sint σ.toJordanDecomposition.posPart σ.toJordanDecomposition.negPart fun x => 1) = σ Set.univ
@negFormM_eq_prod : ∀ {μp μm : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure μp]
  [MeasureTheory.IsFiniteMeasure μm],
  negFormM μp μm =
    -(∫ (z : ↑I01 × ↑I01), Kh z ∂μp.prod μp - ∫ (z : ↑I01 × ↑I01), Kh z ∂μp.prod μm -
          ∫ (z : ↑I01 × ↑I01), Kh z ∂μm.prod μp +
        ∫ (z : ↑I01 × ↑I01), Kh z ∂μm.prod μm)
psdHypothesis_of_measure : PSDHypothesisMeasure → PSDHypothesis
psd_hypothesis' : PSDHypothesis
def Liu.PhiM : MeasureTheory.Measure ↑I01 → ℝ :=
fun P => ∫ (s : ↑I01), ∫ (t : ↑I01), h (Pi00 ↑s ↑t) ∂P ∂P
def Liu.segM : MeasureTheory.Measure ↑I01 → MeasureTheory.Measure ↑I01 → ℝ → MeasureTheory.Measure ↑I01 :=
fun P Q u => (1 - u).toNNReal • P + u.toNNReal • Q
@lemma11_l1_measure : ∀ {P Q : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure P]
  [MeasureTheory.IsFiniteMeasure Q],
  ∫ (x : ↑I01), 1 ∂P = ∫ (x : ↑I01), 1 ∂Q →
    ∫ (s : ↑I01), ↑s ∂P = ∫ (s : ↑I01), ↑s ∂Q →
      ∫ (s : ↑I01), f (1 - ↑s) ∂P = ∫ (s : ↑I01), f (1 - ↑s) ∂Q →
        ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → (1 - u) * PhiM P + u * PhiM Q ≤ PhiM (segM P Q u)
@PhiM_segment : ∀ {P Q : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure P] [MeasureTheory.IsFiniteMeasure Q]
  {u : ℝ}, 0 ≤ u → u ≤ 1 → PhiM (segM P Q u) - ((1 - u) * PhiM P + u * PhiM Q) = u * (1 - u) * negFormM Q P
@negFormM_split : ∀ {μp μm : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure μp]
  [MeasureTheory.IsFiniteMeasure μm],
  momM μp μm 1 = 0 →
    (sint μp μm fun s => f (X s)) = 0 →
      negFormM μp μm =
        (sint μp μm fun s => sint μp μm fun t => X s * X t * φ ((1 - X s) * (1 - X t))) +
          sint μp μm fun s => sint μp μm fun t => G (Ixy (X s) (X t))
@gram_geM : ∀ {μp μm : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure μp]
  [MeasureTheory.IsFiniteMeasure μm],
  ∑' (k : ℕ), momM μp μm (k + 2) ^ 2 / ((↑k + 2) * (↑k + 1)) ≤
    sint μp μm fun s => sint μp μm fun t => G (Ixy (X s) (X t))
@phi_partM : ∀ {μp μm : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure μp]
  [MeasureTheory.IsFiniteMeasure μm],
  momM μp μm 1 = 0 →
    momM μp μm 2 = 0 →
      (sint μp μm fun s => sint μp μm fun t => X s * X t * φ ((1 - X s) * (1 - X t))) =
        ∑' (m : ℕ), momM μp μm (m + 3) * ∑' (n : ℕ), Wz m n * momM μp μm (n + 3)
@hasSum_sint : ∀ {μp μm : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure μp]
  [MeasureTheory.IsFiniteMeasure μm] {F : ℕ → ↑I01 → ℝ} {g : ↑I01 → ℝ},
  (∀ (n : ℕ), Continuous (F n)) →
    ∀ {B : ℕ → ℝ},
      (∀ (n : ℕ) (s : ↑I01), |F n s| ≤ B n) →
        Summable B → (∀ (s : ↑I01), HasSum (fun n => F n s) (g s)) → HasSum (fun n => sint μp μm (F n)) (sint μp μm g)
@continuous_sint : ∀ {μp μm : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure μp]
  [MeasureTheory.IsFiniteMeasure μm] {K : ↑I01 → ↑I01 → ℝ},
  Continuous (Function.uncurry K) → Continuous fun s => sint μp μm (K s)
@sint_atoms : ∀ {ι : Type u_1} [inst : Fintype ι] (s : ι → ℝ) (hs : ∀ (i : ι), 0 ≤ s i ∧ s i ≤ 1) (c : ι → ℝ)
  {g : ↑I01 → ℝ}, Continuous g → sint (posAtoms s hs c) (posAtoms s hs (-c)) g = ∑ i, c i * g ⟨s i, ⋯⟩
'Liu.psd_hypothesis_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.psd_hypothesis_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.negFormM_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.psd_hypothesis'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.lemma11_l1_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`python3 -I scripts/lean_forbidden.py lean` reports nothing (exit 0). The new files contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`.

### 7.5 What remains open

- The items in Section 4.4 other than items 1 and 2 were open when this section was written. *Updated 2026-11-28:* REPORT.md Theorem 2 (the paper's Theorem C) is formalized in Section 9, and the paper's repair proposition, in corrected form, in Section 10. Liu's Theorems 12 and 13 remain open. (Item 2, the constant 49/100 and strictness, is Section 8.)
- Lean has no lemma saying that `negFormM μp μm` depends only on the signed measure `μp − μm`. The theorem does not need it, because it quantifies over every pair.
- `liu-psd-hypothesis/paper/liu-psd.tex` was updated on 2026-11-28 (Section 8). The top-level `README.md` still says that the general-measure case is not formalized; it was not edited. *Superseded: the top-level `README.md` now states that the general-measure case is formalized.*
- *Updated 2026-11-28:* the working-tree `lakefile.toml` now lists `LiuHead` and `Liu` among its default targets, so a plain `lake build` builds both. (When this section was first written, the default targets omitted `Liu`.) `verify/build_lean.sh` builds the library module by module.

## 8. Coercivity in Lean (added 2026-11-28)

This section formalizes REPORT.md's Theorem 1, which is the paper's Theorem A, for every finite signed Borel measure on `[0,1]`: the constant 49/100, strict positivity, and the zero set. The finitely supported cases are derived from the measure statements.

### 8.1 Which theorem, and is it true as stated

- **Numbering.** The 49/100 coercivity bound is **Theorem 1** in REPORT.md and **Theorem A** (`thm:main`) in `liu-psd-hypothesis/paper/liu-psd.tex`. REPORT.md's **Theorem 2** and the paper's **Theorem C** (label `thm:O`, Lean `theoremB`) are the different statement that every finite section of Liu's `[O_mn]_{m,n≥3}` is positive definite. A brief that calls the coercivity bound "Theorem 2" has the numbering wrong. This section formalizes the coercivity bound. Theorem 2 / Theorem C is still not formalized. *Superseded, see §9: it is now formalized.*
- **REPORT.md and the paper agree.** Both state: for every finite signed Borel measure `μ` on `[0,1]` with `M_1 = M_2 = 0`, `−∫∫ h(I(x,y)) dμ(x)dμ(y) ≥ (49/100) Σ_{k≥3} M_k²/(k(k−1))`, where `M_k = ∫ x^k dμ` and `I(x,y) = xy(1 + x̄ȳ)`. If moreover `M_0 = 0` and `μ ≠ 0`, the left side is `> 0`. Both are in the variable `x`, which is `s̄` in Liu's notation. They differ in no hypothesis, norm or constant.
- **The statement is true as written.** It is proved in Lean with exactly these hypotheses, in this variable, with this norm. Nothing was weakened.
- **Where the form vanishes.** On `{M_1 = M_2 = 0}` the form vanishes exactly at `μ = M_0 δ_0`, the multiples of the point mass at `x = 0` (Liu's `s = 1`). The paper's strictness proof shows "only if". "If" holds because `I(0,0) = 0` and `h(0) = 0`. Both directions are now in Lean (`zeroSet`), and the paper's Theorem A now states the zero set.
- **Strict concavity.** The paper's Corollary B (Lemma 11 at `l = 1`, strict) is `lemma11_l1_measure_strict`.

### 8.2 How the constant is obtained in Lean

- **Head and tail rows.** `head_psd` (the kernel-checked head) keeps `½D_m` on the head rows `m = 2,…,39`. Every off-head entry is absorbed by a row-sum (Schur) test, `2|v_i v_j| ≤ v_i² + v_j²`, with the existing decay `|W_{i+2,j+2}| ≤ 2κ^i(5/7)^j` (`Wz_abs_le`, `κ = 12/17`).
- **The refinement.** Before this change, the head rows used the bound `κ^i ≤ 1`, which gave a head charge of about `0.05·D`. That is enough for `≥ 0` but leaves no room for `49/100`. `rowS_le` and `colS_le` now keep the factor `κ^i` (rows) and `(5/7)^j` (columns). `head_row_num` checks, index by index for `i < 38` (`interval_cases` + `norm_num`, exact rationals), that `(i+2)(i+3)(7κ^i(5/7)^38 + (34/5)κ^38(5/7)^i) ≤ 1/50`.
- **The bookkeeping.** `absorb` gives a head-row charge `≤ D/100` and a tail-row charge `≤ D/2`. So each section `N ≥ 38` has diagonal left at least `(½ − 1/100)D` on the head and `½D` on the tail. This is `section_coercive`: `section ≥ (49/100) Σ D_i v_i²`. `section_psd` is now a one-line corollary, and its statement is unchanged.
- **The limit.** The limit argument of `inf_form_nonneg` was extracted as `tendsto_sections`. `inf_form_coercive` passes the bound to the limit, for every bounded `v`.
- **The measure statement.** `negFormM_coercive` combines `negFormM_split`, `gram_geM`, `phi_partM` and `R_shiftM` (all unchanged) with `inf_form_coercive`. Its only hypotheses are `M_1 = M_2 = 0`. `∫ f(x) dμ = M_1 − M_2` is the new `sint_fX`.
- **Zero set.** `sint_eq_of_moments` is the Weierstrass step. If `M_k = 0` for every `k ≥ 1`, then `∫ g dμ = M_0 g(x=0)` for every continuous `g`. The proof uses Mathlib's `polynomialFunctions_closure_eq_top` and the continuity of `g ↦ ∫ g dμ − M_0 g(x=0)` on `C([0,1],ℝ)`. Then `ext_of_forall_integral_eq_of_IsFiniteMeasure` turns this into an equality of measures, `μp + M_0⁻δ = μm + M_0⁺δ`. `negFormM_pos` is the case `M_0 = 0`.
- **Coordinates.** The statements above are in Liu's `s`. `coercivity`, `strictPositivity` and `zeroSet` restate them in the paper's `x`, through the pushforward under `refl : s ↦ 1 − s` (`negFormM_map`, `momM_map`, `map_refl_inj`).
- **No junk sum.** The norm `Σ_{k≥3}` is a `tsum`. `summable_coerNormX` proves that it converges, so the inequality is about the true sum and not Lean's default value 0.

### 8.3 Measure class and constraints

- **Measure class.** It is the class of Section 7.2: pairs `(νp, νm)` of finite Borel measures on `I01 = [0,1]`, read as `μ = νp − νm`. `coercivity_signed` states the bound for a `SignedMeasure` through its Jordan parts.
- **`μ ≠ 0` and point masses.** `μ ≠ 0` is `νp ≠ νm`. `μ = c δ_0` is `νp + c⁻δ_0 = νm + c⁺δ_0`, with `c⁻ = (−c).toNNReal` and `c⁺ = c.toNNReal`.
- **Constraints.** The bound and the zero set assume `momX 1 = momX 2 = 0`. Strict positivity also assumes `momX 0 = 0` and `νp ≠ νm`. These are Theorem A's hypotheses, and there are no others.
- **Finitely supported case.** For `μ = Σ c_i δ_{s_i}`, `negForm_coercive` assumes only `Σ c_i(1−s_i) = 0` and `Σ c_i(1−s_i)² = 0`. `negForm_pos` also assumes `Σ c_i = 0` and expresses `μ ≠ 0` as `∃ t, Σ_{s_i = t} c_i ≠ 0`, so atoms may repeat. Its `[DecidableEq ℝ]` argument only makes the filter `s i = t` computable in the statement, and any instance works. Both are derived from the measure theorems through `posAtoms` (`momM_atoms`, and `negFormM_atoms`, extracted from `psdHypothesis_of_measure`).

### 8.4 Files changed

| File | Change |
|---|---|
| `Liu/Tail.lean` | `rowS_le`, `colS_le`, `absorb` sharpened (intermediate lemmas, new statements); new `head_row_num`, `section_coercive`, `summable_Dz_sq`, `tendsto_sections`, `inf_form_coercive`. `section_psd` and `inf_form_nonneg` keep their statements and now follow from the new lemmas. The unused `κ_pow_le_one` and `b_pow_le_one` were removed |
| `Liu/Measure.lean` | `moments_of_tangent`, `sint_fX` and `negFormM_atoms` extracted from existing proofs. Every existing statement is unchanged |
| `Liu/Coercive.lean` | new: everything in 8.1 and 8.2 |
| `Liu/AuditCoercive.lean` | new: `#print`, `#check` and `#print axioms` |
| `Liu.lean`, `verify/build_lean.sh` | import and build `Liu.Coercive`, and run the new audit into `verify/lean_audit_coercive.out` |

The whole library was rebuilt from `LiuHead` up, under a global lock (`flock`) and `systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0`, with no errors. The only warnings are linter notices that `if_pos` and `if_neg` are deprecated, the same kind `Tail.lean` already produced. `Audit.lean` and `AuditMeasure.lean` were re-run, and their outputs show the same statements and axioms as Sections 4.2 and 7.4.

### 8.5 Exact `#print`, `#check` and `#print axioms` output (`verify/lean_audit_coercive.out`)

```
def Liu.negFormX : MeasureTheory.Measure ↑I01 → MeasureTheory.Measure ↑I01 → ℝ :=
fun νp νm => -sint νp νm fun x => sint νp νm fun y => h (Ixy ↑x ↑y)
def Liu.momX : MeasureTheory.Measure ↑I01 → MeasureTheory.Measure ↑I01 → ℕ → ℝ :=
fun νp νm k => sint νp νm fun x => ↑x ^ k
def Liu.coerNormX : MeasureTheory.Measure ↑I01 → MeasureTheory.Measure ↑I01 → ℝ :=
fun νp νm => ∑' (k : ℕ), momX νp νm (k + 3) ^ 2 / ((↑k + 3) * (↑k + 2))
def Liu.xZero : ↑I01 :=
⟨0, xZero._proof_1⟩
def Liu.Coercivity : Prop :=
∀ (νp νm : MeasureTheory.Measure ↑I01) [MeasureTheory.IsFiniteMeasure νp] [MeasureTheory.IsFiniteMeasure νm],
  momX νp νm 1 = 0 → momX νp νm 2 = 0 → 49 / 100 * coerNormX νp νm ≤ negFormX νp νm
def Liu.StrictPositivity : Prop :=
∀ (νp νm : MeasureTheory.Measure ↑I01) [MeasureTheory.IsFiniteMeasure νp] [MeasureTheory.IsFiniteMeasure νm],
  momX νp νm 0 = 0 → momX νp νm 1 = 0 → momX νp νm 2 = 0 → νp ≠ νm → 0 < negFormX νp νm
def Liu.ZeroSet : Prop :=
∀ (νp νm : MeasureTheory.Measure ↑I01) [MeasureTheory.IsFiniteMeasure νp] [MeasureTheory.IsFiniteMeasure νm],
  momX νp νm 1 = 0 →
    momX νp νm 2 = 0 →
      (negFormX νp νm = 0 ↔
        νp + (-momX νp νm 0).toNNReal • MeasureTheory.Measure.dirac xZero =
          νm + (momX νp νm 0).toNNReal • MeasureTheory.Measure.dirac xZero)
coercivity : Coercivity
strictPositivity : StrictPositivity
zeroSet : ZeroSet
coercivity_signed : ∀ (σ : MeasureTheory.SignedMeasure ↑I01),
  momX σ.toJordanDecomposition.posPart σ.toJordanDecomposition.negPart 1 = 0 →
    momX σ.toJordanDecomposition.posPart σ.toJordanDecomposition.negPart 2 = 0 →
      49 / 100 * coerNormX σ.toJordanDecomposition.posPart σ.toJordanDecomposition.negPart ≤
        negFormX σ.toJordanDecomposition.posPart σ.toJordanDecomposition.negPart
@summable_coerNormX : ∀ {νp νm : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure νp]
  [MeasureTheory.IsFiniteMeasure νm], Summable fun k => momX νp νm (k + 3) ^ 2 / ((↑k + 3) * (↑k + 2))
@lemma11_l1_measure_strict : ∀ {P Q : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure P]
  [MeasureTheory.IsFiniteMeasure Q],
  ∫ (x : ↑I01), 1 ∂P = ∫ (x : ↑I01), 1 ∂Q →
    ∫ (s : ↑I01), ↑s ∂P = ∫ (s : ↑I01), ↑s ∂Q →
      ∫ (s : ↑I01), f (1 - ↑s) ∂P = ∫ (s : ↑I01), f (1 - ↑s) ∂Q →
        P ≠ Q → ∀ {u : ℝ}, 0 < u → u < 1 → (1 - u) * PhiM P + u * PhiM Q < PhiM (segM P Q u)
@negForm_coercive : ∀ {ι : Type u_1} [inst : Fintype ι] (s c : ι → ℝ),
  (∀ (i : ι), 0 ≤ s i ∧ s i ≤ 1) →
    ∑ i, c i * (1 - s i) = 0 →
      ∑ i, c i * (1 - s i) ^ 2 = 0 →
        49 / 100 * ∑' (k : ℕ), (∑ i, c i * (1 - s i) ^ (k + 3)) ^ 2 / ((↑k + 3) * (↑k + 2)) ≤ negForm s c
@negForm_pos : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ℝ] (s c : ι → ℝ),
  (∀ (i : ι), 0 ≤ s i ∧ s i ≤ 1) →
    ∑ i, c i = 0 →
      ∑ i, c i * (1 - s i) = 0 → ∑ i, c i * (1 - s i) ^ 2 = 0 → (∃ t, ∑ i with s i = t, c i ≠ 0) → 0 < negForm s c
def Liu.coerNormM : MeasureTheory.Measure ↑I01 → MeasureTheory.Measure ↑I01 → ℝ :=
fun μp μm => ∑' (k : ℕ), momM μp μm (k + 3) ^ 2 / ((↑k + 3) * (↑k + 2))
def Liu.sOne : ↑I01 :=
⟨1, sOne._proof_1⟩
@negFormM_coercive : ∀ {μp μm : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure μp]
  [MeasureTheory.IsFiniteMeasure μm], momM μp μm 1 = 0 → momM μp μm 2 = 0 → 49 / 100 * coerNormM μp μm ≤ negFormM μp μm
@negFormM_pos : ∀ {μp μm : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure μp]
  [MeasureTheory.IsFiniteMeasure μm],
  momM μp μm 0 = 0 → momM μp μm 1 = 0 → momM μp μm 2 = 0 → μp ≠ μm → 0 < negFormM μp μm
@negFormM_eq_zero_iff : ∀ {μp μm : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure μp]
  [MeasureTheory.IsFiniteMeasure μm],
  momM μp μm 1 = 0 →
    momM μp μm 2 = 0 →
      (negFormM μp μm = 0 ↔
        μp + (-momM μp μm 0).toNNReal • MeasureTheory.Measure.dirac sOne =
          μm + (momM μp μm 0).toNNReal • MeasureTheory.Measure.dirac sOne)
@negFormM_map : ∀ {νp νm : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure νp]
  [MeasureTheory.IsFiniteMeasure νm],
  negFormM (MeasureTheory.Measure.map Liu.refl νp) (MeasureTheory.Measure.map Liu.refl νm) = negFormX νp νm
@momM_map : ∀ {νp νm : MeasureTheory.Measure ↑I01} (k : ℕ),
  momM (MeasureTheory.Measure.map Liu.refl νp) (MeasureTheory.Measure.map Liu.refl νm) k = momX νp νm k
section_coercive : ∀ (N : ℕ),
  38 ≤ N →
    ∀ (v : ℕ → ℝ),
      49 / 100 * ∑ i ∈ Finset.range N, Dz i * v i ^ 2 ≤
        ∑ i ∈ Finset.range N, Dz i * v i ^ 2 + ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * Wz i j * v j
inf_form_coercive : ∀ (v : ℕ → ℝ) (V : ℝ),
  (∀ (i : ℕ), |v i| ≤ V) →
    49 / 100 * ∑' (i : ℕ), Dz i * v i ^ 2 ≤ ∑' (i : ℕ), Dz i * v i ^ 2 + ∑' (i : ℕ), v i * ∑' (j : ℕ), Wz i j * v j
tendsto_sections : ∀ (v : ℕ → ℝ) (V : ℝ),
  (∀ (i : ℕ), |v i| ≤ V) →
    Filter.Tendsto
      (fun N => ∑ i ∈ Finset.range N, Dz i * v i ^ 2 + ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * Wz i j * v j)
      Filter.atTop (nhds (∑' (i : ℕ), Dz i * v i ^ 2 + ∑' (i : ℕ), v i * ∑' (j : ℕ), Wz i j * v j))
absorb : ∀ (N i : ℕ), rowS N i + colS N i ≤ if i < 38 then Dz i / 50 else Dz i
@sint_eq_of_moments : ∀ {μp μm : MeasureTheory.Measure ↑I01} [MeasureTheory.IsFiniteMeasure μp]
  [MeasureTheory.IsFiniteMeasure μm],
  (∀ (k : ℕ), 1 ≤ k → momM μp μm k = 0) → ∀ {g : ↑I01 → ℝ}, Continuous g → sint μp μm g = momM μp μm 0 * g sOne
'Liu.coercivity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.strictPositivity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.zeroSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.coercivity_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.summable_coerNormX' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.lemma11_l1_measure_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.negForm_coercive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.negForm_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.negFormM_coercive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.negFormM_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.negFormM_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`python3 -I scripts/lean_forbidden.py lean` reports nothing (exit 0). The new and changed files contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`.

### 8.6 Still open

- REPORT.md Theorem 2 (the paper's Theorem C, label `thm:O`, on sections of `[O_mn]`) and Proposition `prop:diverge`. *Both formalized on 2026-11-28, Section 9.*
- REPORT.md's Hilbert–Schmidt tail estimate (paper, Lemma `lem:tail`). Lean reaches the same constant through the row-sum test instead, so this does not affect any formalized statement.
- Liu's Theorems 12 and 13, and the repair proposition of the paper. *The repair proposition was formalized on 2026-11-28, in corrected form (Section 10).*

## 9. Theorem B and the divergence proposition in Lean (added 2026-11-28)

This section formalizes the paper's Theorem C (label `thm:O`, Lean `theoremB`; REPORT.md's Theorem 2) and the paper's Proposition `prop:diverge`. Before this change both were listed as not formalized (Sections 4.4 and 8.6).

### 9.1 The statements, and which version is right

- **Liu's definition** (arXiv source `main.tex`, the equation labelled `e80`, which is (78) in the PDF): with `x = s̄`, `y = t̄` and `I = xy(1 + x̄ȳ)`, the integrand is `Ω(x,y) = xy(1 + x̄ȳ) log(1 − (x+y−xy)/2) + (1 − I) log(1 − I)`, and "if the integrand in (78) can be expanded as `Σ_{m,n∈{0,1,…}} O_mn x^m y^n` then the required condition is that `[O_mn]_{m,n≥3}` is a positive semidefinite matrix". So `O_mn` is indexed from `m, n = 0`, and the matrix condition is on `m, n ≥ 3`.
- **Numbering.** In the compiled `liu-psd-hypothesis/paper/liu-psd.pdf` this theorem is printed as **Theorem C** (label `thm:O`): Corollary B (Lemma 11) shares the counter of Theorem A. Section 8.1 above, this section and the Lean names (`theoremB`, `Liu/TheoremB.lean`, `Liu/AuditTheoremB.lean`) call it Theorem B, following the task. The paper now says which Lean name belongs to its Theorem C. The divergence proposition is printed as Proposition 6.1.
- **Paper, Theorem B (printed as C):** for every `L ≥ 3`, `[O_mn]_{3≤m,n≤L}` is positive definite. **REPORT.md, Theorem 2:** every finite section of `[O_mn]_{m,n≥3}` is positive definite. These are the same statement. Both proofs use `O_mn = W_{m−1,n−1} + δ_mn/(m(m−1)) + P_mn = E_{m−1,n−1} + P_mn` for `m, n ≥ 3`. REPORT.md's "only `k < L` contribute" and the paper's `k = 2,…,L` describe the same finite Gram sum. No discrepancy. Lean proves the leading sections (`theoremB`) and, in addition, every principal submatrix with indices `≥ 3` (`theoremB_principal`), which covers either reading of "finite section".
- **Liu's numerical check** was on `[O]_{2≤m,n≤L}`, which includes the row `m = 2`. Neither the paper nor REPORT.md claims anything about that row for all `L`, and Lean does not either. The exact LDLᵀ check of `[O]_{2≤m,n≤41}` in the paper remains a computation only.
- **The divergence proposition** is a precise statement once `t₀` is fixed. `t₀` is the real root of `t³ − t² + t + 1`. Lean fixes it by this equation only. `cubic_root_unique` shows that there is exactly one real root and `cubic_root_exists` that it lies in `(−11/20, −27/50)`. No numerical value of `t₀` enters. The proposition is therefore proved exactly as stated, for every `ρ > |t₀|`. The rational form `liuO_diverge_of_gt` (every `ρ > 11/20`) is a corollary, not a weakening.
- **What "diverges" means in Lean.** The paper says that `Σ O_mn x^m y^n` diverges at `(ρ, ρ)`. Lean proves that the terms `|O_mn| ρ^{m+n}` are unbounded (`liuO_unbounded`) and that the double series is not `Summable` (`liuO_not_summable`). For a real double series, `Summable` is unconditional convergence, which is absolute convergence. Lean states nothing about other summation methods (for example square partial sums). The paper does not need them: its point is that term-by-term integration over `[0,1]²` is not justified, and that needs absolute convergence.

### 9.2 How `O_mn` is defined in Lean

Lean does not take derivatives. It defines when an array is the Taylor array of a function at the origin, and proves that the array is unique.

- `HasTaylorCoeffs F O` (`Liu/PowSeries2.lean`): there is `r > 0` such that for all `|x|, |y| < r`, `HasSum (fun p : ℕ × ℕ => O p.1 p.2 * x ^ p.1 * y ^ p.2) (F x y)`. This is unconditional summation over `ℕ × ℕ`.
- `taylorCoeffs_unique`: two arrays with this property are equal. The proof reduces to one variable twice and uses Mathlib's uniqueness of power series (`HasFPowerSeriesAt.eq_zero`).
- `Omega` (`Liu/OExpand.lean`) is Liu's integrand, transcribed literally. Lean's `log 0 = 0` convention plays no role near the origin, where every logarithm has a positive argument.
- `Ocoef = Wx + Pc + Gc` is an explicit array, following the paper's equation `eq:Omega`, `Ω = xyφ(x̄ȳ) + f(x)f(y) − (1 + log 2)I + G(I)`:
  - `Wx`: the coefficients of `xy·φ((1−x)(1−y))`. They come from the rows `Wall` of `φ((1−a)(1−b))`. Rows `m ≥ 2` are the library's `Wfull`. Rows `0` and `1` are new and come from the series of `log(2 − b)` (`lc`).
  - `Pc`: the polynomial `f(x)f(y) − (1 + log 2)I`, which has degree `≤ 2` in each variable.
  - `Gc`: `G(I) = Σ_K I^K/(K(K−1))` with `I^K = Σ_i C(K,i)·x^K(1−x)^i·y^K(1−y)^i`.
- `hasTaylorCoeffs_Omega : HasTaylorCoeffs Omega Ocoef`, with `r = 1/4`. This needed new versions of the library's one-variable expansions for negative arguments (`hasSum_G_abs`, `hasSum_tc_abs`, `phi_expand_abs`). The double series are assembled with `hasSum_of_rows` (an absolutely summable double series equals its iterated sum) and, for `G(I)`, a triple sum over `(K, (m, n))` that is regrouped twice.
- **Theorem B quantifies over every `O` with `HasTaylorCoeffs Omega O`.** Its statement does not mention `Ocoef`. `taylorCoeffs_Omega_eq` rewrites such an `O` to `Ocoef` inside the proof.
- **Cross-check against the brute-force expansion.** `Ocoef_values` evaluates `O₂₂ = 5/2`, `O₃₃ = 211/48`, `O₃₄ = −95/32` and `O₄₄ = 187/32` in Lean. These are the values that `verify/exact_checks.py` (block E) gets by expanding (78) directly. In `O₂₂` the `log 2` terms of `Wx` and `Pc` cancel, which also checks the new rows `0, 1`.

### 9.3 The relation between `O` and `D`, `W`

- `Ocoef_shift`: `O_{i+3,j+3} = Dz i · δ_ij + Wz i j + Pgram (i+3) (j+3)`. With `Dz i = D_{i+2}` and `Wz i j = W_{i+2,j+2}`, this is `O_mn = D_{m−1} δ_mn + W_{m−1,n−1} + P_mn = E_{m−1,n−1} + P_mn` for `m, n ≥ 3`, the identity of the paper's proof of Theorem B. The diagonal `D_{m−1} = 1/(m(m−1))` is the `i = 0` part of the `G(I)` sum (`Gc_split`, `gw_shift`). `Pgram` is the `i ≥ 1` part. `Pc` vanishes for `m ≥ 3` (`Pc_eq_zero`).
- `Pgram_qf_nonneg`: the quadratic form of `P` on any section is a sum `Σ c_{K,i} (Σ_a v_a γ_{K,i}(a+3))²` with `c ≥ 0` (`qf_gram`).
- `E_section_coercive`: `section_coercive` holds for sections of every size `N`, not only `N ≥ 38`, by padding `v` with zeros.
- `Ocoef_section_coercive`: `Σ_{i,j<N} v_i O_{i+3,j+3} v_j ≥ (49/100) Σ_{i<N} D_{i+2} v_i²` for every `N` and `v`. This is a quantitative form of Theorem B. `Ocoef_section_pos` is the strict version for `v ≠ 0`.
- Symmetry `O_mn = O_nm` (`Ocoef_symm`) is not computed. It follows from `taylorCoeffs_unique` and `Ω(x,y) = Ω(y,x)`.

### 9.4 The divergence proof in Lean

The Lean proof follows the paper's proof with two changes.

- **One variable instead of the bidisc.** Suppose `|O_mn| ρ^{m+n} ≤ C`. Put `c_N = Σ_{m+n=N} O_mn`. Then `|c_N| ρ'^N ≤ C(N+1)(ρ'/ρ)^N` for `|t₀| < ρ' < ρ`. So the power series `D(t) = Σ c_N t^N` has radius `≥ ρ'`, and `D` is analytic on `(−ρ', ρ')` (`FormalMultilinearSeries.hasFPowerSeriesOnBall`). Regrouping the double series by antidiagonals (`hasSum_antidiag`) gives `D(t) = Ω(t,t)` for `|t| < r`. `ω(t) = Ω(t,t)` is analytic on `U = (t₀, ρ₁)`, because `1 − I(t,t) = (1−t)·cubic(t) > 0` there (`analyticAt_omega`). Mathlib's identity theorem `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` gives `D = ω` on `U`.
- **First derivative instead of the second.** `D` is differentiable at `t₀`. Write `ω = B + u log u`, with `B` smooth near `t₀` and `u = 1 − I(t,t) = (1 − t)(t − t₀)Q(t)`, `Q(t₀) = 3t₀² − 2t₀ + 1 > 0`. The difference quotients of `D` and `B` at `t₀` converge. So `(1 − t)Q(t) log u(t)` converges as `t ↓ t₀`, and hence `log u(t)` converges. But `u(t) → 0⁺`, so `log u(t) → −∞`. Contradiction. The paper argues with `ω'' → +∞`; this is the same singularity seen one derivative earlier.

### 9.5 Files

| File | Content |
|---|---|
| `Liu/PowSeries2.lean` | `HasTaylorCoeffs`, `powser_eq_zero`, `taylorCoeffs_unique`, `hasSum_of_rows`, `hasTaylorCoeffs_swap`, `taylorCoeffs_symm` |
| `Liu/OExpand.lean` | `Omega`, the expansions for `|x|, |y| ≤ 1/4`, `Ocoef`, `hasTaylorCoeffs_Omega`, `taylorCoeffs_Omega_eq`, `Ocoef_symm` |
| `Liu/TheoremB.lean` | `Pgram`, `Ocoef_shift`, `Ocoef_section_coercive`, `Ocoef_section_pos`, `liuSection`, **`theoremB`**, **`theoremB_principal`** |
| `Liu/OValues.lean` | `Ocoef_values` |
| `Liu/Diverge.lean` | `cubic`, `cubic_root_unique`, `cubic_root_exists`, **`liuO_unbounded`**, **`liuO_not_summable`**, `liuO_diverge_of_gt` |
| `Liu/AuditTheoremB.lean` | `#print`, `#check`, and `#print axioms` for all 73 theorems and lemmas of the five files above |
| `Liu.lean`, `verify/build_lean.sh` | import and build the five files; run the new audit into `verify/lean_audit_theoremB.out` |

No existing file other than `Liu.lean` and `verify/build_lean.sh` was changed. Existing statements are unchanged.

### 9.6 Build and hygiene

- `verify/build_lean.sh` rebuilt the whole library from `LiuHead` up, one module at a time under a global lock (`flock`) and `systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0`, and ran all four audits. Exit status 0, no errors. It took 10 min 23 s of wall time, mostly waiting for the shared lock, which another agent's Kazazi replay was using; the script's own CPU time was 121 s.
- Warnings in the new files are only the deprecation notices for `if_pos`/`if_neg`, the same kind that `Tail.lean` already produces, and one unused `push_cast`.
- `python3 -I scripts/lean_forbidden.py lean` printed nothing and exited 0. The new files contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`.
- `verify/lean_audit.out`, `verify/lean_audit_measure.out` and `verify/lean_audit_coercive.out` were regenerated by the same run. Their axiom lines are unchanged, and `lean_audit.out` still ends with the head-matrix hash `1786655807363868939`.
- `liu-psd-hypothesis/paper/liu-psd.tex` was updated (abstract, Section 8.1 intro, new Section 8.3 "Theorem C and Proposition 6.1", the list of what is not formalized, Section 9, How to reproduce) and recompiled with `tectonic`. No errors and no overfull boxes. The only TeX warning is an underfull box (badness 1502) in the bibliography entry for Costa–Sadhu, which this change did not touch.

### 9.7 Exact `#print`, `#check` and `#print axioms` output (`verify/lean_audit_theoremB.out`)

```
def Liu.Omega : ℝ → ℝ → ℝ :=
fun x y =>
  x * y * (1 + (1 - x) * (1 - y)) * Real.log (1 - (x + y - x * y) / 2) +
    (1 - x * y * (1 + (1 - x) * (1 - y))) * Real.log (1 - x * y * (1 + (1 - x) * (1 - y)))
def Liu.HasTaylorCoeffs : (ℝ → ℝ → ℝ) → (ℕ → ℕ → ℝ) → Prop :=
fun F O => ∃ r, 0 < r ∧ ∀ (x y : ℝ), |x| < r → |y| < r → HasSum (fun p => O p.1 p.2 * x ^ p.1 * y ^ p.2) (F x y)
def Liu.liuSection : (ℕ → ℕ → ℝ) → (L : ℕ) → Matrix (Fin (L - 2)) (Fin (L - 2)) ℝ :=
fun O L => Matrix.of fun i j => O (↑i + 3) (↑j + 3)
def Liu.Ocoef : ℕ → ℕ → ℝ :=
fun m n => Wx m n + Pc m n + Gc m n
def Liu.Pgram : ℕ → ℕ → ℝ :=
fun m n =>
  ∑ K ∈ Finset.range (m + 1),
    ∑ i ∈ Finset.range K, gw K * ↑(K.choose (i + 1)) * γs (-1) K (i + 1) m * γs (-1) K (i + 1) n
def Liu.cubic : ℝ → ℝ :=
fun t => t ^ 3 - t ^ 2 + t + 1
@theoremB : ∀ {O : ℕ → ℕ → ℝ}, HasTaylorCoeffs Omega O → ∀ (L : ℕ), 3 ≤ L → (liuSection O L).PosDef
@theoremB_principal : ∀ {O : ℕ → ℕ → ℝ},
  HasTaylorCoeffs Omega O → ∀ (S : Finset ℕ), (∀ m ∈ S, 3 ≤ m) → (Matrix.of fun i j => O ↑i ↑j).PosDef
hasTaylorCoeffs_Omega : HasTaylorCoeffs Omega Ocoef
@taylorCoeffs_unique : ∀ {F : ℝ → ℝ → ℝ} {O O' : ℕ → ℕ → ℝ}, HasTaylorCoeffs F O → HasTaylorCoeffs F O' → O = O'
@taylorCoeffs_Omega_eq : ∀ {O : ℕ → ℕ → ℝ}, HasTaylorCoeffs Omega O → O = Ocoef
Ocoef_symm : ∀ (m n : ℕ), Ocoef m n = Ocoef n m
Ocoef_shift : ∀ (i j : ℕ), Ocoef (i + 3) (j + 3) = (if i = j then Dz i else 0) + Wz i j + Pgram (i + 3) (j + 3)
Ocoef_section_coercive : ∀ (N : ℕ) (v : ℕ → ℝ),
  49 / 100 * ∑ i ∈ Finset.range N, Dz i * v i ^ 2 ≤
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * Ocoef (i + 3) (j + 3) * v j
Ocoef_section_pos : ∀ (N : ℕ) (v : ℕ → ℝ),
  (∃ i < N, v i ≠ 0) → 0 < ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * Ocoef (i + 3) (j + 3) * v j
Ocoef_values : Ocoef 2 2 = 5 / 2 ∧ Ocoef 3 3 = 211 / 48 ∧ Ocoef 3 4 = -95 / 32 ∧ Ocoef 4 4 = 187 / 32
cubic_root_exists : ∃ t₀, cubic t₀ = 0 ∧ -11 / 20 < t₀ ∧ t₀ < -27 / 50
@cubic_root_unique : ∀ {a b : ℝ}, cubic a = 0 → cubic b = 0 → a = b
@liuO_unbounded : ∀ {O : ℕ → ℕ → ℝ},
  HasTaylorCoeffs Omega O → ∀ {t₀ : ℝ}, cubic t₀ = 0 → ∀ {ρ : ℝ}, |t₀| < ρ → ∀ (C : ℝ), ∃ m n, C < |O m n| * ρ ^ (m + n)
@liuO_not_summable : ∀ {O : ℕ → ℕ → ℝ},
  HasTaylorCoeffs Omega O →
    ∀ {t₀ : ℝ}, cubic t₀ = 0 → ∀ {ρ : ℝ}, |t₀| < ρ → ¬Summable fun p => O p.1 p.2 * ρ ^ p.1 * ρ ^ p.2
@liuO_diverge_of_gt : ∀ {O : ℕ → ℕ → ℝ},
  HasTaylorCoeffs Omega O →
    ∀ {ρ : ℝ},
      11 / 20 < ρ → (∀ (C : ℝ), ∃ m n, C < |O m n| * ρ ^ (m + n)) ∧ ¬Summable fun p => O p.1 p.2 * ρ ^ p.1 * ρ ^ p.2
'Liu.powser_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.taylorCoeffs_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasSum_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasTaylorCoeffs_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.taylorCoeffs_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.Omega_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.one_sub_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.Omega_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasSum_G_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.summable_tc_mul_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasSum_tc_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasSum_Wfull_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.phi_expand_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasSum_lc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasSum_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasSum_Frow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.lc_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.sh_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.tc0_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.Wall_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.summable_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasSum_F2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasSum_xyF' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.Pc_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasSum_Pc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.gw_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.gw_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.γs_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.γs_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.abs_γs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.γs_one_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.sum_choose_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.sum_γs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.gf_zero_out' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.sum_gf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasSum_gf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.abs_gf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.gf_one_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasSum_gw' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.abs_Ixy_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasSum_GI' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasTaylorCoeffs_Omega' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.taylorCoeffs_Omega_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.Ocoef_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.γs_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.Gc_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.gw_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.Ocoef_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.Pgram_eq_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.qf_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.Pgram_qf_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.E_section_coercive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.Ocoef_section_coercive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.Ocoef_section_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.theoremB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.theoremB_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.Ocoef_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.cubic_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.cubic_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.cubic_root_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.cubic_root_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.cubic_root_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.uD_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.Omega_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.AD_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.analyticAt_BD' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.analyticAt_omega' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.continuous_uD' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.hasSum_antidiag' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.mem_eball_of_abs_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.liuO_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.liuO_not_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.liuO_diverge_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All 73 `#print axioms` lines show exactly `[propext, Classical.choice, Quot.sound]`.

### 9.8 Still open

- REPORT.md's Hilbert–Schmidt tail estimate (paper, Lemma 5.1) and the Cauchy-estimate route. Lean uses the row-sum test instead (Section 8.2).
- Liu's Theorems 12 and 13, the repair proposition, and the remarks on Liu's formula (80) and code. *The repair proposition was formalized on 2026-11-28, in corrected form (Section 10).*
- Sections `[O]_{2≤m,n≤L}` that contain the row `m = 2`. Liu checked them numerically, and the paper checks `L = 41` exactly. Neither the paper nor Lean claims them for all `L`.
- The paper's growth figures for `[x^n y^n] G(I)` are computations, not formalized. Lean proves the unboundedness that they illustrate.

## 10. The repair proposition in Lean, and the second referee's findings (added 2026-11-28)

> Note added 2026-11-28: the repair for general laws is Thm 3.3 of an anonymous Zenodo note of 2026-08-14, doi:10.5281/zenodo.21938497, conditional there on a PSD statement for l² ≤ 123/500. This section formalizes the finitely supported version at l = 1. See the note at the top.

This section records the response to the second referee report, `review-2/REVIEW.md`. Part 1 is documentation (findings F1–F5). Part 2 formalizes the paper's repair proposition (Proposition `prop:repair`, Proposition 7.1 of the compiled PDF), which the referee found correct as a proof but not formalized.

### 10.1 The statement as printed is false; the corrected statement

The paper's statement was: for `f(x) = x x̄`, `c, β, q ∈ [0,1]` and a finite `A ⊂ [0,1]`, among pairs `(P₀,P₁)` of probability measures supported on `A` with `E_{q̄P₀+qP₁}[S] ≤ c`, the infimum of `J` is attained at a pair in which each of `P₀`, `P₁` has at most three atoms.

**This claims more than the proof gives.** The proof's first step, "the feasible set is compact … so the infimum is attained", needs the feasible set to be nonempty, and it can be empty. For `A = {1}` and `c = 1/2`, every probability measure on `A` has mean `1 > c`, so no pair is admissible and no infimum is attained. Lean proves that the printed statement is false (`not_repairAsPrinted`). It also proves that admissible pairs exist exactly when some `a ∈ A` has `a ≤ c` (`repair_feasible_iff`). The corrected statement adds this hypothesis, which in the paper reads `min A ≤ c` (`RepairStatement`, proved as `repair`). The paper was changed accordingly. The hypotheses `0 ≤ c ≤ 1` are not used. The weakening is only the nonemptiness that the proof already assumed silently. Nothing else in the statement was weakened.

Modelling choice: a probability measure supported on the finite set `A` is `Σ_{a∈A} p(a) δ_a`, so it is represented by its weight vector `p : A → ℝ` (`IsProb`: nonnegative, sum 1). "At most three atoms" is `∃ T : Finset A, T.card ≤ 3 ∧ ∀ a ∉ T, p a = 0`. "Weights chosen independently" means only that nothing links `p0` and `p1`, and nothing does. `J` is transcribed from the paper: `Jobj β q s p0 p1 = β̄ Ψ(q̄P₀+qP₁) + β(q̄Φ(P₀) + qΦ(P₁)) − ∫ h(s) d(q̄P₀+qP₁)`, with `Ψ(P) = ΣΣ p_i p_j h(s̄_i s̄_j)` and `Φ = Liu.Phi`. I checked it against Liu's (43) in the arXiv source: `β̄ E[h(S̄T̄)] + β E[h(Π_{S,R₂}(0,0))] − E[h(S)]`, with `S, T` i.i.d. from the mixture, and `P_{SR₂} = qP₁⊗P₁ + q̄P₀⊗P₀`.

### 10.2 Proof in Lean

It is the paper's argument, but it removes one atom at a time instead of using vertices of the polytopes `K_j`.

1. *A minimizer exists* (`exists_minimizer`). The admissible set is closed (`isClosed_feasible`) and lies in `[0,1]^A × [0,1]^A`, so it is compact. `J` is continuous (`continuous_Jobj`). It is nonempty by hypothesis.
2. *Choose a minimizer with the fewest atoms in total*, using `Nat.find`.
3. *Reduction step* (`reduce0`). Suppose `P₀` has at least four atoms. The vectors `(1, s_i, f(1−s_i)) ∈ ℝ³` over those atoms are linearly dependent, so there is a nonzero `v` supported on the atoms of `P₀` with `Σ v = Σ v s = Σ v f(s̄) = 0`. By `Jobj_line`, `τ ↦ J(P₀ + τv, P₁)` is a quadratic with leading coefficient `β̄ Ψ(q̄v) + β q̄ Φ(v)`.
   - `Φ(v) ≤ 0` is `negForm_nonneg`, that is, Hypothesis PSD.
   - `Ψ(q̄v) ≤ 0` is `Psi_nonpos`, which proves the needed half of the Alweiss–Huang–Sellke identity for finitely supported measures: with `x = s̄` and `Σ v x = 0`, `ΣΣ v_i v_j h(x_i x_j) = −ΣΣ v_i v_j G(x_i x_j) = −Σ_k (Σ_i v_i x_i^(k+2))² / ((k+2)(k+1)) ≤ 0`.
   - `β, q ∈ [0,1]` make the coefficients nonnegative.
   Since `Σ v = 0` and `v ≠ 0`, `v` has entries of both signs. Going in the direction in which the linear coefficient is `≤ 0`, to the end of the segment where some weight reaches 0 (`endpoint`), does not increase `J`. The new pair is still admissible, because `Σ v` and `Σ v s` vanish, so it is again a minimizer with fewer atoms. That contradicts step 2.
4. *The same for `P₁`*, by the symmetry `J(P₀,P₁; q) = J(P₁,P₀; 1−q)` (`swap_Jobj`, `swap_feasible`).

`repair_general` states the result for atoms `s : ι → ℝ` in `[0,1]` over any finite type, with repetitions allowed. `repair` specializes it to `ι = A`, `s = coercion`.

### 10.3 Files

| File | Content |
|---|---|
| `lean/Liu/Repair.lean` (new) | `Psi`, `mix`, `Jobj`, `RepairFeasible`, `AtMostThreeAtoms`, `RepairAsPrinted`, `RepairStatement`; `Psi_nonpos`, `dsum_line`, `Psi_line`, `Phi_line`, `Jobj_line`, `endpoint`, `swap_*`, `reduce0`, `isClosed_feasible`, `continuous_mix`, `continuous_dsum`, `continuous_Jobj`, `exists_minimizer`, `atMostThree_of_card`, **`repair_general`**, **`repair_feasible_iff`**, **`repair`**, **`not_repairAsPrinted`** |
| `lean/Liu/AuditRepair.lean` (new) | `#print` of the definitions, `#check` and `#print axioms` of the main results and lemmas |
| `lean/Liu.lean` | adds `import Liu.Repair` |
| `verify/build_lean.sh` | builds `Liu.Repair`; runs the new audit into `verify/lean_audit_repair.out` |
| `verify/check_frankl7.py`, `verify/check_frankl7.out` (new) | exact transcription of Liu's `frankl7.m` (finding F4) |

No existing Lean statement or proof was changed. `lean/LiuHead.lean` changed in its header comment only.

### 10.4 Build and hygiene

All Lean commands ran from `lean/` under a global lock (`flock`) and `systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0`, with `PATH=$HOME/.elan/bin:$PATH`.

- `lake env lean -o .lake/build/lib/lean/Liu/Repair.olean -i … Liu/Repair.lean`: exit 0, no errors and no warnings.
- `lake env lean -o .lake/build/lib/lean/Liu.olean -i … Liu.lean`: exit 0.
- `lake env lean Liu/AuditRepair.lean > ../liu-psd-hypothesis/verify/lean_audit_repair.out`: exit 0. Every axiom line is `[propext, Classical.choice, Quot.sound]`.
- `lake env leanchecker Liu.Repair`: exit 0, no output.
- `verify/build_lean.sh` (whole library from `LiuHead` up, then all five audits): exit 0, 2 min 16 s wall time. The four older audit outputs came out byte-identical to the versions before this change, and `lean_audit_repair.out` came out identical to the separate run above.
- `python3 -I scripts/lean_forbidden.py lean`: no output, exit 0. `Repair.lean` and `AuditRepair.lean` contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque` or `set_option`.

One development note: the first version of `exists_minimizer` hit the 200000-heartbeat limit, because it applied an `IsMinOn` hypothesis directly to a membership proof, which forces `whnf` through the filter definitions. Rewriting it with `isMinOn_iff` fixed this. No `maxHeartbeats` option is used.

### 10.5 Exact `#print`, `#check` and `#print axioms` output (`verify/lean_audit_repair.out`)

```
def Liu.Psi.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → (ι → ℝ) → ℝ :=
fun {ι} [Fintype ι] s p => ∑ i, ∑ j, p i * p j * h ((1 - s i) * (1 - s j))
def Liu.Phi.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → (ι → ℝ) → ℝ :=
fun {ι} [Fintype ι] s p => ∑ i, ∑ j, p i * p j * h (Pi00 (s i) (s j))
def Liu.Pi00 : ℝ → ℝ → ℝ :=
fun s t => (1 - s) * (1 - t) + f (1 - s) * f (1 - t)
def Liu.f : ℝ → ℝ :=
fun x => x * (1 - x)
def Liu.h : ℝ → ℝ :=
fun t => -t * Real.log t - (1 - t) * Real.log (1 - t)
def Liu.mix.{u_1} : {ι : Type u_1} → ℝ → (ι → ℝ) → (ι → ℝ) → ι → ℝ :=
fun {ι} q p0 p1 i => (1 - q) * p0 i + q * p1 i
def Liu.Jobj.{u_1} : {ι : Type u_1} → [Fintype ι] → ℝ → ℝ → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ :=
fun {ι} [Fintype ι] β q s p0 p1 =>
  (1 - β) * Psi s (mix q p0 p1) + β * ((1 - q) * Phi s p0 + q * Phi s p1) - ∑ i, mix q p0 p1 i * h (s i)
def Liu.IsProb.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → Prop :=
fun {ι} [Fintype ι] p => (∀ (i : ι), 0 ≤ p i) ∧ ∑ i, p i = 1
def Liu.RepairFeasible.{u_1} : {ι : Type u_1} → [Fintype ι] → ℝ → ℝ → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Prop :=
fun {ι} [Fintype ι] c q s p0 p1 => IsProb p0 ∧ IsProb p1 ∧ ∑ i, mix q p0 p1 i * s i ≤ c
def Liu.AtMostThreeAtoms.{u_1} : {ι : Type u_1} → (ι → ℝ) → Prop :=
fun {ι} p => ∃ T, T.card ≤ 3 ∧ ∀ i ∉ T, p i = 0
def Liu.RepairAsPrinted : Prop :=
∀ (c β q : ℝ),
  0 ≤ c →
    c ≤ 1 →
      0 ≤ β →
        β ≤ 1 →
          0 ≤ q →
            q ≤ 1 →
              ∀ (A : Finset ℝ),
                (∀ a ∈ A, 0 ≤ a ∧ a ≤ 1) →
                  ∃ p0 p1,
                    RepairFeasible c q (fun a => ↑a) p0 p1 ∧
                      AtMostThreeAtoms p0 ∧
                        AtMostThreeAtoms p1 ∧
                          ∀ (p0' p1' : ↥A → ℝ),
                            RepairFeasible c q (fun a => ↑a) p0' p1' →
                              Jobj β q (fun a => ↑a) p0 p1 ≤ Jobj β q (fun a => ↑a) p0' p1'
def Liu.RepairStatement : Prop :=
∀ (c β q : ℝ),
  0 ≤ c →
    c ≤ 1 →
      0 ≤ β →
        β ≤ 1 →
          0 ≤ q →
            q ≤ 1 →
              ∀ (A : Finset ℝ),
                (∀ a ∈ A, 0 ≤ a ∧ a ≤ 1) →
                  (∃ a ∈ A, a ≤ c) →
                    ∃ p0 p1,
                      RepairFeasible c q (fun a => ↑a) p0 p1 ∧
                        AtMostThreeAtoms p0 ∧
                          AtMostThreeAtoms p1 ∧
                            ∀ (p0' p1' : ↥A → ℝ),
                              RepairFeasible c q (fun a => ↑a) p0' p1' →
                                Jobj β q (fun a => ↑a) p0 p1 ≤ Jobj β q (fun a => ↑a) p0' p1'
repair : RepairStatement
not_repairAsPrinted : ¬RepairAsPrinted
@repair_feasible_iff : ∀ {c q : ℝ},
  0 ≤ q → q ≤ 1 → ∀ (A : Finset ℝ), (∃ p0 p1, RepairFeasible c q (fun a => ↑a) p0 p1) ↔ ∃ a ∈ A, a ≤ c
@repair_general : ∀ {ι : Type u_1} [inst : Fintype ι] {c β q : ℝ} {s : ι → ℝ},
  (∀ (i : ι), 0 ≤ s i ∧ s i ≤ 1) →
    0 ≤ β →
      β ≤ 1 →
        0 ≤ q →
          q ≤ 1 →
            (∃ p0 p1, RepairFeasible c q s p0 p1) →
              ∃ p0 p1,
                RepairFeasible c q s p0 p1 ∧
                  AtMostThreeAtoms p0 ∧
                    AtMostThreeAtoms p1 ∧
                      ∀ (p0' p1' : ι → ℝ), RepairFeasible c q s p0' p1' → Jobj β q s p0 p1 ≤ Jobj β q s p0' p1'
@Psi_nonpos : ∀ {ι : Type u_1} [inst : Fintype ι] (s v : ι → ℝ),
  (∀ (i : ι), 0 ≤ s i ∧ s i ≤ 1) → ∑ i, v i = 0 → ∑ i, v i * s i = 0 → Psi s v ≤ 0
@Jobj_line : ∀ {ι : Type u_1} [inst : Fintype ι] (β q : ℝ) (s p0 p1 w : ι → ℝ),
  ∃ B,
    ∀ (τ : ℝ),
      Jobj β q s (fun i => p0 i + τ * w i) p1 =
        Jobj β q s p0 p1 + τ * B + τ ^ 2 * (((1 - β) * Psi s fun i => (1 - q) * w i) + β * ((1 - q) * Phi s w))
@reduce0 : ∀ {ι : Type u_1} [inst : Fintype ι] {c β q : ℝ} {s p0 p1 : ι → ℝ},
  (∀ (i : ι), 0 ≤ s i ∧ s i ≤ 1) →
    0 ≤ β →
      β ≤ 1 →
        q ≤ 1 →
          RepairFeasible c q s p0 p1 →
            (∀ (p0' p1' : ι → ℝ), RepairFeasible c q s p0' p1' → Jobj β q s p0 p1 ≤ Jobj β q s p0' p1') →
              3 < {i | p0 i ≠ 0}.card →
                ∃ p0',
                  RepairFeasible c q s p0' p1 ∧
                    (∀ (p0'' p1'' : ι → ℝ), RepairFeasible c q s p0'' p1'' → Jobj β q s p0' p1 ≤ Jobj β q s p0'' p1'') ∧
                      {i | p0' i ≠ 0}.card < {i | p0 i ≠ 0}.card
@exists_minimizer : ∀ {ι : Type u_1} [inst : Fintype ι] {c β q : ℝ} {s : ι → ℝ},
  (∃ p0 p1, RepairFeasible c q s p0 p1) →
    ∃ p0 p1,
      RepairFeasible c q s p0 p1 ∧
        ∀ (p0' p1' : ι → ℝ), RepairFeasible c q s p0' p1' → Jobj β q s p0 p1 ≤ Jobj β q s p0' p1'
'Liu.repair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.not_repairAsPrinted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.repair_feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.repair_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.Psi_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.Jobj_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.reduce0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.exists_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.isClosed_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Liu.continuous_Jobj' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 10.6 Documentation changes (findings F1–F5 of `review-2/REVIEW.md`)

- **F1, paper Section 7.1.** The example `δ_{x=0.5} − δ_{x=0}` with value `−0.62109` had the wrong sign: in the paragraph's convention it is `Φ(δ,δ) = +0.62109`. It is replaced by `δ_{x=0.9} − δ_{x=0.3}`, with `Φ(δ,δ) = h(I(.9,.9)) + h(I(.3,.3)) − 2h(I(.9,.3)) = −0.3339583…`. I recomputed this with my own one-line script (`−0.3339583113917972`); it agrees with `check_paper_numbers.py`, which prints `−Φ = 0.33396`.
- **F2.** "Not equivalent to the hypothesis" is replaced in the abstract, in Section 1.2, in the heading of Section 6.1 and in the sentence after Proposition 6.1. The new wording says that the hypothesis does not follow from the matrix statement by term-by-term integration, because the series diverges on part of `[0,1]²`.
- **F3, bibliography.** I checked each entry against the source myself on 2026-11-28; the downloads are not kept in the repository.
  - AHS is now *Improved lower bound for Frankl's union-closed sets conjecture*, Electron. J. Combin. 31(3) (2024), P3.35, doi:10.37236/12232. Crossref gives this title, volume 31, issue 3, article P3.35 and authors Alweiss, Huang, Sellke. The entry also cites arXiv:2211.11731, with the v1 title. The citation "[AHS, Lemma 6]" is marked as using arXiv numbering, as in Liu.
  - CS keeps the arXiv title *Beyond Liu's 0.382709 threshold for the union-closed sets conjecture*. The arXiv API gives this title, the authors Costa and Sadhu, and the date 2026-10-01. The Zenodo record is listed separately with its own title, *Near-optimal mean-weighted product bounds for the union-closed sets conjecture*. The Zenodo API gives this title, the creators Costa and Sadhu, the date 2026-09-07 and doi:10.5281/zenodo.22640479.
- **F4, paper Section 7.2.** "We did not re-examine the code" is replaced by facts I checked myself.
  - I read the referee's download `review-2/dl-code/frankl7.m` (sha256 `d48149ba…f08d4`, 51 lines) and transcribed it literally into exact arithmetic (`verify/check_frankl7.py`).
  - `B`/`D` implement (80) as printed: `D` equals the coefficient array of `log(1 − f(x)f(y))` for `1 ≤ m,n ≤ 27`, and not that of `log(1 − I)`. `C` is the coefficient array of `log(1 − (x+y−xy)/2)`. The array `O` is assembled as `I·C + (1−I)·D`.
  - `Dim=27`, with comments `%90;%60;`. The tested block is `O(3:Dim,3:Dim)`, that is, `3 ≤ m,n ≤ 27`. Liu's text says `2 ≤ m,n ≤ L`, `L = 29`.
  - The block differs from the true `[O_mn]_{3..27}` in 337 of 625 entries. Exact LDLᵀ shows that both the block and the true section are positive definite.
  The output of `check_frankl7.py` is:
  ```
frankl7.m block O(3:Dim,3:Dim), Dim=27: size 25 x 25
entries differing from true [O_mn]_{3<=m,n<=27}: 337 / 625
D == [x^m y^n] log(1 - f(x)f(y)), 1<=m,n<=27: True
D == [x^m y^n] log(1 - I),        1<=m,n<=27: False
C == [x^m y^n] log(1 - u),        1<=m,n<=27: True
frankl7.m block positive definite (exact LDL^T): True
true [O_mn]_{3..27} positive definite (exact LDL^T): True
true O_22, O_33, O_34, O_44: 5/2 211/48 -95/32 187/32
  ```
- **F5, stale text.**
  - `REPORT.md` has a dated note (2026-11-28) after its date line. It lists the four superseded statements: "not formalized: Steps 1, 2, 5"; "Theorem 12 … now rigorous"; "row `m = 2` involves `log 2`"; "[O] PSD … a sufficient form". The rest of the report is unchanged.
  - `lean/LiuHead.lean`'s header comment states the reported axioms and says that the link to the mathematics is proved in `Liu/Head.lean`, `Liu/HeadData.lean` and `Liu/HeadPSD.lean`. It also says that `tail1`/`tail2` are no longer used. Only the comment changed.
  - Section 7.5 above is updated for the lakefile and the formalized items.
- **Paper, other changes.** The repair proposition now reads "with `min A ≤ c`", with a paragraph explaining the hypothesis, the counterexample and the Lean route. The abstract, Section 1.4, the list of what is formalized, the new Section 8.4 "Proposition 7.1", the "What is not formalized" list, "How to reproduce" and the limitations are updated. The Unicode characters `β` and `∉` were added for the Lean listings.
  - `cd liu-psd-hypothesis/paper && ~/.local/bin/tectonic -X compile liu-psd.tex` reports no errors and no overfull boxes.
  - The TeX warnings left are underfull boxes: badness 1502 in the Costa–Sadhu bibliography entry, which was already present, and an underfull `\vbox` (badness 1132) at a page break in Section 7.

### 10.7 Still open

- Liu's Theorems 12 and 13. The passage from finitely supported to general `(P₀,P₁)` in the repair is not proved; Liu only sketches it. The 11-parameter minimization has not been attempted.
- The full Alweiss–Huang–Sellke identity (equality, general measures) is not formalized. Only the inequality for finitely supported measures that the repair needs is formalized.
- The gap in Liu's Theorem 12 (the indefiniteness numbers) and the remarks on formula (80) and on Liu's code are exact or floating-point computations, not Lean.
- `README.md` (top level) still describes the Liu work as "finite part in Lean"; it was not edited.
