# Referee report 2: claimed proof of Liu's positive-semidefiniteness hypothesis

> **Notes added 2026-11-28.** (1) This report was written by an AI referee agent (a Claude model, Anthropic) that did not produce the work it reviews. No human mathematician has checked the work, and it has not been peer reviewed. (2) Paths refer to the author's working directory before the consolidation into this repository: `../uc/REPORT.md` is now `../REPORT.md`, `../uc/liu/*.py` is `../liu/`, and `../uc/lean/LiuHead.lean` is `lean/LiuHead.lean` at the repository root.

Date: 2026-11-27. Object: `../uc/REPORT.md`, Part A (Theorems 1, 2 and the Corollary), with `../uc/liu/*.py` and `../uc/lean/LiuHead.lean`.
All referee code is in this directory and imports nothing from the files under review.

## Verdict

**CORRECT.** The report proves exactly the statement that Liu calls the positive-semidefiniteness hypothesis (arXiv:2306.08824v1, Section V-A), and in fact a stronger one. I found no error in the proof and no unjustified step that matters. I found five inaccuracies in the surrounding remarks (Section 6 below); none affects Theorem 1.

Scope of the verdict: Part A only. I did not review Parts B and C of the report.

## 1. What Liu's hypothesis says, and what is proved

I downloaded arXiv:2306.08824v1 (the only arXiv version) and read Sections II (Example 5), IV and V.

| Item | Liu | Report | Match |
|---|---|---|---|
| Kernel | `Π_{s,t}(0,0) = s̄t̄ + f(s̄)f(t̄)`; with `x = s̄`, `I = xy + f(x)f(y)` | `I = xy + x x̄ y ȳ = xy(1 + x̄ȳ)` | yes |
| Instance | Section V: "a basic instance of Example 5, `f(x) = x x̄`"; Section V-A: "For `l = 1`, we verify the positive semidefiniteness … numerically" | `f(x) = x(1−x)`, that is `l = 1`, `p(x) = 1 − x` | yes |
| Form and sign | `µ ↦ −∫∫ h(Π) µ(ds)µ(dt)` positive semidefinite | `−∫∫ h(I) dµdµ ≥ 0` | yes |
| Subspace | "codimension-2 subspace specified by (48)–(49)": differences of probability measures with `E[S]` and `E[f(S̄)]` fixed. In the proof of Lemma 11 and before (78): `∫dµ = ∫x dµ = ∫x² dµ = 0` | signed measures with `M_1 = M_2 = 0`; `M_0 = 0` is not needed | report's space contains Liu's |
| Logarithm | natural in the text; `frankl3.m` uses `log2` | natural | irrelevant (positive factor) |
| Matrix form | "`[O_{mn}]_{m,n≥3}` is a positive semidefinite matrix", `O` = Taylor coefficients of the integrand of (78) | Theorem 2: every finite section is positive definite | yes |
| Family | Lemma 11 is stated for `f = l·x·p(x)`, `p(1) = 0`, `l` small, and is **proved** by Liu. The hypothesis is the single case `l = 1`, `p = 1 − x` | only that single case | yes |

Liu's own grid check (`frankl3.m`, fetched from his page) projects out the columns `1`, `s`, `s(1−s)` and uses the kernel `h(s̄t̄ + s s̄ t t̄)`. That is the same form on the same subspace.

So the report covers Liu's hypothesis exactly. It does not extend Lemma 11 to other `p` or to `l` between "small" and 1, and it does not claim to.

Not checked by me: the CISS 2024 proceedings version of Liu's paper.

## 2. Independent re-derivation (exact arithmetic)

Script `ref_exact.py`, output `out_exact.txt`. Rationals via python-flint.

| Check | Result |
|---|---|
| Brute-force bivariate Taylor expansion of Liu's integrand (78) to degree 41 | `O[3][3] = 211/48`, `O[3][4] = −95/32`, `O[4][4] = 187/32`; same values as the report |
| My series for `W_{mn} = [a^m b^n] φ((1−a)(1−b))` against both closed formulas of Step 3 | equal for `2 ≤ m,n ≤ 41` |
| Theorem 2 identity `O_{mn} = W_{m−1,n−1} + δ_{mn}/(m(m−1)) + Gram_{mn}` | holds for `3 ≤ m,n ≤ 41` (the report checked `< 16`) |
| Head `(½D + W)_{2≤m,n<40}`: my LDLᵀ, and all 38 leading minors by exact determinants | all positive; smallest scaled pivot 0.453253 |
| Closed form of `S(K)` | `S(K) − S(K+1) = K(K+1)x₀^K` exactly for `K < 200` |
| Constants | `B = 169/25`, `M = 7092/175`; `ε₁² ≤ 9.0591·10⁻⁵ ≤ 10⁻⁴`, `ε₂² ≤ 8.508·10⁻¹⁴` for `L = 40` |
| Liu's sections `[O]_{3≤m,n≤41}` and `[O]_{2≤m,n≤41}` | both positive definite (exact LDLᵀ) |

I also re-derived the decomposition of Step 1 by hand:

- `I log I = I log x + I log y + xy·w + xy·φ(w)` with `w = x̄ȳ`, because `(1+w)log(1+w) = w + φ(w)`.
- `(1−I)log(1−I) = −I + G(I)`, and `G(I) − G(xy) = Σ_k Σ_{i=1..k} C(k,i) (x^k x̄^i)(y^k ȳ^i)/(k(k−1))`.
- The discarded terms vanish under `M_1 = M_2 = 0` alone: `I(x,·) ∈ span{y, y²}`, and `x log x`, `x x̄ log x` are bounded.
- The Gram series converges uniformly: its tail after `N` is at most `Σ_{k>N} 1/(k(k−1)) = 1/N`, since `0 ≤ I ≤ 1`.

Lemma 2 (holomorphy of `F` on the bidisc of radius `√2`) is correct; I checked the algebra. Numerically, on the torus of radius `r` the value `1 + q` first reaches the cut at `r ≈ 1.4142` (`out_numeric.txt`, block 7).

The Cauchy bound is valid but very loose. The true maximum of `|F|` on the torus `r = 7/5` is about 7.16, against `M = 40.53`. The true `‖X_{HT}‖²` is about `1.3·10⁻¹⁵`, against the bound `9.06·10⁻⁵`.

**The tail for all block sizes.** The argument splits the index set once, into `H = {2..39}` and the whole infinite tail `T = {m ≥ 40}`. The Hilbert–Schmidt bounds are sums over all of `T`, so they dominate every finite truncation. No per-size check is missing.

**Passage to the limit.** `Σ_{m,n} |E_{mn}| |M_{m+1}| |M_{n+1}| ≤ ‖µ‖² (Σ D_m + M Σ (5/7)^{m+n}) < ∞`, so the truncated quadratic forms converge to `Q*(µ)`.

## 3. Adversarial numerics on the final inequality

Script `ref_numeric.py`, output `out_numeric.txt`. These test the inequality on Liu's kernel directly, not through the report's decomposition. For a node set, I minimise `L/R` over all weights with `M_1 = M_2 = 0`, where `L = −ΣΣ c_i c_j h(I(x_i,x_j))` and `R = Σ_{k≥3} M_k²/(k(k−1))`. This is a generalised eigenvalue problem, solved at 60 to 120 digits.

| Family | Smallest `L/R` |
|---|---|
| Uniform and Chebyshev grids, 12 to 14 nodes | 1.021 |
| Clusters at 1 (spacing `10⁻³`, `10⁻⁶`, `2⁻ʲ`, with an atom at 1) | 1.0000003 |
| Clusters at 0 | 1.186 |
| Clusters at 0.5 and at 0.69 (large high-order moments) | 1.171 |
| 60 random node sets, 4 to 11 atoms | 1.000077 |
| Nelder–Mead over node positions, 3 to 6 atoms | 1.0000072 |
| All 2300 three-atom measures on a grid of step 0.04 | 1.031 |

The claimed bound is 0.49. No violation was found. The infimum seen is 1, approached by measures concentrated near `x = 1`. This suggests the sharp constant is 1, which the report does not claim and I did not prove.

For comparison, the bottom of the spectrum of `1 + X` is 0.828460 (sections of size 10 to 128, and by exact bisection on the head). So `Q*` alone gives at most 0.8285, and 0.49 is a safe constant.

**Measures to matrix, and behaviour at `x, y → 1`** (`ref_extra.py`, `out_extra.txt`):

- With atoms at 1 and at 0 and only `M_1 = M_2 = 0` imposed, `L − (Q* + Gram)` truncated at `K` is 0.1024, 0.0256, 0.0064 for `K` = 100, 400, 1600. This is the expected `O(1/K)` positive tail. Away from 1 the identity holds to `10⁻⁴⁸`.
- The report never expands the full integrand in monomials. It expands only `F`, which is holomorphic beyond the unit bidisc, and `G(xy)`. The part with the logarithmic singularity at `I → 1` is kept as a sum of squares of `∫x^k x̄^i dµ`. This is what makes the interchange of sum and integral legitimate.
- Liu's monomial series `Σ O_{mn} x^m y^n` does **not** converge on `[0,1]²`. The coefficient `[x^n y^n] G(I)` is `6.9·10²`, `2.2·10⁷`, `1.6·10¹²`, `1.5·10¹⁷` for `n` = 10, 20, 30, 40. So "`[O_{mn}]_{m,n≥3}` positive semidefinite" does not by itself imply the statement about measures. Theorem 1 does not use that implication, so the proof is unaffected.

## 4. Lean

`lake env lean ../uc/lean/LiuHead.lean` in `lean-a` (Lean 4.35.0) compiles in 44 s with no errors.

- No `sorry`, no `native_decide`, no `axiom`. All four theorems are `decide +kernel`.
- Axioms printed: `propext`, `Classical.choice`, `Quot.sound` for `head_pd` and `head_symm`; none for `tail1`, `tail2`.
- `lean_matrix_check.py`: the Lean integer matrix `B m n` equals `c_m c_n (½ D_m δ_{mn} + W_{mn})` with my own `W`, for `2 ≤ m,n < 40`. Lean's `elim` is Bareiss elimination; its pivots equal the 38 leading principal minors, all positive.

What Lean establishes: finite arithmetic only. The step "symmetric with positive leading minors implies positive definite" and all of Steps 1, 2, 5 are not formalised, as the report says.

One precision: Lean's `tail1`, `tail2` give only `ε₁², ε₂² ≤ 1/4`. With the head this yields the form `≥ 0`, which is Liu's hypothesis. The constant 49/100 needs `ε₁² ≤ 10⁻⁴`, which is checked in exact Python arithmetic (confirmed by me), not in Lean.

## 5. Prior art (searched 2026-11-27)

No proof, refutation or discussion of a proof found.

- arXiv has only v1 of Liu's paper; the abstract still says "under numerically verified hypotheses".
- Semantic Scholar lists 14 citing papers. None is about this hypothesis by title. The two relevant ones:
  - Costa–Sadhu, arXiv:2610.02295 (1 Oct 2026; Zenodo 7 Sep 2026). I searched the full HTML text: no occurrence of "semidefinite", "PSD", "Lemma 11" or "Theorem 12". They prove `c_UC ≥ c_L` and `≥ 0.3828852549667978` from pointwise two-variable inequalities, bypassing the hypothesis.
  - Jiang, arXiv:2609.08291: mentions Liu's value "under numerically verified hypotheses" only.
- Public research logs (wustep/maths `ATTACK.md`; another GitHub reference note on Liu's paper) call the PSD statement unproved.
- Three web searches for a proof returned nothing further. Zenodo records could not be fetched by script; I relied on search results for them.

I cannot exclude an unindexed or very recent proof.

## 6. Inaccuracies in the report (none affects Theorem 1)

1. **Row `m = 2` of `O`.** The remark that its "entries involve `log 2`" is wrong. The `log 2` terms cancel in the integrand of (78); for example `O[2][2] = 5/2`, `O[2][3] = −19/8`. Liu's sentence about `[O]_{2≤m,n≤L}` is therefore a statement about a rational matrix. I verified it exactly for `L = 41`; the report does not prove it for all `L`, and the hypothesis does not need it.
2. **"Liu gives the matrix condition as a sufficient form."** As shown in Section 3, the sufficiency is not justified in Liu's paper because the monomial series diverges on part of `[0,1]²`. The report should say that Theorem 1 is the hypothesis and Theorem 2 is a separate statement about Liu's matrix.
3. **Liu's formula (80) is not the coefficient of `log(1 − I)`.** As printed, and as coded in `frankl7.m`, it gives the coefficients of `log(1 − xy x̄ȳ)`: at `(1,1)` it gives `−1`, the true value is `−2` (`liu80_check.py`). Liu's matrix experiment was therefore run on a different matrix (337 of 625 entries differ for `3 ≤ m,n ≤ 27`; both matrices are positive definite there, `liu_code_matrix.py`). The report uses the true expansion of (78), which is the right reading, but does not mention the discrepancy.
4. **"Any `L ≥ 28` works."** True for positivity (`ε₁ ≤ 0.384 < 1/2`), not for the constant 49/100, which needs `L = 40`.
5. **Assessment, "Theorem 12 … is now rigorous for `f = x x̄`".** This is an overclaim, for a reason in Liu's paper, not in the report. Theorem 12 applies Lemma 11 to the functional `q̄·Φ(P₀) + q·Φ(P₁)` under constraints (76)–(77), which fix only the moments of the mixture `q̄P₀ + qP₁`. A perturbation `(δ₀, δ₁)` with `q̄δ₀ + qδ₁ = 0` is admissible, and `δ₀` need only have total mass 0. On that larger space the form is indefinite: for `µ = δ_{0.7} − δ_{0.1}`, `−∫∫h(I)dµdµ = −0.181` (`out_extra.txt`, block iii). So for `0 < q < 1` the objective is not concave on the constraint set as described, for any `l`. This is my reading of Liu's proof and I did not try to repair it. Fixing the two moments of each component separately would restore concavity but gives independent weights in `P₀` and `P₁` (11 parameters instead of 9).

## 7. Significance

Modest.

- It settles one of the two numerical hypotheses of Liu's Theorem 13, and gives Lemma 11 at `l = 1`, `p = 1 − x` with strict concavity and an explicit constant.
- It does not change any bound for the union-closed conjecture. Theorem 13 still needs the global-minimiser hypothesis of Section V-B, and its constant `c' ≈ 0.382709` has been proved and exceeded unconditionally by Costa–Sadhu by another route.
- Item 5 above means the hypothesis may not even be the only analytic gap between Lemma 11 and Liu's 9-dimensional problem.
- The technique (drop a Gram term, then geometric decay of an explicit Taylor matrix against a `1/m²` diagonal, then a finite exact check) is clean and should apply to other `f`.

## 8. Files

| File | Content |
|---|---|
| `ref_exact.py`, `out_exact.txt` | exact re-derivation: `O`, `W`, identity, head, tail constants |
| `ref_numeric.py`, `out_numeric.txt` | adversarial tests of the inequality; spectrum of `1 + X`; sup of `|F|` |
| `ref_extra.py`, `out_extra.txt` | convergence with atoms at 0 and 1; divergence of Liu's monomial series; form on `{M_0 = 0}` |
| `lean_matrix_check.py` | Lean matrix against referee coefficients; Bareiss pivots against minors |
| `liu80_check.py`, `liu_code_matrix.py` | Liu's printed (80) and `frankl7.m` against the true expansion |
| `dl/` | downloaded sources: Liu's paper and Matlab files, Costa–Sadhu HTML, Jiang PDF, citation list |
| `venv/` | Python environment (numpy, scipy, mpmath, sympy, python-flint) |
