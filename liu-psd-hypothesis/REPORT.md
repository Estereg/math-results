# Open items around the union-closed sets conjecture: one resolved, one re-confirmed

Date: 2026-11-27. All computations that a proof relies on are exact (rationals / integers); floating point appears only in sanity checks, and is labelled as such.

> **Use of AI and review status (note added 2026-11-28).** This report was produced by an AI system (a Claude model, Anthropic), directed by the repository owner, like everything in this folder. The work has been reviewed only by AI referee agents (`referee/`, `review-2/`). No human mathematician has checked it, and it has not been peer reviewed. See [`README.md`](README.md).

> **Note added 2026-11-28: superseded statements.** This report is kept as written on 2026-11-27. The current account is `liu-psd-hypothesis/paper/liu-psd.tex` and `VERIFICATION.md` (Sections 7–10). A second referee report, `review-2/REVIEW.md` (finding F5), found the following statements out of date or wrong:
>
> - **Section 4: "Not formalized in Lean: Steps 1, 2 and 5".** Superseded. The whole proof is now formalized in Lean 4 with Mathlib (library `lean/Liu/`), for all finite signed Borel measures on `[0,1]`. This includes the step from successful elimination to positive semidefiniteness (`elim_psd`, `head_psd`), and the constant 49/100, strict positivity and the zero set (`coercivity`, `strictPositivity`, `zeroSet`).
> - **Section 7: "Liu's cardinality reduction (Theorem 12, three atoms per component) is now rigorous".** Wrong. The proof of Liu's Theorem 12 has a gap for mixture weights `0 < q < 1` that the hypothesis does not close (paper, section "Remarks on Liu's paper"). What is proved is a repaired reduction in the finitely supported case, with independently chosen weights for each component: 11 parameters instead of Liu's 9. It needs the extra hypothesis that some admissible pair exists, which the paper's first statement omitted. It is formalized in `lean/Liu/Repair.lean` (`VERIFICATION.md` Section 10).
> - **Section 3, Remarks: "Row `m = 2` ... its entries involve `log 2`".** Wrong. Row 2 is rational; for example, `O_22 = 5/2` (`Ocoef_values` in Lean).
> - **Paths.** File paths in this report refer to the author's working directory before the consolidation into this repository. `papers/`, `problems/union-closed/ATTACK.md`, the Part B programs (`luraz.py`, `isl_closure.py`, `luraz_crosscheck.py`, `isl_out.txt`, `isl_pieces.txt`) and `venv/` are not in this repository. The Part A scripts are in `liu/`.
> - **Section 2: "`[O_{mn}]_{m,n≥3}` positive semidefinite" as "a sufficient form".** Imprecise. Positive semidefiniteness of `[O]` does not give the hypothesis by term-by-term integration, because the monomial series diverges on part of `[0,1]²` (`liuO_not_summable`). Both statements are now proved, separately.

> **Note added 2026-11-28: prior work.** A literature audit ([`review-lit/REVIEW.md`](review-lit/REVIEW.md)) found an anonymous, unrefereed Zenodo note of 2026-08-14, [doi:10.5281/zenodo.21938497](https://doi.org/10.5281/zenodo.21938497) (source: github.com/ipitchford/frankl-concavity-obstruction), that this report does not cite.
>
> - **Theorem 12.** Its Thm 2.2 shows the gap in the proof of Liu's Theorem 12, for p(x) = 1 − x and every 0 < l ≤ 1. It was the first to do so. Our account of the gap, which uses a different direction, is an independent confirmation.
> - **The repair.** Its Thm 3.3 gives the repaired reduction, with independently weighted components and 11 parameters, for general laws. It is conditional on a PSD statement that the note proves only for l² ≤ 123/500. With our Theorem 1 (the paper's Theorem A), it holds at l = 1. Our contribution there is the Lean formalization of the finitely supported version, and the hypothesis that version needs.
> - **Section 3, Remarks.** "The new ingredients are: discarding `G(I) − G(xy)` as a Gram term". Not new: the note's Thm 4.1 starts with the same step (its (4.1)) and proves a coercive bound of the same type for l² ≤ 123/500. It does not reach l = 1. The other ingredients listed there are not in the note.
> - **Section 1 and Section 7.** The constant of Liu's Theorem 13 was first proved by S. Costa alone (Zenodo, doi:10.5281/zenodo.22072655, 2026-08-23), before Costa–Sadhu.
>
> The paper, `README.md` and `VERIFICATION.md` now give this credit.

## 0. Summary

| | Statement | Outcome | New? |
|---|---|---|---|
| **A (main)** | Liu's *positive-semidefiniteness hypothesis* (arXiv:2306.08824, Section V-A), one of the two hypotheses on which his Theorem 13 is conditional | **Proved** (Theorems 1 and 2 below), with a quantitative lower bound | No prior proof found |
| B (secondary) | Lu–Raz Conjecture 3 (arXiv:2405.10639): `|cl(S)| = 23/32 n² + 35/8 n − 21` for `x ≥ 5` | **Confirmed** for all `x ≥ 3` by an independent method | **Not new**: a public proof claim with a Lean development dates from 2026-10-23 |
| C (side remark) | Sawin's Question 9 (arXiv:2211.11504) | Shown **equivalent to Frankl's conjecture** (so excluded as a target) | Appears new, given the campaign's Theorem A |

Frankl's conjecture itself is not touched by any of this.

## 1. Candidates harvested

Sources: the 13 local texts, plus arXiv 2302.12276, 2312.14743, 2601.19327, 2412.18622, 2412.03862, 2412.03863, 2212.09279, 2208.03803, 1512.00083, 2201.11484, 2405.10639, 2503.00277 (downloaded to `papers/`).

| # | Item (source) | Status found | Assessment |
|---|---|---|---|
| 1 | Gilmer, Conjecture 1 and Question 2 (2211.09055): `H(A∪B) + D(A∪B‖A) > H(A)` | Refuted by Sawin and by Ellis (2022) | closed |
| 2 | Gilmer, Question 1: `H(A∪B) ≥ H(2p−p²)/H(p) · H(A)` | Answered by Sawin (true iff `p ≤ (3−√5)/2`) | closed |
| 3 | Gilmer, Question 3: with `Pr[X ⊆ A] < p` for all `k`-sets `X`, how small must `p` be to force `H(A∪B) > H(A)`? | Open-ended. For `k ≥ 2` no `p > 0` works: `A ∈ {∅,{1}}` with `Pr[A={1}] = 0.9` contains no `k`-set, and `H(A∪B) = h(0.99) < h(0.9) = H(A)` | trivial as posed |
| 4 | Sawin, Question 9 (2211.11504): dependent coupling with `H(A∪B) > H(A)` | Sawin: a positive answer implies Frankl. Section 6 below: it is **equivalent** to Frankl | excluded (equivalent to Frankl) |
| 5 | Sawin / Cambie, Question 2 (2212.12500): optimal `c` | Solved by Cambie and Yu | closed |
| 6 | Yuster, Conjectures 1.5 and 3.1 (2302.12276); Wakhare, Conjecture 1 (2312.14743): `α_k h(x^k) ≥ x^{k−1} h(x)` | Proved for real `k > 1` by Ho (2601.19327, Lean) | closed |
| 7 | Yuster, Conjecture 3.9; Wakhare, Conjecture 2: the polynomial `p_k` (resp. `p_{k,r}`) has exactly two roots in `(0,1)` | Not addressed by Ho; no proof found. A multiprecision root count (script not kept) gave exactly two roots for every pair with `k ≤ 5` and for `(6,1)…(6,4)`; `(6,5)` was numerically inconclusive next to the multiple root at `x = 1` | open, infinite family, not resolved here |
| 8 | Liu, PSD hypothesis of Section V-A (2306.08824) | No proof found; Costa–Sadhu (2610.02295) bypass it; a public 2026 research log lists it as unproved | **chosen, proved** |
| 9 | Liu, global-minimizer hypothesis of Section V-B (9-dimensional optimisation) | Still a numerical hypothesis; the resulting constant was proved by another route by Costa–Sadhu | open, not attempted |
| 10 | Nagel, Question 2.1 (2208.03803): `k`-th most frequent element in `≥ |F|/(2^{k−1}+1)` sets | Proved for all `k ≥ 2` by Das–Wu (2412.03862 v3) | closed |
| 11 | Das–Wu, Conjecture 4.2: `f_k(F) = 1/2 − o(1)` | Open; implies Frankl for `k = 1` asymptotics | not tractable |
| 12 | Nagel, Question 3.16: intersecting subfamily of half the size | Open; implied by Frankl | not attempted |
| 13 | Poonen / Cui–Hu / Kabela–Polák–Teska, Conjectures 2–4 (2212.09279) | Open; each implies Frankl | excluded |
| 14 | Pulaj–Raymond–Theis, `f`- and `g`-conjectures (1512.00083) | Open as far as seen | not attempted |
| 15 | Ellis–Ivan–Leader, Question 3 (2201.11484) | Settled by Pulaj–Wood | closed |
| 16 | Lu–Raz, Conjecture 3 (2405.10639) | Proof claim of 2026-10-23 found after I had resolved it | Section 5 |

## 2. The statement resolved (verbatim) and its status

Source: Jingbo Liu, *Improving the Lower Bound for the Union-closed Sets Conjecture via Conditionally IID Coupling*, arXiv:2306.08824v1 (also CISS 2024).

Example 5 (verbatim): "Let P_U be the uniform distribution on [0, 1], and let f() be a measurable function on [0, 1] satisfying 0 ≤ f(s̄) ≤ s ∧ s̄. […] Then Π_{s,t}(0, 0) = s̄t̄ + f(s̄)f(t̄)."

Lemma 11 (verbatim): "Fix p(·) a polynomial satisfying p(1) = 0. Consider Π in Example 5, with f(x) = lxp(x). For sufficiently small l > 0, the following holds: For any c, d ∈ [0, 1], the map µ ↦ ∫ h(Π_{s,r}(0, 0))µ(ds)µ(dt) restricted to the set of probability measures satisfying E_µ(S) = c; (48) E_µ[f(S̄)] = d, (49) is concave."

Section V ("we focus on a basic instance of Example 5, f(x) = xx̄"), Section V-A (verbatim): "Theorem 12 is based on Lemma 11, which states that the quadratic form µ ↦ −∫ h(Π_{s,r}(0, 0))µ(ds)µ(dt) is positive semidefinite in the codimension-2 subspace specified by (48)-(49), if f(x) = lxp(x), l is sufficiently small, and p is a polynomial with p(1) = 0. For l = 1, we verify the positive semidefiniteness of this quadratic form by numerically computing the eigenvalues of the matrix [−h(Π_{s,r}(0, 0))]_{s,t∈G} on the codimension-2 subspace, where G is a grid on [0, 1] with separation 0.0004. […] The min eigenvalue is −2.3685×10⁻¹⁴, which is negligible considering the numerical errors […]"

and: "consider x = s̄, y = t̄ and I := Π_{s,t}(0, 0) = xy(1 + x̄ȳ). For measures µ on [0, 1] satisfying ∫µ(dx) = 0, ∫xµ(dx) = 0, ∫x²µ(dx) = 0, we have −∫h(I)µ(dx)µ(dy) = ∫xy(1 + x̄ȳ) log(1 − (x+y−xy)/2)µ(dx)µ(dy) + ∫(1 − I) log(1 − I)µ(dx)µ(dy) (78) […] Now if the integrand in (78) can be expanded as Σ_{m,n∈{0,1,...}} O_{mn} x^m y^n then the required condition is that [O_{mn}]_{m,n≥3} is a positive semidefinite matrix. […] We numerically verified that [O]_{2≤m,n≤L} is positive semidefinite for L = 29. For L ≥ 30, the combinatorial numbers are not computed exactly (keeping only 15 digits), but we checked the numerical value of the minimum eigenvalue for up to L = 90, all confirming the positive semidefinite hypothesis."

Theorem 13 (verbatim): "Under the positive-semidefiniteness hypothesis in Section V-A and the hypothesis of the global minimizer structure in Section V-B, the constant in the union-closed sets conjecture can be improved to c′ in (93)."

**What "the positive-semidefiniteness hypothesis" is.** With `x = s̄`, `f(x) = x(1−x)` (that is `l = 1`, `p(x) = 1 − x`) and `I(x,y) = xy + f(x)f(y) = xy(1 + x̄ȳ)`: for every finite signed measure `µ` on `[0,1]` with `∫dµ = ∫x dµ = ∫x² dµ = 0`, one has `−∫∫ h(I(x,y)) dµ(x)dµ(y) ≥ 0`. The three constraints are exactly the differences of two probability measures satisfying (48)–(49), because `∫f dµ = ∫x dµ − ∫x² dµ`. Liu gives the matrix condition "`[O_{mn}]_{m,n≥3}` is positive semidefinite" as a sufficient form. Both are proved below.

**Status check.**
- Liu's abstract says the constant ≈ 0.38271 is obtained "under numerically verified hypotheses"; arXiv still has only v1.
- Costa–Sadhu (arXiv:2610.02295, Oct 2026) prove the bound `c_L > 0.382709` and more, by combining protocols differently; their paper does not contain or use a proof of the PSD hypothesis (no occurrence of "semidefinite").
- Jiang (arXiv:2609.08291) describes Liu's value as obtained "under numerically verified hypotheses".
- A public research log (github.com/wustep/maths, `problems/union-closed/ATTACK.md`, entries up to autumn 2026) states "Liu Theorem 13 remains conditional on PSD + global-min hypotheses" and "Do not claim: … that Liu's PSD hypothesis has been proved".
- Two web searches for a proof returned none.

I found no prior proof. I cannot exclude an unindexed one.

## 3. Part A: proof of Liu's positive-semidefiniteness hypothesis

Notation. `log` is the natural logarithm, `h(t) = −t log t − (1−t) log(1−t)`, `x̄ = 1 − x`, `I(x,y) = xy(1 + x̄ȳ)`. For a finite signed Borel measure `µ` on `[0,1]` write `M_k = ∫ x^k dµ`. Define

- `φ(q) = (1+q) log(1+q) − q`, `G(t) = Σ_{k≥2} t^k/(k(k−1))` (`= (1−t)log(1−t) + t` on `[0,1)`, `G(1) = 1`),
- `F(a,b) = φ((1−a)(1−b))`, with Taylor coefficients `W_{mn} = [a^m b^n] F`,
- `D_m = 1/(m(m+1))`, and the infinite matrix `E = (D_m δ_{mn} + W_{mn})_{m,n≥2}`.

> **Theorem 1.** For every finite signed Borel measure `µ` on `[0,1]` with `M_1 = M_2 = 0`,
> `−∫∫ h(I(x,y)) dµ(x) dµ(y) ≥ (49/100) · Σ_{k≥3} M_k² / (k(k−1)) ≥ 0`.
> If moreover `M_0 = 0` and `µ ≠ 0`, the left side is strictly positive.

> **Corollary (Liu's hypothesis).** For `f(x) = xx̄`, the quadratic form `µ ↦ −∫∫ h(Π_{s,t}(0,0)) µ(ds)µ(dt)` is positive definite on the subspace given by (48)–(49). Hence the conclusion of Lemma 11 holds for `l = 1`, `p(x) = 1 − x`, with strict concavity.

> **Theorem 2.** With `O_{mn}` the coefficient of `x^m y^n` in the integrand of Liu's (78), every finite section of `[O_{mn}]_{m,n≥3}` is positive definite.

For comparison, in the i.i.d. case `I = xy` the identity of Alweiss–Huang–Sellke is `−∫∫ h(xy) dµdµ = Σ_{k≥2} M_k²/(k(k−1))` when `M_0 = M_1 = 0`.

### Step 1. Decomposition of the kernel

For `x, y ∈ [0,1]` put `w = x̄ȳ ∈ [0,1]`. Then `0 ≤ I ≤ xy + x̄ȳ ≤ 1`. For `x, y > 0`:

- `I log I = I log x + I log y + xy(1+w) log(1+w) = I log x + I log y + xy·w + xy·φ(w)`,
- `(1−I) log(1−I) = −I + G(I)`,
- `G(I) = G(xy) + Σ_{k≥2} Σ_{i=1}^{k} C(k,i) (x^k x̄^i)(y^k ȳ^i) / (k(k−1))`, because `I^k = (xy)^k (1+w)^k`.

So, with all functions extended continuously to the boundary (`x log x := 0` at `0`),

`−h(I) = [I log x + I log y + xy·w − I] + xy·φ(x̄ȳ) + G(xy) + Σ_{k≥2} Σ_{i=1}^{k} C(k,i)/(k(k−1)) · (x^k x̄^i)(y^k ȳ^i)`.

Integrate against `µ ⊗ µ` with `M_1 = M_2 = 0`:

- `I = x·y + (x−x²)(y−y²)` lies in `span{y, y²}` as a function of `y`. Hence `∫∫ I log x = ∫∫ I log y = ∫∫ I = 0`, and `∫∫ xy·w = (M_1 − M_2)² = 0`. (The functions `x log x`, `x x̄ log x` are bounded, so Fubini applies.)
- The last double sum converges uniformly (it is dominated by `G(I) ≤ 1`), so it integrates termwise to `Σ C(k,i)/(k(k−1)) (∫x^k x̄^i dµ)² ≥ 0`.

Therefore

`−∫∫ h(I) dµdµ = Q*(µ) + Σ_{k≥2} Σ_{i=1}^{k} C(k,i)/(k(k−1)) (∫x^k x̄^i dµ)² ≥ Q*(µ)`, where `Q*(µ) := ∫∫ [xy·φ(x̄ȳ) + G(xy)] dµdµ`.  (1)

`M_0 = 0` was not used.

### Step 2. `Q*` as a quadratic form in the moments

**Lemma 2 (domain).** If `u, v ∈ ℂ` with `|u−1| < √2` and `|v−1| < √2`, then `1 + uv ∉ (−∞, 0]`.

*Proof.* Suppose `uv = −λ` with `λ ≥ 1`; then `u ≠ 0` and `v = λ w₀` with `w₀ = −1/u`. The condition `|u−1|² < 2` reads `|u|² − 2Re u − 1 < 0`, and `|w₀|² − 2Re w₀ − 1 = −(|u|² − 2Re u − 1)/|u|² > 0`. The function `g(λ) = λ²|w₀|² − 2λ Re w₀ − 1` is convex with `g(0) = −1 < 0 < g(1)`, so `g(λ) > 0` for all `λ ≥ 1`. But `g(λ) = |v−1|² − 2 < 0`. Contradiction. ∎

Hence `F(a,b) = φ((1−a)(1−b))` (principal logarithm) is holomorphic on the bidisc `|a|, |b| < √2`. Take `r = 7/5` (`r² = 49/25 < 2`). On the torus `|a| = |b| = r`: `|q| ≤ (1+r)² = 144/25` and `|1+q| ≤ B := 169/25`. Using `|Log z| ≤ |ln|z|| + π`, `t|ln t| ≤ 1/e` on `(0,1]`, `ln B < 2` (since `2.7² = 7.29 > B`) and `π < 22/7`,

`|F| ≤ 2B + (22/7)B + (1+r)² = 7092/175 =: M` on the torus.

Cauchy's inequality gives

`|W_{mn}| ≤ M · (5/7)^{m+n}` for all `m, n ≥ 0`.  (2)

So the Taylor series of `F` converges absolutely and uniformly on `[0,1]²`. Since `G(xy) = Σ_{m≥1} (xy)^{m+1}/(m(m+1))`,

`xy·φ(x̄ȳ) + G(xy) = Σ_{m,n≥0} W_{mn} x^{m+1} y^{n+1} + Σ_{m≥1} D_m (xy)^{m+1}`, uniformly on `[0,1]²`.

Integrating termwise and using `M_1 = M_2 = 0`:

`Q*(µ) = Σ_{m,n≥2} E_{mn} M_{m+1} M_{n+1}`, absolutely convergent (`|M_k| ≤ |µ|([0,1])`).  (3)

### Step 3. The coefficients are explicit rationals

`∂²F/∂a² = (1−b)² φ''(q) = (1−b)² / (1 + (1−a)(1−b)) = (1−b)² / ((2−b) − a(1−b)) = Σ_{i≥0} a^i (1−b)^{i+2}/(2−b)^{i+1}`. Hence for `m ≥ 2`, `n ≥ 0`:

`W_{mn} = (1/(m(m−1))) · [b^n] (1−b)^m (2−b)^{−(m−1)} = (1/(m(m−1))) Σ_{i=0}^{min(m,n)} (−1)^i C(m,i) C(n−i+m−2, n−i) / 2^{n−i+m−1}`.

An equivalent form, from `φ(q) = (2 log 2 − 1) − (log 2) p + Σ_{k≥2} p^k/(k(k−1)2^{k−1})` with `p = a + b − ab`:
`W_{mn} = 2 Σ_{k=max(m,n)}^{m+n} (−1)^{m+n−k} 2^{−k} (k−2)! / ((k−n)!(k−m)!(m+n−k)!)` for `m, n ≥ 2`.
The scripts check that the two formulas and a third direct expansion agree.

### Step 4. The head: an exact finite computation

Let `H = {2,…,39}`. **Fact (exact arithmetic):** the `38 × 38` rational matrix `((1/2) D_m δ_{mn} + W_{mn})_{m,n∈H}` is positive definite.
Verified three ways: exact `LDLᵀ` with `Fraction` (`liu/verify_psd.py`), exact determinants of all leading principal minors with python-flint and the other coefficient formula (`liu/verify_psd2.py`), and in the Lean 4 kernel (`lean/LiuHead.lean`, theorems `head_symm`, `head_pd`).

### Step 5. The tail, and conclusion

Put `X_{mn} = W_{mn} √(m(m+1) n(n+1))`, so `E = D^{1/2}(1 + X)D^{1/2}`. Let `T = {m ≥ 40}`, `x₀ = r^{−2} = 25/49`, and
`S(K) = Σ_{n≥K} n(n+1) x₀^n = x₀^K [K(K+1)/(1−x₀) + 2(K+1)x₀/(1−x₀)² + 2x₀²/(1−x₀)³]`.
By (2), the Hilbert–Schmidt norms satisfy
`ε₁² := ‖X_{HT}‖² ≤ M² S(2) S(40) ≈ 9.06·10⁻⁵ ≤ 1/10000`, `ε₂² := ‖X_{TT}‖² ≤ M² S(40)² ≈ 8.5·10⁻¹⁴`
(exact rational comparisons in `verify_psd.py`; the weaker bounds `≤ 1/4` are also kernel-checked in Lean as `tail1`, `tail2`).

For a finitely supported real vector `v = (v_H, v_T)`:
- Step 4 gives `v_Hᵀ(1 + X_{HH})v_H ≥ (1/2)|v_H|²`,
- `|2 v_Hᵀ X_{HT} v_T| ≤ ε₁(|v_H|² + |v_T|²)`,
- `v_Tᵀ(1 + X_{TT})v_T ≥ (1 − ε₂)|v_T|²`.

So `vᵀ(1 + X)v ≥ (1/2 − ε₁)|v_H|² + (1 − ε₁ − ε₂)|v_T|² ≥ (49/100)|v|²`.

Apply this to `v_m = D_m^{1/2} M_{m+1}` truncated at `m < N`, and let `N → ∞` in (3):
`Q*(µ) ≥ (49/100) Σ_{m≥2} D_m M_{m+1}² = (49/100) Σ_{k≥3} M_k²/(k(k−1))`.
With (1) this proves the inequality of Theorem 1. If the left side vanishes, then `M_k = 0` for all `k ≥ 1`, so `x·µ = 0` by Weierstrass, i.e. `µ = cδ_0`; with `M_0 = 0` this forces `µ = 0`. ∎

*Proof of the Corollary.* In Liu's coordinates the measure lives in `s`; `x = s̄`. The difference `δ` of two probability measures satisfying (48)–(49) has `∫dδ = 0`, `∫x dδ = 0`, `∫(x − x²) dδ = 0`. Theorem 1 gives `−∫∫h(I)δδ > 0` for `δ ≠ 0`, which is the second-derivative criterion for strict concavity along segments. ∎

*Proof of Theorem 2.* The integrand of (78) is `xy(1+w) log((1+w)/2) + (1−I)log(1−I) = xy·φ(w) + xy·w − (1 + log 2)·I + G(xy) + [G(I) − G(xy)]`. The terms `xy·w` and `I` have degree `≤ 2` in `x`, so for `m, n ≥ 3`:
`O_{mn} = W_{m−1,n−1} + δ_{mn}/(m(m−1)) + P_{mn}`, where `P = Σ_{k≥2} Σ_{i=1}^{k} C(k,i)/(k(k−1)) g_{k,i} g_{k,i}ᵀ` and `g_{k,i}` is the coefficient vector of `x^k(1−x)^i`.
The first two terms form `E` (indices shifted by one), which is positive definite on finitely supported vectors by Step 5; `P` is a sum of positive semidefinite matrices, and only `k < L` contribute to a section of size `L`. ∎ (`liu/check_O.py` confirms the displayed identity against a direct expansion of (78) for `3 ≤ m,n < 16`.)

### Remarks

- The proof uses Liu's own reduction to a coefficient matrix. The new ingredients are: discarding `G(I) − G(xy)` as a Gram term, so that the remaining matrix is `diag(1/(m(m+1)))` plus the Taylor matrix of one explicit function; the observation that this function is holomorphic on a bidisc of radius `√2 > 1`, so its coefficients decay geometrically while the diagonal decays only quadratically; and an exact finite check.
- Liu's sentence mentions `[O]_{2≤m,n≤L}`. Row `m = 2` is irrelevant to the hypothesis (`M_2 = 0`) and its entries involve `log 2`; I did not examine it.
- Any `L ≥ 28` works in Step 4–5 with `r = 7/5`; `L = 40` is used throughout.

## 4. Verification of Part A

| File | What it does | Kind |
|---|---|---|
| `liu/verify_psd.py` | (A) closed formula for `W` against the `∂²/∂a²` series; (B) head positive definite by exact `LDLᵀ`; (C) tail bounds `ε₁² ≤ 1/10000`, `ε₂² ≤ 1/4`; closed form of `S` | exact (`Fraction`) |
| `liu/verify_psd2.py` | independent re-implementation: third derivation of `W` by truncated polynomial arithmetic; Sylvester criterion via exact determinants (python-flint) | exact |
| `liu/check_O.py` | expands Liu's integrand (78) directly; checks `O = W(shifted) + diag + Gram` and positive definiteness of `[O]_{3≤m,n<16}` | exact |
| `lean/LiuHead.lean` | kernel-checked (`decide +kernel`, Lean 4.35.0, no Mathlib, no `native_decide`): head elimination with positive pivots and exact divisions; symmetry; tail inequalities. Axioms reported: `propext`, `Classical.choice`, `Quot.sound` for `head_pd`, `head_symm`; none for `tail1`, `tail2`. The Lean and Python head matrices have the same row-sum hash | exact, kernel |
| `liu/check_identity.py` | end-to-end sanity: for random 6-point signed measures with the constraints, `−ΣΣ c_i c_j h(I)` equals `Q* +` Gram part to `10⁻²⁷` | floating (60 digits), sanity only |
| `liu/explore_psd.py`, `explore2.py`, `explore3.py` | the exploratory eigenvalue computations (up to 400 digits) that guided the proof | floating, not used |
| `liu/run_log.txt` | output of the four checking scripts | |

Run: `./venv/bin/python liu/verify_psd.py 40 1/2` (0.3 s), `liu/verify_psd2.py 40`, `liu/check_O.py 16`; `cd lean && lean LiuHead.lean` (about 45 s).

Not formalized in Lean: Steps 1, 2 and 5 (the analysis). The Lean file checks only the finite arithmetic; that elimination with positive pivots implies positive definiteness is used as standard linear algebra.

## 5. Part B: Lu–Raz Conjecture 3 (independent confirmation; not new)

Source: K. Lu and A. Raz, arXiv:2405.10639v2, Section 5 (verbatim): "Conjecture 3. For x ≥ 5, |cl(S)| = 23/32 n² + 35/8 n − 21. This conjecture has been verified for x = 5, 6, . . . , 12." Here `S` is the family of Section 3, `n = 4x + 4`, and `cl(S)` is the union closure.

Two points about the statement as printed.
1. Section 3 lists only `n + 2` sets although `|S| = n + 3`: the row `S_{n/2+1}` is missing. It is forced by the paper's claim that each element lies in exactly `n/2 + 1` members: `S_{n/2+1} = {2,4} ∪ [n/2+2, n−2]`. With it, the family satisfies Reimer's conditions and reproduces the paper's values `|cl(S)| = 133, 233, 354` for `x = 2, 3, 4` (`luraz.py`).
2. The paper's definition of `cl(S)` allows the empty subfamily, which would add `∅`; the paper's own numbers use nonempty subfamilies. I count nonempty unions.

**Result.** With `q = x + 1 = n/4`: `|cl(S)| = (23/2)q² + (35/2)q − 21 = 23/32 n² + 35/8 n − 21` for every `q ≥ 4` (`x ≥ 3`), and `|cl(S)| = 133` for `x = 2` (the formula gives 135), `59` for `x = 1` (formula 60). So the conjecture holds, already from `x = 3`.

**Method.** Write `h = 2q`, `I_k = {1,4} ∪ [k+1, k+h−2−[k ≥ q+3]]` for `4 ≤ k ≤ h` (these are `S_3` and the `S_{k1}`, `S_{k2}`), and `E_j = {2,3} ∪ [5, j+1+[j ≥ q+1]] ∪ [h+j+1, n−[j = q+1]]` for `3 ≤ j ≤ h−1` (these are `S_{h+3}`, the `S_{k3}`, `S_{3n/4+1}`, the `S_{k4}`).

*Lemma 1.* `⋃_{k∈K} I_k = I_{min K} ∪ I_{max K}` and `⋃_{j∈J} E_j = E_{min J} ∪ E_{max J}`.
*Proof.* The right endpoint `r(k) = k+h−2−[k ≥ q+3]` is nondecreasing and `r(k) ≥ h+1 ≥ k'` for all `k, k'`, so `I_{min} ∪ I_{max}` is the interval `[min K + 1, r(max K)]`, which contains every `I_k`. For the `E_j`: prefixes grow with `j`, suffixes shrink with `j`, and the element `n` is missing only from `E_{q+1}`, so it is present as soon as `|J| ≥ 2`. ∎

So every member of `cl(S)` is `[n]` or a union of some of the 8 remaining special sets, at most one pair `I_k ∪ I_{k'}` and at most one pair `E_j ∪ E_{j'}`. For each of the `2⁸·2·2` combinations, `isl_closure.py` lets isl compute, as a Presburger set with parameter `q ≥ 3`, the set of run decompositions of the body `U ∩ [5,n]`; a set is determined by its head `U ∩ {1,2,3,4}` and these runs. barvinok then counts the union per (head, number of runs). Output in `isl_out.txt` (counts) and `isl_pieces.txt` (the explicit description of `cl(S)`, 4.9 kB).

| head | count for `q ≥ 4` | head | count for `q ≥ 4` |
|---|---|---|---|
| ∅ | 1 | {1,2,4} | 9q − 10 |
| {1} | 2 | {1,3,4} | 10q − 16 |
| {2} | 1 | {2,3,4} | 6q − 6 |
| {1,2} | 1 | {2,3} | 2q² − q − 3 |
| {3} | 2 | {1,2,3} | (3/2)q² + (7/2)q − 7 |
| {1,3} | 5 | {1,4} | 3q² − 5q + 2 |
| {2,4} | 6 | {1,2,3,4} | 5q² − 5q + 1 |

The sum is `(23/2)q² + (35/2)q − 21`. The count for head `{1,4}` was also derived by hand.

**Verification.** `luraz_crosscheck.py 3 70 30`: brute-force closure built from the printed construction agrees with the formula for all `4 ≤ q ≤ 70`, and for `q ≤ 30` the exact set of (head, runs) tuples equals the integer points of the isl description. The general-`q` statement rests on Lemma 1 and on the correctness of isl and barvinok (exact Presburger arithmetic); I did not certify it with a second solver.

**Prior resolution.** A GitHub issue (TheJustinSunPrize/awards #5130, opened 2026-10-23) announces a proof of exactly this statement for all `x ≥ 3`, with the same completion of the omitted row (they report that the authors' `generator.cpp` generates that row) and the same nonempty convention, and a Lean 4 development at github.com/renxuhang/lu-raz-closure-lean. I did not build or review that repository. It is unrefereed, but it predates this work, so Part B is a confirmation by a different method, not a first resolution.

## 6. Side remark: Sawin's Question 9 is equivalent to Frankl's conjecture

Question 9 (verbatim, arXiv:2211.11504): "For any probability measure µ on subsets of [n], with nonzero entropy, such that µ({A ⊆ [n] | i ∈ A}) < 1/2 for all i ∈ [n], do there exist random variables A, B, identically distributed with measure µ but not necessarily independent, such that H(A ∪ B) > H(A)? A positive answer would imply the union-closed conjecture."

**Claim.** A negative answer exists iff there are a union-closed family `F` with `|F| ≥ 2` and a positive weight on `F`, monotone under inclusion, all of whose weighted element frequencies are `< 1/2`. By the campaign's Theorem A (`FranklA.frankl_iff_mwf`, Lean-checked for natural weights) this is equivalent to the failure of Frankl's conjecture. So Question 9 ⇔ Frankl.

*Proof.* Let `µ` have no entropy-increasing coupling and let `F = supp µ`.
(i) `F` is union-closed: if `S, T ∈ F` and `S ∪ T ∉ F`, move mass `ε` from `(S,S)` and `(T,T)` of the diagonal coupling to `(S,T)` and `(T,S)`. The law of `A ∪ B` gains a new atom of mass `2ε`, and the entropy changes by `2ε log(1/ε) − O(ε) > 0`.
(ii) `µ` is monotone on `F`: for `S ⊊ T` in `F` the same move gives `d/dε H = log(µ(S)/µ(T))` at `ε = 0`, which must be `≤ 0`.
Conversely, if `F` is union-closed and `µ` is monotone on `F`, then for any coupling Gibbs' inequality gives `H(A∪B) ≤ E[−log µ(A∪B)] ≤ E[−½ log µ(A) − ½ log µ(B)] = H(A)`.
Real monotone weights with strict inequalities can be replaced by rational ones (the monotone cone is rational polyhedral, the strict conditions are open), then scaled to integers. ∎

The rational-approximation step and (i)–(ii) are not formalized. By the exclusion rule this item was not eligible as a target.

## 7. Assessment

**Part A.** Moderate. It removes one of the two numerical hypotheses in Liu's Theorem 13 and upgrades Lemma 11 from "sufficiently small `l`" to `l = 1` for `p(x) = 1 − x`, with an explicit coercivity constant. It does not improve any bound for Frankl's conjecture: Theorem 13 still needs the global-minimizer hypothesis of Section V-B, and the constant it would give has since been proved and exceeded by Costa–Sadhu without the hypothesis. Its value is that Liu's cardinality reduction (Theorem 12, three atoms per component) is now rigorous for the instance `f(x) = xx̄` actually used in his numerics.

**Part B.** Minor, and anticipated by the October 2026 claim.

**What remains uncertain.**
- Part A: Steps 1, 2, 5 are a written proof, checked by me and by numerical end-to-end tests, not by a second person and not in Lean. The identification of "the hypothesis" follows Liu's own formulation in Section V-A; if he intended the form on a different subspace, note that Theorem 1 needs only `M_1 = M_2 = 0`, which is weaker than his constraints.
- I did not read the CISS 2024 version of Liu's paper; if it states the hypothesis differently, the correspondence should be rechecked.
- Novelty rests on searches, not on a complete literature review.
- Part B relies on isl/barvinok for the all-`q` statement.

## 8. Files

- `REPORT.md` (this file)
- `liu/` scripts and `run_log.txt` for Part A; `lean/LiuHead.lean` (+ `lean-toolchain`)
- `luraz.py`, `isl_closure.py`, `isl_out.txt`, `isl_pieces.txt`, `luraz_crosscheck.py` for Part B
- `papers/` downloaded sources, including the saved copy of the GitHub issue
- `venv/` Python environment (sympy, mpmath, python-flint, islpy-barvinok)
