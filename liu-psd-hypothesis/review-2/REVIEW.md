# Second referee report: our work on Liu, arXiv:2306.08824v1

> **Note added 2026-11-28.** The paper and `check_paper_numbers.py`, cited below at `papers/liu/`, are now in `liu-psd-hypothesis/paper/`.

Date: 2026-11-28. Referee: an independent review agent (Claude). Scope: `papers/liu/liu-psd.tex` (the paper), `liu-psd-hypothesis/REPORT.md`, `VERIFICATION.md` §§1–9, `verify/`, `papers/liu/check_paper_numbers.py`, `lean/Liu/*.lean`, `lean/LiuHead.lean`.

I did not trust any earlier conclusion. Everything below that is marked as checked was rechecked from Liu's source, by my own scripts, or by my own Lean runs. I edited nothing outside this directory and committed nothing.

## 0. Verdict

| Item | Verdict |
|---|---|
| Statement fidelity: Hypothesis PSD ↔ Liu §V-A | **Faithful.** The Lean statement matches Liu's statement, constraints and change of variable symbol by symbol (§1). |
| Theorem A (coercivity 49/100, strict positivity, zero set) | **Correct; Lean statements faithful.** |
| Corollary B (Lemma 11 at `l = 1`, strict concavity) | **Correct; Lean statement faithful.** |
| Theorem C (finite sections of `[O_mn]_{m,n≥3}` are PD) | **Correct; Lean statement faithful and non-vacuous.** |
| Divergence proposition | **Correct; Lean statement faithful.** |
| Gap in Liu's Theorem 12 | **Confirmed.** The proof's concavity step fails for `0 < q < 1`; one supporting number in the paper has the wrong sign (finding F1). |
| Liu's formula (80) | **Confirmed wrong as printed.** It gives the coefficients of `log(1 − f(x)f(y))`. I also confirmed directly that Liu's posted `frankl7.m` implements (80) as printed. |
| Repair proposition (finite support) | **Correct as stated; not formalized.** It is a secondary claimed result. |
| Lean build, audits, leanchecker, forbidden scan | **All clean** (§3). |
| Originality | No prior proof of the hypothesis or of Theorems A–C found. Costa–Sadhu do not overlap (§5). |
| Bibliography | Correct apart from two small metadata issues (finding F3). |

**Bottom line:** the main mathematics and the Lean formalization hold up. I found no error in any main theorem or any main Lean statement. The findings concern one wrong-sign example in a remark, one imprecise sentence, stale documentation, and bibliography metadata.

## 1. Statement fidelity

### 1.1 Liu's text (verbatim from `main.tex` of arXiv:2306.08824v1, downloaded fresh)

I downloaded the source and PDF into `dl-liu/`. The PDF is byte-identical to the repository copy (sha256 `e7463fcb…7d5b`). PDF numbers are given; source labels are in brackets.

- **Example 5** [`ex2`]: "Let $P_U$ be the uniform distribution on $[0,1]$, and let $f()$ be a measurable function on $[0,1]$ satisfying $0\le f(\bar{s})\le s\wedge\bar{s}$. […] Then $\Pi_{s,t}(0,0)=\bar{s}\bar{t}+f(\bar{s})f(\bar{t})$."
- **Lemma 11** [`lem9`]: "Fix $p(\cdot)$ a polynomial satisfying $p(1)=0$. Consider $\Pi$ in Example 5, with $f(x)=lxp(x)$. For sufficiently small $l>0$, the following holds: For any $c,d\in[0,1]$, the map $\mu\mapsto \int h(\Pi_{s,r}(0,0))\mu(ds)\mu(dt)$ restricted to the set of probability measures satisfying $\mathbb{E}_{\mu}(S)=c$; (48) [`e49`] $\mathbb{E}_{\mu}[f(\bar{S})]=d$, (49) [`e50`] is concave."
  - Its proof rephrases this as: "showing $-\int h(I)\mu(dx)\mu(dy)\ge 0$ for measures $\mu$ on $[0,1]$ satisfying $\int d\mu=0$, $\int x\mu(dx)=0$ and $\int f(x)\mu(dx)=0$", with $x:=\bar s$ and $I=xy+f(x)f(y)$.
- **§V**: "In this section we focus on a basic instance of Example 5, $f(x)=x\bar{x}$".
- **§V-A, the hypothesis**: "Lemma 11 […] states that the quadratic form $\mu\mapsto -\int h(\Pi_{s,r}(0,0))\mu(ds)\mu(dt)$ is positive semidefinite in the codimension-2 subspace specified by (48)-(49), if $f(x)=lxp(x)$, $l$ is sufficiently small, and $p$ is a polynomial with $p(1)=0$. For $l=1$, we verify the positive semidefiniteness of this quadratic form by numerically computing the eigenvalues of the matrix $[-h(\Pi_{s,r}(0,0))]_{s,t\in\mathcal{G}}$ on the codimension-2 subspace, where $\mathcal{G}$ is a grid on $[0,1]$ with separation 0.0004."
- **(78)** [`e80`]: "consider $x=\bar{s}$, $y=\bar{t}$ and $I:=\Pi_{s,t}(0,0)=xy(1+\bar{x}\bar{y})$. For measures $\mu$ on $[0,1]$ satisfying $\int \mu(dx)=0$, $\int x\mu(dx)=0$, $\int x^2\mu(dx)=0$, we have $-\int h(I)\mu(dx)\mu(dy) =\int xy(1+\bar{x}\bar{y})\log\left(1-\frac{x+y-xy}{2}\right)\mu(dx)\mu(dy) +\int (1-I)\log(1-I)\mu(dx)\mu(dy)$".
- **`O_mn`**: "Now if the integrand in (78) can be expanded as $\sum_{m,n\in\{0,1,\dots\}}O_{mn}x^my^n$ then the required condition is that $[O_{mn}]_{m,n\ge 3}$ is a positive semidefinite matrix."
- **Theorem 13**: "Under the positive-semidefiniteness hypothesis in Section V-A and the hypothesis of the global minimizer structure in Section V-B, the constant in the union-closed sets conjecture can be improved to $c'$ in (93)."

I checked every Liu equation and theorem number that the paper cites against `pdftotext` of the PDF: Lemma 11, Theorems 12 and 13, (43), (45), (48)–(49), (74)–(77), (78), (79), (80), (81)–(82) and (93). All match.

### 1.2 Symbol-by-symbol comparison with Lean

| Liu | Lean | Match |
|---|---|---|
| $h$ (binary entropy; Liu's Matlab uses $\log_2$) | `h t = -t*log t - (1-t)*log(1-t)`, natural log, Mathlib `log 0 = 0` | Yes. The base only rescales by a positive constant, which does not affect any sign statement. The 49/100 constant is in nats, as the paper says. Arguments always lie in $[0,1]$, so the `log` of a negative number never occurs. |
| $f(x)=x\bar x$ ($l=1$, $p=1-x$) | `f x = x*(1-x)` | Yes |
| $\Pi_{s,t}(0,0)=\bar s\bar t+f(\bar s)f(\bar t)$ | `Pi00 s t = (1-s)*(1-t) + f(1-s)*f(1-t)` | Yes |
| $I=xy(1+\bar x\bar y)$, $x=\bar s$ | `Ixy x y = x*y*(1+(1-x)*(1-y))`; `Pi00_eq : Pi00 s t = Ixy (1-s) (1-t)` | Yes |
| tangent space of (48)–(49): $\int d\mu=\int s\,d\mu=\int f(\bar s)\,d\mu=0$ | `IsTangentM`: `sint (fun _ => 1) = 0 ∧ sint (fun s => s) = 0 ∧ sint (fun s => f (1 - s)) = 0` | Yes. It is exactly Liu's three constraints in Liu's variable $s$. |
| $-\iint h(\Pi)\,\mu(ds)\mu(dt)$ | `negFormM = -sint (fun s => sint (fun t => h (Pi00 s t)))` with $\mu=\mu_+-\mu_-$ | Yes. `negFormM_eq_prod` identifies it with the integral against $\mu\otimes\mu$. Jordan decomposition is covered by `psd_hypothesis_signed`. |
| finite signed Borel measure on $[0,1]$ | a pair of finite Borel measures on `Set.Icc 0 1` (subtype Borel σ-algebra) | Yes. Every theorem quantifies over all pairs. |
| $x\leftrightarrow\bar s$ | `refl : x ↦ 1 - x`, `negFormM_map`, `momM_map`, `map_add_smul_dirac` | Yes. The zero set $\mu=M_0\delta_{x=0}$ maps to $\delta_{s=1}$ correctly. |
| Lemma 11 functional on probability measures, $E S=c$, $E f(\bar S)=d$ | `PhiM P = ∫∫ h(Pi00 s t) dP dP`; `lemma11_l1_measure(_strict)` for finite `P, Q` with equal mass, equal `∫ s` and equal `∫ f(1-s)`; `segM P Q u = (1-u)P + uQ` | Yes, and slightly more general (finite measures of equal mass). |
| integrand of (78) | `Omega x y = x*y*(1+(1-x)*(1-y))*log(1-(x+y-x*y)/2) + (1 - I)*log(1 - I)` with `I` written out | Yes, a literal transcription. |
| $O_{mn}$: coefficients of the expansion at the origin, $m,n\ge0$ | `HasTaylorCoeffs Omega O`: absolute (unconditional) double-series convergence to `Omega` on a square $\lvert x\rvert,\lvert y\rvert<r$ | Yes. `taylorCoeffs_unique` makes `O` unique, and `hasTaylorCoeffs_Omega` shows that one exists (`Ocoef`, $r=1/4$), so `theoremB` is not vacuous. |
| $[O_{mn}]_{3\le m,n\le L}$ | `liuSection O L = Matrix.of fun i j : Fin (L-2) => O (i+3) (j+3)` | Yes ($m=i+3\le L$) |
| "positive definite" | Mathlib `Matrix.PosDef` (Hermitian and $v^\top Av>0$ for $v\ne0$) | Yes |

**No Lean main statement is weaker than the claim, vacuous, or about a different object.** I specifically checked the following:

- `coerNormX` is a `tsum`. It is not silently zero, because `summable_coerNormX` is proved.
- In the zero set, `νp + (-M₀)⁺δ₀ = νm + (M₀)⁺δ₀` is exactly $\mu=M_0\delta_0$.
- `νp ≠ νm` is exactly $\mu\neq0$.
- `negForm_pos` expresses $\sum c_i\delta_{s_i}\ne0$ correctly even when atoms repeat.
- `theoremB` holds for *every* `O` with `HasTaylorCoeffs Omega O`, and such an `O` exists.

### 1.3 Paper Theorems A / B / C against Lean

The paper's counter prints Theorem A, Corollary B and Theorem C. The Lean name `theoremB` and VERIFICATION §9 refer to the paper's Theorem C, and the paper says so.

- **Theorem A** = `coercivity` (bound, $M_1=M_2=0$), `strictPositivity` ($M_0=M_1=M_2=0$, $\mu\ne0$) and `zeroSet`. These match exactly, in the paper's variable $x$.
- **Corollary B** = `lemma11_l1_measure_strict`. This matches exactly; probability measures are the special case of equal mass 1.
- **Theorem C** = `theoremB` for $L\ge3$. This matches exactly. `theoremB_principal` also covers every principal submatrix with indices ≥ 3.
- **Hypothesis PSD** = `PSDHypothesisMeasure` (`psd_hypothesis_measure`). The finite-support form is `psd_hypothesis`.
- **Proposition (divergence)** = `liuO_unbounded` and `liuO_not_summable` for every $\rho>\lvert t_0\rvert$, with $t_0$ fixed only by `cubic t₀ = 0`. `liuO_diverge_of_gt` covers $\rho>11/20$.
  - "Diverges" is formalized as "not absolutely summable". For a double series this is the natural meaning.
  - Unbounded terms also rule out convergence along any enumeration, so this is the meaning the paper's argument needs.

## 2. Mathematics

### 2.1 Line-by-line check of the paper's proofs

I re-derived each step by hand.

- **Kernel identity (Lemma 2.2).** $I\log I=I(\log x+\log y)+xy(1+w)\log(1+w)$, $(1+w)\log(1+w)=w+\varphi(w)$, $xyw=f(x)f(y)$ and $(1-I)\log(1-I)=G(I)-I$. Correct.
- **First reduction (Prop. 2.3).**
  - $\int\!\!\int I\log x=M_1\!\int x\log x+(M_1-M_2)\!\int f\log x=0$.
  - $\iint ff=(M_1-M_2)^2=0$ and $\iint I=M_1^2+(M_1-M_2)^2=0$.
  - $I^k=\sum_i\binom ki(x^k\bar x^i)(y^k\bar y^i)$.
  - All correct. $M_0$ is not used.
- **Expansion in $a$ (Lemma 3.1).** With $u=a(1-b)/(2-b)\in[0,\tfrac12]$: $1+(1-a)(1-b)=(2-b)(1-u)$, and the linear terms collapse to $-(1-b)$. Correct.
- **Recursion (3.2).** $(2-b)T_{k+1}=(1-b)T_k$ with $T_k=(1-b)^{k+1}(2-b)^{-k}$. Correct. $W_{mn}=t^{(m-1)}_n/(m(m-1))$. Correct.
- **Weighted-ℓ² contraction (Lemma 3.2).**
  - Expanding: $E=4S-4C+S'$ and $F=S-2C+S'$. The AM–GM step with ratio $7/5$ is valid, and $S'\le\rho S$ holds.
  - (i): $6/5-\tfrac37\cdot\tfrac{49}{25}=9/25$.
  - (ii): $289(\kappa^2E-F)=287S+2C-145S'$, and $1428/5-\tfrac{1020}7\cdot\tfrac{49}{25}=0$.
  - All verified exactly in `r2_exact.py` §3.
- **Decay (Prop. 3.3).** $E_N(t^{(0)})\le4+9\rho+\rho^2=15926/625$, $15926/225<81$ and $9\kappa\theta^2/2=1350/833<2$. Correct. My exact check found no violation of $\lvert W_{mn}\rvert\le2\kappa^{m-2}\theta^{n-2}$ for $2\le m,n\le60$, and the maximal ratio to $\theta^{m+n-4}$ is $W_{22}=1/16$, as stated.
- **φ-part (Prop. 3.4).** The termwise integrations are justified by uniform convergence. The $n=0,1$ and $m=0,1$ terms are killed by $M_1=M_2=0$. Correct.
- **Head (Lemma 4.1).** I recomputed $W$ by a third route: expand $\varphi(1-p)$ in $p=a+b-ab$ and use multinomials. It agrees with the closed form for $2\le m<45$, $0\le n<45$. My own exact $LDL^\top$ of $\tfrac12D+W$ on $\{2..39\}$ gives 38 positive pivots, with min $m(m+1)\cdot$pivot $=0.4532530\ldots$, as stated.
- **Tail (Lemma 5.1).**
  - $X^2_{mn}\le4\theta^{-8}m(m+1)x_0^m\,n(n+1)x_0^n$. $S(2)\le2x_0/(1-x_0)^3=120050/13824$. The ratio bound is $15/28$.
  - Recomputed: $\varepsilon_1^2\le3.70\cdot10^{-6}$ with the paper's upper bounds for $S(2)$ and $S(40)$, and $3.26\cdot10^{-6}$ with exact $S(2)$, matching the paper. $\varepsilon_2^2\le3.07\cdot10^{-15}$.
  - Both are below the stated $4\cdot10^{-6}$ and $10^{-14}$.
- **Gluing (Lemma 5.2) and the 49/100 constant.** $(\tfrac12-\varepsilon_1)\ge0.49$ needs $\varepsilon_1\le0.01$, and $\varepsilon_1<2.1\cdot10^{-3}$. $(1-\varepsilon_1-\varepsilon_2)\ge0.49$ holds trivially. The truncation limit is justified by absolute convergence. Correct.
  - Lean's different gluing (a Schur row-sum test, `head_row_num`) is also valid. I checked the inequality $7\kappa^{m-2}\theta^{38}+\tfrac{34}5\kappa^{38}\theta^{m-2}\le D_m/50$ for $m=2..39$ exactly.
- **Zero set.** $M_k=0$ for $k\ge1$ ⇒ $x\,d\mu=0$ (Weierstrass) ⇒ $\mu=M_0\delta_0$; conversely $h(I(0,0))=h(0)=0$. Correct.
- **Corollary B.** $\Phi((1-t)P+tQ)-(1-t)\Phi(P)-t\Phi(Q)=-t(1-t)\Phi(\delta,\delta)$. Correct.
- **Theorem C.**
  - $\Omega=xy\varphi(\bar x\bar y)+ff-(1+\log2)I+G(I)$.
  - The $\log2$ terms live in degree ≤ 2, and $O_{mn}=E_{m-1,n-1}+P_{mn}$ for $m,n\ge3$, with $P$ a finite Gram sum on each section.
  - Correct. I re-expanded $\Omega$ by brute force with exact rationals: $O_{22}=5/2$, $O_{33}=211/48$, $O_{34}=-95/32$ and $O_{44}=187/32$. The identity holds for all $3\le m,n\le41$. $[O]_{3..L}$ and $[O]_{2..L}$ are PD for $L=10,20,29,41$ by exact $LDL^\top$.
- **Divergence (Prop. 5.3).**
  - $I(t,t)-1=(t-1)(t^3-t^2+t+1)$. The discriminant is $-44$, and cubic$(-11/20)<0<$cubic$(-27/50)$.
  - On $(t_0,1)$ we have $u=1-I(t,t)>0$, and $u\log u/(t-t_0)\to-\infty$ as $t\downarrow t_0$. A holomorphic, hence differentiable, majorant series cannot match it.
  - Correct. The growth figures for $[x^ny^n]G(I)$ recompute as $688$, $2.24\cdot10^7$, $1.56\cdot10^{12}$ and $1.48\cdot10^{17}$.

### 2.2 Claims about Liu's paper

- **Gap in Theorem 12: confirmed.** Liu's objective (43) under (45) is exactly the paper's $J$.
  - The constraints (76)–(77) fix only the mixture's moments.
  - Along $(P_0+\tau\delta,\ P_1-\tau\tfrac{\bar q}{q}\delta)$ I computed $J''(0)$ by finite differences at 30 digits. It equals $2\beta\bar q/q\cdot\Phi(\delta,\delta)$ to all printed digits for $q=0.3,0.5,0.9$, which is positive for $\delta=\delta_{0.7}-\delta_{0.1}$, with $\Phi=0.181398$.
  - The admissible configuration $(1-2\eta)\delta_{x=1}+\eta(\delta_{0.7}+\delta_{0.1})$ has mean of $S$ equal to $1.2\eta$. Correct.
  - The limit $l\to0$ gives $0.241671$.
  - Liu's "alternative argument" applies the signature bound to $\mu=\bar qP_0+qP_1$, but the $\beta$-term is $\bar q\Phi(P_0)+q\Phi(P_1)$, not $\Phi(\mu)$. The objection is valid.
  - This is a gap in the proof, not a counterexample to the conclusion, as the paper says.
- **Formula (80): confirmed.**
  - (80) as printed agrees with $[x^my^n]\log(1-f(x)f(y))$ for all $1\le m,n\le15$.
  - It differs from $[x^my^n]\log(1-I)$ in 113 of the 225 entries. At $(1,1)$ it gives $-1$ against the true $-2$.
  - (79) is correct; I proved it analytically, and it matches 0/225 mismatches.
- **Liu's code: re-examined by me.** I fetched `frankl7.m` and `frankl3.m` from Liu's site into `dl-code/`.
  - `frankl7.m` builds `B`/`D` from (80) as printed and assembles $I\log(1-u)+(1-I)\cdot L_{(80)}$. Its tested matrix `O(3:Dim,3:Dim)`, `Dim=27`, differs from the true $[O]_{3..27}$ in 337 of 625 entries. It is nonetheless PD by exact LDLᵀ.
  - Note that the posted code tests $3\le m,n\le27$, not "$[O]_{2\le m,n\le L}$, $L=29$" as Liu's text says.
  - `frankl3.m`, the grid test, uses exactly the right constraints (`1`, `i/n ∝ s`, `a = s(1-s) = f(\bar s)`) on the interior grid `dt:dt:1-dt`.
  - So the paper's description of the grid computation is accurate.
- **Repair proposition: correct as stated.**
  - Fixing $(E_{P_j}S, E_{P_j}f(\bar S))$ for each $j$ makes each $K_j$ a polytope with ≤ 3-atom vertices (3 equality constraints).
  - On $K_0\times K_1$: $\Phi(P_j)$ is concave by Corollary B. The mixture direction has $\int d\nu=\int s\,d\nu=0$, so the AHS identity gives $-\iint h(xy)\,d\nu\,d\nu=\sum_{k\ge2}M_k^2/(k(k-1))\ge0$, which needs only $M_1=0$; I re-derived it. The linear term is linear.
  - A concave function attains its minimum at a vertex. Correct.
  - The parameter count is 11. The passage to general measures is explicitly left open.

### 2.3 Counterexample search

`r2_numeric.py` runs at 100 digits. For atomic signed measures with $M_1=M_2=0$ it computes the exact generalized minimum $\lambda$ of LHS$/\sum_{k\ge3}M_k^2/(k(k-1))$. The denominator uses the closed form $G(t)-t^2/2$, so there is no truncation, and Cholesky whitening avoids the earlier 0/0 artefact.

- **Search.** Nelder–Mead over node positions, $n=4..10$ nodes, 42 starts clustered near 0, near 1 and near $x^*\approx0.69$.
- **Result.** The best value is $\lambda=1.0000005$, with nodes piling up at $x=1$. There is no value below 1, let alone below 0.49. This is consistent with Remark 5.4 (infimum appears to be 1).
- **Liu's direct test** on uniform grids including 0 and 1 ($n=12,20,30$). On $\{M_0=M_1=M_2=0\}$ the minimum eigenvalue is ≥ 0, positive at $10^{-12}$–$10^{-32}$ (a compact operator). On $\{M_0=M_1=0\}$ alone there is exactly one negative eigenvalue, consistent with Liu's "positive signature at most 1".
- **Reduction identity** on random measures in $[0,0.9]$: LHS $=\sum E_{mn}M_{m+1}M_{n+1}+\Gamma$ to $10^{-25}$ in two trials. In the third trial the difference is $5\cdot10^{-16}$, which is series truncation.

## 3. Lean

All commands were run from `lean/` under a global lock (`flock`) and `systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0`. The script is `run_lean.sh` and the outputs are in this directory.

| Command | Result |
|---|---|
| `lake build Liu LiuHead` | `Build completed successfully (2923 jobs)`, 5 min, exit 0 (`build.out`). There are 61 warnings, all linter or deprecation warnings (`module` system hint, `if_neg` deprecated); there are no errors. |
| `lake env lean Liu/Audit.lean` | exit 0; output identical to `verify/lean_audit.out` apart from a trailing newline; every axiom line is `[propext, Classical.choice, Quot.sound]` |
| `lake env lean Liu/AuditMeasure.lean` | exit 0; identical to `verify/lean_audit_measure.out` |
| `lake env lean Liu/AuditCoercive.lean` | exit 0; identical to `verify/lean_audit_coercive.out`; 11 axiom reports, all `[propext, Classical.choice, Quot.sound]` |
| `lake env lean Liu/AuditTheoremB.lean` | exit 0; identical to `verify/lean_audit_theoremB.out`; 73 axiom reports, all `[propext, Classical.choice, Quot.sound]` |
| `lake env leanchecker` on each module | all 17 modules (`LiuHead` and the 16 non-audit `Liu.*` modules) exit 0 with no diagnostics (`leanchecker.out`) |
| `python3 -I scripts/lean_forbidden.py lean` | no hits, exit 0 (`forbidden.out`) |

I also searched by hand for things the forbidden-token script does not cover: `set_option`, `macro`/`elab`/`syntax`, `@[csimp]`, `Lean.ofReduceBool`/`trustCompiler`, and local `Decidable` overrides. The only hit is `Tail.lean`'s `Decidable (out i j)`, which is defined by `infer_instance` and is harmless.

### 3.1 What `decide +kernel` checks in `LiuHead` and `HeadData`, and whether the link is proved

- **`head_pd : elim 39 1 (mat 40) = true`.**
  - The kernel evaluates, by definitional unfolding with its built-in GMP `Nat` arithmetic, the fraction-free (Bareiss) elimination of the 38×38 integer matrix `mat 40`, whose entries are `B m n`, $2\le m,n<40$.
  - It checks that every pivot is `> 0` and that every division is exact (`stepExact`, `%` = `Int.emod`).
  - `head_symm` checks symmetry the same way.
  - `tail1`/`tail2` are kernel-checked integer inequalities, but the `Liu` library does not use them.
- **`HeadData`.** `nmnInitOK`, `nmnCol0OK` and `nmnRecOK` check, on the finite range $k<38$, $n<40$, that LiuHead's closed sum `Nmn` satisfies the initial row, column 0 and the three-term recurrence of $2^{m+n-1}[b^n](1-b)^m(2-b)^{1-m}$.
  - The meaning of `LiuHead.choose`, which is defined by factorial division, is irrelevant here: only these computed identities are used.
- **The link to the real matrix is proved in Lean**, not assumed:
  - `elim_psd` is a general theorem: success of `elim` on a square symmetric integer matrix implies its real quadratic form is ≥ 0. Each step is a positive multiple of a Schur complement (`schur`, `step_facts`).
  - `Nmn_eq_tc` proves `Nmn (k+1) n = 2^(k+n) · tc k n` on the range from the kernel-checked recurrences and the defining recursion of `tc`.
  - `B_eq` proves `B (i+2) (j+2) = c_i c_j ((if i=j then Dz i/2) + Wz i j)`.
  - `ent_mat`, `mat_sq` and `mat_sym` complete the chain, giving `head_psd`.
  - `Wz` is in turn tied to the true Taylor coefficients of $\varphi((1-a)(1-b))$ by `hasSum_Wfull`/`phi_expand`, which `phi_partM` uses.
  - My Python check confirms independently that `B(m,n) = c_m c_n H_mn` exactly on $2..39$.
- **Trusted base.** It is the Lean kernel, including its GMP-accelerated `Nat` literals, plus the three standard axioms. leanchecker replays these proofs.
  - Only PSD, not PD, of the head is derived in Lean, and that is all the gluing needs.

## 4. Gap list: results the paper claims that are not formalized

| # | Claim | Where | Main result or remark? | Status |
|---|---|---|---|---|
| 1 | Hilbert–Schmidt tail estimate (Lemma 5.1) and gluing via HS norms (Lemma 5.2 as written) | §5 | Proof step of Theorem A | Not formalized. Lean proves the same conclusion (`section_coercive`, constant 49/100) by a row-sum test, so Theorem A itself is fully formalized. |
| 2 | Cauchy-estimate route (Remark 3.5) | §3 | Remark | Not formalized; not needed |
| 3 | Gap in Liu's Theorem 12 (indefiniteness, strict convexity of $J$ along the segment) | §6.1, abstract | Claim about Liu; prominent, but not a theorem of ours | Not formalized. It rests on floating-point evaluation of closed forms; I confirmed it independently. |
| 4 | **Repair proposition** (finitely supported case, 11 parameters) | §6.1, Proposition; abstract | **A claimed proposition of ours, secondary** (not among Theorems A–C) | Not formalized. I checked the proof (§2.2); it also relies on the AHS identity, which is not formalized either. The passage to general measures is explicitly unclaimed. |
| 5 | (80) is wrong; Liu's code implements (80) | §6.2 | Remark about Liu | Not formalized; exact computation. I confirmed it, including by reading the code. |
| 6 | Exact LDLᵀ of $[O]_{3..41}$ and $[O]_{2..41}$; PD of sections containing row $m=2$ | §5 | Remark | Not formalized; I reconfirmed the computation |
| 7 | Growth of $[x^ny^n]G(I)$; normalized min eigenvalue $0.82846$; "method cannot exceed ≈0.83" | §§4–5 | Remarks | Not formalized |
| 8 | Sharpness (infimum ≈ 1) | Remark 5.4 | Experimental remark | Not formalized; consistent with my search |
| 9 | "Not equivalent to the hypothesis" | §5.1 | Informal | Not a mathematical statement as worded (finding F2) |
| 10 | AHS identity $-\iint h(xy)=\sum M_k^2/(k(k-1))$ for $M_1=0$ | §1, used in #4 | Cited known result | Not formalized (the Lean proof does not need it) |

Every main result (Hypothesis PSD, Theorem A, Corollary B, Theorem C, divergence proposition) is formalized.

## 5. Originality

| Search | Result |
|---|---|
| arXiv: Liu 2306.08824 versions | v1 only; the abstract still says "under numerically verified hypotheses" |
| zbMATH API (`union-closed entropy Liu`, `union-closed sets conjecture coupling`, `union-closed py:2024-2026`, 45 hits) | Liu is indexed as a preprint. No document proves the PSD hypothesis, Lemma 11 at $l=1$, or any analogue of Theorems A–C. |
| Web search (extended): proof of Liu's PSD hypothesis | None found. A wustep/maths research log and MathWorld describe it as unproved or conditional. |
| Costa–Sadhu, arXiv:2610.02295v1 (full HTML text read; `dl-cs/`) | No overlap, detailed below. |
| Jiang, arXiv:2609.08291 | Cites Liu's value as conditional; does not prove the hypothesis |
| Google Scholar | Not queried; automated access is blocked, so I did not attempt it |

**What Costa–Sadhu prove.**

- They prove $c_{UC}\ge c_L>0.382709087918735$ (their Thm 1.1) and $c_{UC}\ge0.3828852549667978$ (Thm 1.2).
- Their method is Liu's Proposition 3 criterion with two protocols, the independent one and Example 5 with $f_\ell=\ell x\bar x$, combined with weights.
- The entropy integrand is bounded below by pointwise products $H(\Pi_{1-x,1-y}(0,0))\ge\psi(x)\psi(y)$. Jensen then handles every coupling in $\mathcal C_3(P)$, so no concavity, Lemma 11 or Theorem 12 reduction is used.
- Their text has no occurrence of "semidefinite"/"PSD", and their §7 limits concern product estimates only.

**Conclusion:** Costa–Sadhu make the *numerical constant* of Theorem 13 unconditional by another route. They neither prove nor need the PSD hypothesis, the coercivity bound, Lemma 11 at $l=1$, or Theorem C. Our Theorems A–C appear original, subject to the usual caveat about unindexed work.

## 6. Bibliography (each entry checked against arXiv API / Crossref / zbMATH / Zenodo API)

| Key | Paper says | Verified | Issue |
|---|---|---|---|
| AHS | Alweiss, Huang, Sellke, *Improved lower bound for the union-closed sets conjecture*, arXiv:2211.11731, 2022 | v1 title is "Improved Lower Bound for the Union-Closed Sets Conjecture"; v4 title is "…for Frankl's Union-Closed Sets Conjecture"; published Electron. J. Combin. 31(3) (2024) P3.35 | Acceptable (v1 title). Better to add the journal version. |
| BS | Bruhn, Schaudt, Graphs Combin. 31 (2015) 2043–2074 | Crossref: vol 31, issue 6, pp. 2043–2074, doi:10.1007/s00373-014-1515-0 | Correct |
| Cambie | arXiv:2212.12500 | title and author match | Correct |
| CL | Chase, Lovett, *Approximate union closed conjecture*, arXiv:2211.11689 | match | Correct |
| CS | Costa, Sadhu, *Beyond Liu's 0.382709 threshold…*, arXiv:2610.02295, 2026; "Also Zenodo record 22640479" | arXiv matches (v1, 2026-10-01). The Zenodo record 22640479 (doi:10.5281/zenodo.22640479) is titled **"Near-optimal mean-weighted product bounds for the union-closed sets conjecture"**, dated 2026-09-07 | Give the Zenodo title separately (finding F3) |
| Gilmer | arXiv:2211.09055 | match | Correct |
| Jiang | arXiv:2609.08291 | match (Yunjiang Jiang, 2026-09-08) | Correct |
| Liu | arXiv:2306.08824v1, 2023 | match | Correct |
| Lean4 | de Moura, Ullrich, CADE-28, LNCS 12699, 625–635 | Crossref doi:10.1007/978-3-030-79876-5_37, pp. 625–635 | Correct |
| Mathlib | CPP 2020, 367–381 | Crossref doi:10.1145/3372885.3373824 | Correct |
| Sawin | arXiv:2211.11504 | match | Correct |
| Yu | Entropy 25 (2023) no. 5, 767; arXiv:2212.00658 | Crossref doi:10.3390/e25050767 | Correct |

## 7. Findings (severity, fix)

**F1 (minor, error in a remark).** Paper §6.1: "Here $\delta_{x=0.5}-\delta_{x=0}$ gives $-0.62109$, so the form takes both signs."

- In the paragraph's own convention, $\Phi(\delta,\delta)=h(I(a,a))+h(I(b,b))-2h(I(a,b))$, and this example gives **$+0.62109$**: $h(I(.5,.5))=h(0.3125)$ and the other two terms vanish. That is the same sign as the $0.7/0.1$ example, so it does not show two signs.
- The number $-0.62109$ is $-\Phi$, copied from VERIFICATION §5a, which uses the other sign convention.
- **Fix:** use $\delta_{x=0.9}-\delta_{x=0.3}$, which gives $\Phi=-0.33396$ (already printed, as $-\Phi=0.33396$, by `check_paper_numbers.py`).
- The gap argument itself needs only one $\delta$ with $\Phi>0$ and is unaffected.

**F2 (minor, imprecise wording).** §5.1's heading "The matrix form is not equivalent to the hypothesis", the abstract's "This matrix statement is not equivalent to the hypothesis", and "So Theorem C is … not a form of the hypothesis".

- Both statements are now theorems, so they are trivially equivalent as propositions.
- What is shown is that PSD of $[O]$ does not yield the hypothesis by term-by-term integration, because the series diverges on part of $[0,1]^2$.
- **Fix:** say this instead.

**F3 (minor, bibliography).**

- (a) The Zenodo record cited inside the CS entry has a different title and date: "Near-optimal mean-weighted product bounds…", 2026-09-07. List it with its own title.
- (b) For AHS, add the published version (Electron. J. Combin. 31(3), 2024, P3.35), or the current arXiv title.

**F4 (minor, can be strengthened).** §6.2: "We did not re-examine the code."

- I did. `frankl7.m` implements (80) as printed. Its tested block is `O(3:27,3:27)`, which differs from the true $[O]_{3..27}$ in 337 of 625 entries and is nonetheless PD.
- The posted code also tests $3\le m,n\le27$, not Liu's stated "$2\le m,n\le L$, $L=29$" (its `Dim` comments mention 60 and 90).
- **Fix:** replace the hedge with these facts. Cite the code URL `https://jingbol.web.illinois.edu/frankl7.m`, as Liu does.

**F5 (minor, stale documentation; not the paper).**

- `REPORT.md` still makes claims that are false or out of date:
  - "Not formalized in Lean: Steps 1, 2 and 5";
  - "Liu's cardinality reduction (Theorem 12) … is now rigorous", an overclaim given the gap;
  - "Row $m=2$ … involve[s] $\log 2$", which is false: $O_{22}=5/2$;
  - "[O] PSD … a sufficient form".
- `LiuHead.lean`'s header says that the relation of its definitions to the mathematics is "by inspection" (now proved in `Liu.HeadPSD`) and that it uses "no axioms beyond the kernel's built-in arithmetic", while `#print axioms head_pd` reports `propext, Classical.choice, Quot.sound`.
- VERIFICATION §7.5 says that the lakefile default targets omit `Liu`; the working-tree `lakefile.toml` now includes `Liu` and `LiuHead`.
- **Fix:** add a superseded note to REPORT.md, update the LiuHead header, and update §7.5.

**F6 (informational).** `LiuHead.tail1`/`tail2` check REPORT's Cauchy-route bounds, which are no longer used by any formalized statement. They are harmless, but the paper should not cite them as part of the proof. Currently it does not.

There are no major findings.

## 8. Does each main Lean theorem faithfully state the corresponding claim?

| Lean theorem | Claim | Faithful? |
|---|---|---|
| `psd_hypothesis` | Hypothesis PSD for finitely supported signed measures (incl. Liu's grid) | **Yes** |
| `psd_hypothesis_measure` | Hypothesis PSD for all finite signed Borel measures (as $\mu_+-\mu_-$) | **Yes** |
| `psd_hypothesis_signed` | Same, for a Mathlib `SignedMeasure` via its Jordan decomposition | **Yes** |
| `lemma11_l1` | Lemma 11 at $l=1$, $p=1-x$, (non-strict) concavity, finite support | **Yes** |
| `lemma11_l1_measure` | Same, general finite measures | **Yes** |
| `lemma11_l1_measure_strict` | Corollary B (strict concavity) | **Yes** |
| `coercivity` | Theorem A, bound $\ge\frac{49}{100}\sum_{k\ge3}M_k^2/(k(k-1))$ under $M_1=M_2=0$ | **Yes** |
| `strictPositivity` | Theorem A, strictness under $M_0=M_1=M_2=0$, $\mu\ne0$ | **Yes** |
| `zeroSet` | Theorem A, zero set $\{M_0\delta_0\}$ | **Yes** |
| `theoremB` | Theorem C (paper numbering), $[O_{mn}]_{3\le m,n\le L}$ PD for all $L\ge3$ | **Yes** |
| `theoremB_principal` | Every principal submatrix with indices ≥ 3 PD (extension) | **Yes** |
| `liuO_unbounded` | Prop. 5.3, first claim, every $\rho>\lvert t_0\rvert$ | **Yes** |
| `liuO_not_summable` | Prop. 5.3, divergence at $(\rho,\rho)$ (as non-absolute-summability) | **Yes** |
| `liuO_diverge_of_gt` | Both, for every $\rho>11/20$ | **Yes** (a corollary) |

## 9. Files in this directory

- `REVIEW.md` is this report.
- `r2_exact.py` / `r2_exact.out`: stdlib exact checks. They cover the third derivation of $W$, decay, the head LDLᵀ, the Lean `B` link, `head_row_num`, tail constants, brute-force $\Omega$ and the $O$ identity, $[O]$ sections, (79)/(80), the `frankl7.m` matrix, and the cubic.
- `r2_numeric.py` / `r2_numeric.out`: mpmath adversarial search, Liu-type grid test, the reduction identity, and the Theorem 12 gap second derivative.
  - The Python used was a scratch venv with mpmath 1.4.1, numpy 2.5.5 and scipy 1.18.1, run with `-I`.
- `run_lean.sh`; `build.out`, `Audit*.out`, `leanchecker.out`, `forbidden.out`.
- Downloads (untrusted, read only with `python3 -I`/`pdftotext`):
  - `dl-liu/`: arXiv source and PDF;
  - `dl-code/`: Liu's `frankl3.m`, `frankl7.m`;
  - `dl-cs/`: Costa–Sadhu HTML;
  - `dl-zb/`: zbMATH JSON;
  - `dl-bib/`: arXiv API XML.
