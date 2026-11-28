> **Correction note (2026-11-28).** A later independent audit, `../review/REVIEW.md` (findings F2, F4, F5, F8),
> found these errors in this report. The mathematical verdicts ("CORRECT") stand.
>
> - **WOWII 344, "Matches original statement: yes" (verdict table and §4): wrong.** The live catalogue states 344
>   with A(T̄), the complement. The report under review (`conj/repo/REPORT.md`, now
>   `graffiti-344-AT-reading/REPORT.md`) proves the A(T) variant, which is a different and weaker statement. The
>   catalogue form was proved first by `vjdad4m/maths` in Lean (`graffiti-344/Proof344.lean`, 2026-11-25 23:59:23 UTC).
>   For the same reason, the entry "`repo/REPORT.md`: no error found" in the error list is wrong.
> - **A401159, "no prior proof found" (verdict table and §3): wrong.** Three public Lean proofs predate ours:
>   `Cameron-Lyons/formal-math-lab` (2026-11-23 06:01:26 UTC, T(n,3)), `nktkt/math` (2026-11-25 13:55:02 UTC, T(n,3))
>   and `s66lem/conjectures` (2026-11-26 12:19:25 UTC, both conjectures).
> - **trureturing issue #34493 timestamp (§2): wrong by 40 minutes.** The GitHub API gives 2026-11-26 13:08:58 UTC,
>   not 13:48 UTC.
> - **A402341 prior art (§1): incomplete.** `s66lem/conjectures` (Lean, first commit 2026-11-26 07:15:15 UTC) predates
>   the trureturing PR #34439 (merged 09:47:14 UTC) that this report calls decisive. The verdict "not new" is unchanged.
>
> The paths `conj/…` and `dl/` named below are not in the repository. `mirror_cert.py`, `shtab_check.py` and
> `a402341_ref.py` read b-files from `dl/`, so they need those files downloaded from OEIS first. `shtab_check.py`
> also needs mpmath.
>
> The original report follows unchanged.

---

# Referee report — `conj/oeis/REPORT.md` and `conj/repo/REPORT.md`

Date: 2026-11-27. Independent adversarial check. Nothing was submitted anywhere; the files under review were not modified.
All code here is my own (pure Python + one C file); I did not run or import the authors' scripts
(only `mpmath` was borrowed as a library from their venv for one numeric comparison).

## Verdicts

| Result | Mathematics | Matches original statement | New? | Importance |
|---|---|---|---|---|
| A402341 (v2 of central coefficient, even n) | **CORRECT** | yes | **No** — Lean proof public since 2026-11-26 | minor |
| A400778 rows n = 2..6 (five conjectures) | **CORRECT** (computer-assisted) | yes | **No** — closed formula for all n,k public since 2026-11-26, proposed in the OEIS entry itself | minor (superseded) |
| A401159 (two closed forms) | **CORRECT** | yes | no prior proof found | trivial |
| WOWII 344 | **CORRECT**, conditional on the cited DHH theorem (legitimately cited) | yes | no prior proof found | low |

No mathematical error or unclosable gap was found in any of the four. The serious findings are in prior art:
two of the three OEIS results were already public one day before the report was written, and the report's
prior-art sections missed both.

---

## 1. A402341

**Statement (fetched from oeis.org, entry #13, 17 Nov 2026):** offset 0, a(n) = central (largest) coefficient of
(1+x+…+x^15)^n. "Conjecture: for even n, the 2-adic valuation of a(n) equals A000120(15*n/2). Verified for n <= 1500."
The report addresses exactly this (even n, including n = 0). The Chebyshev-type expansion of steps 1–3 is already
in the entry's FORMULA section (`a(n) = Sum c(n,m)*binomial(m, floor(m/2))`), so only steps 4–5 are new relative to the entry.

**Proof, line by line.** All steps hold.
- Step 1–2: Q(y) = y^-15 P(y^2) = ∏_{j<4}(y^(2^j)+y^-(2^j)); T_3 = u^8−8u^6+20u^4−16u^2+2 recomputed by hand; I verified
  u^15·G(u^-2) = Σ_{e odd, |e|≤15} y^e exactly as Laurent polynomials (not at a sample point), G = [1,−14,78,−220,330,−252,84,−8].
- Step 3–4: C(2M−2,M−1)/C(2M,M) = M/(2(2M−1)); valid since d ≤ 7n < N. Expansion reproduces a(n) exactly for
  n = 2,4,6,8,12,14,20,34.
- Step 5, i ≥ 6: v2(E) ≥ i − d + v2(d!) = i − s2(d); 7i < 2^i − 1 for i ≥ 6 by induction (7 ≤ 2^i); so s2(d) ≤ i−1. Checked
  directly for 6 ≤ i < 400. The bound really fails for i ≤ 5 (e.g. (i,d) = (1,1)), so the finite check is needed.
- Step 5, i ≤ 5: m ↦ E(i,d;2m) is a rational polynomial of degree ≤ i+d (I confirmed Δ^{i+d+1} = 0). I checked that all
  forward differences Δ^k f(0), k ≤ i+d, have v2 ≥ 1 (equivalent to the authors' check of the values), which by Newton's
  formula gives v2 ≥ 1 at every integer m ≥ 0. The "degree+1 points suffice" step is sound: f(m) = Σ Δ^k f(0)·C(m,k)
  with C(m,k) ∈ Z. Extra sanity at m up to deg+60 and at m ≈ 10^6, 2^40, 3·2^33.
- Conclusion: bracket ≡ 1 mod 2 in Z_(2), so v2(a(n)) = v2(C(2N,N)) = s2(N). Correct.

**Independent recomputation.** a(n) by the power recurrence k·c_k = Σ_{j≤15}((n+1)j − k)c_{k−j} (different from the
entry's binomial sum the authors used); agrees with naive powering for n < 40 and with the OEIS b-file (n < 120, 300, 500, 829).
Direct test of the conjecture with exact integers for all even n ≤ 2200 (authors: 400; OEIS: 1500): no counterexample.
Files: `a402341_ref.py`, `a402341_ref.log`.

**Prior art (decisive).**
- `the-omega-institute/trureturing` (public GitHub): issue #34422 "Preregister: A402341 binary valuation of even central
  coefficients" (2026-11-26 08:05 UTC) and PR #34439 "prove Hussain's even-index A402341 valuation formula", created
  2026-11-26 09:32 UTC, **merged 09:47 UTC**. Lean 4/Mathlib theorem `…HussainA402341CentralCoefficientValuation.result`
  (∀ even n, coefficient positive and v2 = s2(⌊15n/2⌋)), axioms propext/Classical.choice/Quot.sound. Their route is
  cleaner: in the same basis, every positive-degree coefficient j of H^n (n even) is divisible by 2^(1+s2(j)), by a
  squaring/carry argument — no finite check. I read the PR patch (statement and blueprint); I did not re-compile the Lean.
- `ndesmo/leaning` (public GitHub): issues #22, #65, #66 (2026-11-25/26) — a second project currently attacking the same
  conjecture (open).
- OEIS history of A402341: no proof submitted there as of the fetch.

**Verdict: CORRECT, but not new.** The report's "No existing proof found" is wrong as of 2026-11-26. Importance: minor.

## 2. A400778

**Statement (fetched, entry #35, plus history):** offset 1; the five conjectures are quoted correctly in the report,
including "for k >= 4", "k >= 6", "k >= 6". Definition (rays at 45°, reflect at border and mirrors, pass straight
otherwise) matches the model in the report.

**Independent implementation** (`mirror_ref.py`, `mirror_brute.c`, `mirror_cert.py`):
1. brute force by union-find on the 4nk diagonal segments, straight from the definition (Python, and C for larger cases);
2. brute force via a different characterisation: spanning subgraphs of the grid graph with reduced Laplacian
   nonsingular over GF(2) (odd number of spanning trees);
3. my own cell-by-cell frontier DP on pairings (not the authors' column tangle construction).

All three agree with each other and with OEIS: (1)=(2)=(3) on 12 grids up to 3×4/2×6; (1)=(3) on 3×5, 5×3;
C brute force T(4,4)=196608, T(3,6)=T(6,3)=798720, T(2,8)=16384. DP rows vs b-file: 62 entries (n = 2..6), 0 mismatches.

**Certificates re-derived independently** (rank mod four Mersenne primes, CRT, then exact integer verification on every coordinate):

| n | reachable states | Krylov dim D | relation | equals authors' |
|---|---|---|---|---|
| 2 | 2 | 1 | [−4, 1] | yes |
| 3 | 6 | 2 | [16, −16, 1] | yes |
| 4 | 24 | 3 | [−1024, 640, −66, 1] | yes |
| 5 | 120 | 8 | [41943040, …, −274, 1] | yes |
| 6 | 720 | 18 | [62257761248769736704, …, −1204, 1] | yes (all 19 coefficients) |

Residuals of the conjectured recurrences vanish for k0..k0+D−1 (and for all k ≤ 44 for n = 6), and also at k0−1, as the
report says. T(2,k) = 4^(k−1) and T(3,k) = 4^(k−1)·A001353(k) follow from the n = 2, 3 relations and initial values.

**Logic.** T(n,k) = u·M^(k−1)·v0 is right: a loop closed before the last border is always an extra component because
2n strand ends still cross the cut. Σ c_j w_j = 0 with c_D = 1 gives Σ c_j T(n,k+j) = 0 for all k ≥ 1; the residual
t_k (k ≥ k0, k0 − r ≥ 1 in all three cases) satisfies the same monic order-D recurrence, so D consecutive zeros force
t ≡ 0. Sound.

**Remarks (not errors).** (a) Only n! of the (2n−1)!! pairings are reachable (2, 6, 24, 120, 720), so the whole
certificate runs in < 1 s; the authors' 10395-state matrix is unnecessary. (b) The proof is the code: it is a
computer-assisted proof whose correctness rests on the transfer model, now confirmed by a second implementation.

**Prior art (decisive).**
- Cyril Shtabtsovsky, *Light in a box of mirrors: counting the placements that give a single closed curve*, Zenodo
  DOI 10.5281/zenodo.24546586, v1.0, **registered 2026-11-26 01:22 UTC** (DataCite metadata fetched). Theorem 1:
  T(n,k) = 4^((n−1)(k−1)) ∏_{1≤l<n/2} ∏_{1≤m<k/2} (1 − cos²(lπ/n)cos²(mπ/k)) for all n, k (via Eulerian circuits/BEST,
  Knuth's line-digraph theorem, explicit diagonalisation). Corollary 2 (a)–(e) are exactly the five row conjectures
  (with the earlier starting indices k ≥ 3, 5, 5); Corollary 3 is the sixth conjecture (the inequality with its equality
  case) that the report leaves open for min(n,k) ≥ 7.
- The author proposed the formula and link **in the OEIS entry itself** (history edits #36–37, 26 Nov 2026 09:57 EST,
  status "proposed"). The JSON API the authors used shows only the approved revision #35, which is why they missed it.
- `the-omega-institute/trureturing` issue #34493: independent Lean proof of T(2,k) = 4^(k−1) (2026-11-26 13:48 UTC),
  later self-reclassified as not new because of the Zenodo paper.
- I have not refereed the Zenodo proof. I did check its formula numerically (`shtab_check.py`, 400 digits): it equals my
  DP values for all n ≤ 7, k ≤ 30 (210 values) and all 136 b-file terms. Given the formula, the row statements and the
  inequality are immediate (each factor lies in (0,1]).

**Verdict: CORRECT (computer-assisted, independently re-certified), but not new and strictly weaker than the prior
work**, which covers all n and also the inequality. The report's section 1.6 ("I found no existing proof") and the
"open in general" status of the bound are out of date. Importance: minor, superseded.

## 3. A401159

**Statement (fetched, entry #9, R. J. Mathar, 18 Nov 2026):** triangle T(n,m), offset 1, binary n×m matrices with at
most two 1's in each row or column. "Conjecture: T(n,2) = A086601(n)." "Conjecture: T(n,3) = 1 + n + 11n²/4 + 13n³/8 +
n⁴/8 + 3n⁵/8 + n⁶/8." A086601(n) = (A000217(n)+1)², offset 0 (fetched). The reading "each row and each column"
reproduces the data.

**Proof.** Correct. m = 2: rows cannot violate, columns independent, T = (1+n+C(n,2))². m = 3: a row violates iff it is
111; inclusion–exclusion over the set S of forced-full rows gives A³ − n·n³ + C(n,2) (|S| = 1: each column has n
choices; |S| = 2: columns equal S; |S| ≥ 3 impossible). I expanded (1 + n/2 + n²/2)³ − n⁴ + n(n−1)/2 symbolically and
got exactly [1, 1, 11/4, 13/8, 1/8, 3/8, 1/8].

**Independent check** (`a401159_ref.py`): plain enumeration of all 2^(nm) matrices for small cases, row-by-row
enumeration for T(n,2), n ≤ 10 and T(n,3), n ≤ 8; all equal the formulas and all OEIS terms (through row 10).

**Prior art.** None found (OEIS history, GitHub search for the A-number, Mathar's 2014 note has tables only).

**Verdict: CORRECT.** Importance: trivial (a textbook exercise; the report says so).

## 4. WOWII Conjecture 344

**Statement.** Fetched myself from the Wayback Machine (snapshot 2026-07-26 of `…/wowII/all.html`) and `wowIIdefs.js`:
"O 344. If T is a tree on n > 2 vertices, then γt ≤ A(T) −1 + number of components of <N(L) ∪ L >, where L is the set
of leaves of T" (18 Feb 2009, status O), under the heading "Upper bounds on Total Domination number of a Tree".
Definitions: 89 annihilation number = largest k with sum of the k smallest degrees ≤ half the degree sum (= number of
edges) — the standard Pepper definition; 94 total domination; 46 N(S) = open neighbourhood; 100 induced subgraph;
107 leaf/support vertex. The report uses exactly these.

**The 2013 theorem — three independent sources, same definition, all trees of order ≥ 2:**
1. WOWII itself, note under Conjecture 298: "Nov 2012, Desormeaux, Haynes and Henning proved that if G is a tree on
   n(G) ≥ 2, then γt(G) ≤ annihilation(G)+1, see [DHH]".
2. The paper's abstract (University of Johannesburg repository record for DOI 10.1016/j.dam.2012.09.006, Discrete
   Appl. Math. 161 (2013) 349–354): "The annihilation number a(G) is the largest integer k such that the sum of the
   first k terms of the non-decreasing degree sequence of G is at most the number of edges in G. … Let T be a tree of
   order n [≥] 2. We show that γt(T) ≤ a(T)+1, and we characterize the extremal trees".
3. Hua–Hua–Klavžar–Xu, arXiv:2111.03298, Theorem 2.2 ([7] = DHH): "If T is a tree, then γt(T) ≤ a(T)+1. Moreover, the
   equality holds if and only if T ∈ Γ ∪ {P2}." Same definition of a(G).
I did not read the DHH paper's proof (paywalled); the citation is to a refereed, widely used result.

**Lemma and theorem.** Correct. For w ∉ S ∪ L each component of T − w contains a leaf of T (a one-vertex component is
itself a leaf; a larger one has ≥ 2 leaves of which at most one is adjacent to w), so two leaves are separated in
<S ∪ L>. With V = S ∪ L: |S| = 1 gives the star (γt = 2 ≤ n−1 = A); |S| ≥ 2 gives T − L = <S> a tree on ≥ 2 vertices,
S totally dominates, γt ≤ |S| ≤ |L| ≤ A since |L| ≤ n − 1 = |E|. Case c ≥ 2 is DHH. Edge cases by hand: P3 (γt = 2,
A = 2, c = 1, equality), P4 (2, 2, 1, equality), stars, double stars (V = S ∪ L, γt = 2 ≤ |L|). No issue at n = 3.

**Independent enumeration** (`trees_ref.py`, no networkx: leaf augmentation + AHU canonical form, counts match A000055;
γt by my own 4-state DP, cross-checked against subset brute force for n ≤ 11): all **522,957 trees with 3 ≤ n ≤ 19**.
DHH holds; 344 holds; 343 holds; N(L) = S; whenever <S ∪ L> is connected (13,887 trees) V = S ∪ L and
γt ≤ max(2,|S|) ≤ |L| ≤ A. Equality in 344 for 6 trees (P3, P4, P6, P10, P14, P18), matching the authors' count of 6 for n ≤ 18.

**Prior art.** Nothing found for 344 (or 343): web searches, GitHub issue search, google-deepmind/formal-conjectures
(no 342/343/344 item; #7242 and PR #7388 concern the general-graph inequality γt ≤ a+1), the WOWII list (still "O").
Not searchable: ResearchGate (HTTP 403). J. Gebendorfer's profile lists several 2026 WOWII manuscripts in this exact
area, including "A Parity Refinement of the Annihilation Bound for Total Domination in Trees" and "A mixed transversal
bound and the total-domination–annihilation conjecture"; I could not read them, so an overlap with 342–344 cannot be
excluded. Related recent work: arXiv:2609.10795 (the γt ≤ a+1 conjecture for minimum degree two).

**Verdict: CORRECT** as a corollary of DHH plus a correct elementary lemma; exactly the listed statement. The only
dependency is the cited theorem, which the report states openly. Importance: low — a status correction for one
machine-generated list entry (343 is a one-line corollary of DHH).

---

## Errors and gaps in the reports themselves

1. `oeis/REPORT.md` §2 "Prior art": false as of 2026-11-26 (merged Lean proof in a public repository).
2. `oeis/REPORT.md` §1.5–1.6: the sixth A400778 conjecture is listed as open and no prior proof is reported; a public
   preprint (and a proposed OEIS edit) claims all six for all n, k since 2026-11-26. Its formula passes my numeric check.
3. `oeis/REPORT.md` §1.1: state space is stated as (2n−1)!!; only n! pairings are reachable (harmless).
4. `repo/REPORT.md`: no error found. The DHH statement and definition are now confirmed from three sources.

## Files (this directory)

- `mirror_ref.py`, `mirror_brute.c`, `mirror_cert.py`, `cert2345.log`, `cert6.log`, `brute_c.log` — A400778.
- `shtab_check.py` — numeric check of the prior-art product formula.
- `a402341_ref.py`, `a402341_ref.log` — A402341.
- `a401159_ref.py` — A401159.
- `trees_ref.py`, `trees_ref.log` — WOWII 344/343/DHH on all trees with n ≤ 19.
- `dl/` — fetched sources: OEIS entries, b-files and history pages, WOWII page and definitions, the trureturing PR
  patch and issue pages, the Zenodo paper's LaTeX source, two arXiv PDFs.
