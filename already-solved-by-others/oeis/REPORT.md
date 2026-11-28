> **Not-first notice (2026-11-28).** The proofs in this report are correct, but others proved every result here
> before we did. We claim no priority. The report's "No existing proof found" statements (§1.6, §2, §3) are wrong.
> The sources below come from the audit in `../review/REVIEW.md` §2.
>
> | Entry | First public proofs (UTC) |
> |---|---|
> | A402341 | `s66lem/conjectures`, Lean, `lean/Conjectures/HussainA402341.lean`, first commit 2026-11-26 07:15:15. Then `the-omega-institute/trureturing` PR #34439, merged 2026-11-26 09:47:14. |
> | A400778 | C. Shtabtsovsky, Zenodo, DOI 10.5281/zenodo.24546586, registered 2026-11-26 01:22:01. It gives a closed product formula for all n and k. Its corollaries cover the five row conjectures and the inequality T(n,k) ≤ 4^((n−1)(k−1)) with its equality case (Corollary 3). |
> | A401159 | `Cameron-Lyons/formal-math-lab`, Lean, 2026-11-23 06:01:26 (T(n,3)). `nktkt/math`, Lean, 2026-11-25 13:55:02 (T(n,3)). `s66lem/conjectures`, Lean, 2026-11-26 12:19:25 (both conjectures). |
>
> **The A400778 inequality is already proved.** The report lists it below as "open in general" (summary table,
> §1.5, §4, §6). Shtabtsovsky's Corollary 3 proves it for all n and k.
>
> Reproducing: the scripts need Python 3 with numpy and scipy (`mirror_tm.py`, `build6.py`, `prove_rows.py`,
> `krylov_dim.py`, `verify_independent.py`). `cache/` and `venv/` are not in the repository. Run `python3` in place
> of `./venv/bin/python`. `verify_independent.py` reads `cache/b400778.txt`, which you must download from OEIS first.
> `prove_rows.py 6` needs `M6.npz`, which `build6.py 6` writes. `a402341_proof.py`, `a401159_check.py` and
> `a400778_bound.py` use only the standard library.

---

# OEIS conjectures: harvest, triage, and three resolutions

All OEIS data quoted here was fetched on 2026-11-27 (JSON search API, cached in `cache/`).
Nothing was submitted to OEIS or anywhere else.

## Summary

| Entry | Conjecture (short) | Outcome | Substance |
|---|---|---|---|
| A400778 | five row formulas/recurrences T(2,k) … T(6,k) for single-loop mirror curves | **proved** (exact transfer-matrix certificate) | moderate |
| A402341 | v_2(a(n)) = A000120(15n/2) for even n | **proved** (2-adic argument + finite exact check) | moderate |
| A401159 | T(n,2) = A086601(n); T(n,3) = degree-6 polynomial | **proved** (elementary inclusion–exclusion) | trivial |
| A400778 | T(n,k) <= 4^((n-1)(k-1)), equality iff n <= 2 or k <= 2 | **open in general**; proved only when min(n,k) <= 6. *[2026-11-28: already proved for all n,k by Shtabtsovsky, Corollary 3; see notice above.]* | — |
| A001008 | Bala's general-m harmonic identity | already proved in the literature (arXiv:2604.23206, linked in the entry); not claimed | — |

These are minor results: recent, low-traffic entries whose conjectures were posted days to weeks ago.
The A400778 and A402341 proofs have some content; A401159 is a two-line exercise.

---

## 1. A400778 — single-loop mirror curves (rows 2..6)

### Verbatim statements (A400778, fetched 2026-11-27, entry last edited 2026-11-23)

Name: "Array read by antidiagonals: T(n,k) is the number of ways to place mirrors between neighboring dots of
an n X k grid of dots so that the mirror curve is a single closed loop." Offset 1.

Formula section:

> Conjecture: T(2,k) = 4^(k-1).
> Conjecture: T(3,k) = 4^(k-1)*A001353(k).
> Conjecture: T(4,k) = 64*T(4,k-1) - 512*T(4,k-2) for k >= 4.
> Conjecture: T(5,k) = 256*T(5,k-1) - 11776*T(5,k-2) + 65536*T(5,k-3) - 65536*T(5,k-4) for k >= 6.
> Conjecture: T(6,k) = 1024*T(6,k-1) - 237568*T(6,k-2) + 12582912*T(6,k-3) - 150994944*T(6,k-4) for k >= 6.
> All five conjectures hold for k <= 22.
> Conjecture: T(n,k) <= 4^((n-1)*(k-1)), with equality exactly when n <= 2 or k <= 2. Verified for n + k <= 17.

**Result: the first five are true for all k.** (They hold slightly earlier than claimed: the n = 4
recurrence already from k = 3, the n = 5 one from k = 5, the n = 6 one from k = 5.)
The sixth is not resolved; see 1.5.

### 1.1 The model (definition → transfer matrix)

Each dot sits in a unit square; inside a square the curve consists of the four segments joining the
midpoints of adjacent sides (a diamond around the dot). At the midpoint of a side:

* border side, or interior side carrying a mirror: the two segments of the *same* square meeting there are joined;
* interior side without a mirror: the ray goes straight, so each segment is joined to the collinear
  segment of the neighbouring square.

Cut the board along the right edge of column j. Exactly 2n strand ends cross the cut (two at each of
the n side midpoints). Everything to the left of the cut is summarised by

* the perfect matching ("pairing") of these 2n ends induced by the partial curve, and
* whether a closed loop has already formed (if so, the placement can never be a single loop, since
  further columns always add more curve; such configurations are discarded).

State space: the (2n-1)!! pairings of 2n points (3, 15, 105, 945, 10395 for n = 2..6).

* `v0` = vector counting, for each pairing, the 2^(n-1) mirror choices inside column 1 (left border reflects).
* `M[q,p]` = number of the 2^(2n-1) mirror choices for one further column (n vertical sides shared with the
  previous column, n-1 horizontal sides inside the new column) that turn pairing p into pairing q without
  closing a loop.
* `u[p]` = 1 if closing the right border (joining the two ends at each midpoint) turns p into one single loop, else 0.

Then, directly from the definition, **T(n,k) = u · M^(k-1) · v0 for all k >= 1.**
Code: `mirror_tm.py` (`column_tangle`, `build`, `initial`, `final`); `build6.py` is a faster builder for
n = 6, cross-checked entry-by-entry against `mirror_tm.py` for n = 4, 5.

### 1.2 The certificate

Let w_j = M^j v0 (exact integer vectors). `prove_rows.py` finds, for each n, the dimension D of
span{w_0, w_1, ...} and an integer relation

  c_0 w_0 + c_1 w_1 + ... + c_D w_D = 0, c_D = 1,

and **verifies it on every coordinate in exact integer arithmetic**. Multiplying by u·M^i gives

  sum_j c_j T(n,k+j) = 0 for all k >= 1. (*)

| n | states | D | certified relation c_0..c_D |
|---|---|---|---|
| 2 | 3 | 1 | -4, 1 |
| 3 | 15 | 2 | 16, -16, 1 |
| 4 | 105 | 3 | -1024, 640, -66, 1 |
| 5 | 945 | 8 | 41943040, -30932992, -2097152, -741376, 1450112, -282712, 16405, -274, 1 |
| 6 | 10395 | 18 | see `prove6.log` |

(The modular rank computation is only used to *find* D and the pivots; the relation itself is checked exactly, so
nothing depends on the prime.)

### 1.3 From the certificate to the conjectures

Fix n, let q be the conjectured recurrence of order r claimed for k >= k0, and put
t_k = T(n,k) - sum_i q_i T(n,k-i) for k >= k0 (k0 - r >= 1 in all cases). By (*), the sequence
(t_k)_{k>=k0} satisfies the order-D recurrence with leading coefficient c_D = 1. The script computes
T(n,k) exactly from the transfer matrix and checks t_k = 0 for the D consecutive indices k0..k0+D-1; hence
t_k = 0 for all k >= k0.

* n = 2: D = 1, relation T(2,k+1) = 4 T(2,k), T(2,1) = 1 ⇒ T(2,k) = 4^(k-1).
* n = 3: relation T(3,k+2) = 16 T(3,k+1) - 16 T(3,k), T(3,1) = 1, T(3,2) = 16. The sequence
  4^(k-1)·A001353(k) (A001353: 0, 1, 4, 15, ..., a(k) = 4a(k-1) - a(k-2)) satisfies the same recurrence and
  initial values, so T(3,k) = 4^(k-1)·A001353(k).
* n = 4, 5, 6: residuals vanish on k0..k0+D-1 (and already at k0-1), so the three recurrences hold for
  k >= 4, 6, 6 as stated.

Run: `./venv/bin/python prove_rows.py 2 3 4 5` (seconds), `./venv/bin/python build6.py 6` (≈30 s) then
`./venv/bin/python prove_rows.py 6` (≈15 s). Output of the n = 6 run is in `prove6.log`.

### 1.4 Verification

* **Independent implementation** (`verify_independent.py`): geometric ray tracing straight from the
  definition (coordinates and reflections, no pairings, no transfer matrix), enumerating all mirror
  placements. Agrees with OEIS and with the transfer matrix for
  (n,k) = (1,1), (1,4), (2,2), (2,3), (2,4), (2,5), (2,6), (3,2), (3,3), (3,4), (4,3), (5,2), (3,5)
 , (4,4) (all 2^24 placements).
* **OEIS b-file** (136 terms, antidiagonals 1..16): all 65 entries with 2 <= n <= 6 equal the transfer-matrix
  values.
* The author's linked Python program also uses a pairing transfer matrix, but dot-by-dot with a different
  encoding; the entry offers no proof of the row formulas (they are labelled conjectures, "hold for k <= 22").
* Indexing: offset 1 in both n and k; T(n,1) = 1 reproduced.

### 1.5 The sixth conjecture (bound) — not resolved here

*[2026-11-28: already proved for all n and k, with the equality case, by Shtabtsovsky (Zenodo,
DOI 10.5281/zenodo.24546586, Corollary 3). See the notice at the top.]*

From the proved recurrences and exact initial values, a ratio induction (`a400778_bound.py`) gives
T(n,k) < 4^((n-1)(k-1)) for 3 <= n <= 6 and all k >= 3; with T(1,k) = 1, T(2,k) = 4^(k-1) and the symmetry
T(n,k) = T(k,n) (stated in the entry, evident from the definition), **the bound conjecture holds whenever
min(n,k) <= 6**. For min(n,k) >= 7 it remains open; I have no argument for general n.

Remark (not used in the proofs, not verified here in detail): mirror placements correspond to spanning
subgraphs H of the grid graph (mirror = deleted edge), and by the classical Martin/Las Vergnas/Rosenstiehl–Read
evaluation T_H(-1,-1) = (-1)^|E| (-2)^(c-1) the curve is a single loop iff H has an odd number of spanning
trees. So T(n,k) would be the number of spanning subgraphs of P_n × P_k with an odd number of spanning trees.
The data suggest T(n,k) = 2^((n-1)(k-1))·f(n,k) with integer f (f(3,k) = A001353(k), f(4,k)/2^(k-1) =
1, 4, 14, 48, 164, ...). These are observations, not results.

### 1.6 Prior art

OEIS entry links (Gerdes; Jablan–Radović–Sazdanović–Zeković arXiv:1106.3784) concern mirror curves in general
(e.g. gcd(n,k) components without mirrors), not this count. Two web searches (mirror-curve enumeration; subgraphs
with an odd number of spanning trees / bicycle space) found no enumeration of single-loop placements or these
recurrences. The sequence was created 2026-11-09. I found no existing proof; I cannot exclude one in
literature I did not reach.

---

## 2. A402341 — 2-adic valuation of the central coefficient of (1 + x + ... + x^15)^n

### Verbatim statement (A402341, fetched 2026-11-27, entry last edited 2026-11-17)

Name: "Central (largest) coefficient of (1 + x + x^2 + ... + x^15)^n." Offset 0.

> Conjecture: for even n, the 2-adic valuation of a(n) equals A000120(15*n/2). Verified for n <= 1500.

(A000120 = binary weight s_2.) **Result: true.**

### Proof

Let n >= 2 be even, N = 15n/2, P(x) = 1 + x + ... + x^15 = (1+x)(1+x^2)(1+x^4)(1+x^8). (n = 0 is trivial: a(0) = 1.)

1. a(n) = [x^N] P(x)^n = CT_y Q(y)^n, where Q(y) = y^(-15) P(y^2) = prod_{j=0..3} (y^(2^j) + y^(-2^j))
   and CT is the constant term.
2. With u = y + 1/y and T_0 = u, T_{j+1} = T_j^2 - 2 one has y^(2^j) + y^(-2^j) = T_j, so
   Q = u(u^2-2)(u^4-4u^2+2)(u^8-8u^6+20u^4-16u^2+2) = u^15·(1 + 2ρ(v)), v = u^(-2),
   where 1 + 2ρ(v) = (1-2v)(1-4v+2v^2)(1-8v+20v^2-16v^3+2v^4), ρ ∈ v·Z[v], deg ρ = 7.
3. Q^n = sum_{i=0..n} sum_{d=i..7i} C(n,i) 2^i ρ^(i)_d u^(15n-2d), where ρ^(i)_d = [v^d] ρ^i. All exponents
   15n - 2d >= n are non-negative and even, and CT_y u^(2M) = C(2M,M). Hence
   a(n) = sum_{i,d} C(n,i) 2^i ρ^(i)_d C(2N-2d, N-d).
4. C(2N-2d,N-d)/C(2N,N) = prod_{t=0..d-1} (N-t) / (2(2N-2t-1)) (valid since d <= 7n < N). Therefore

   a(n) = C(2N,N) · [ 1 + sum_{i>=1} sum_d E(i,d;n) / O(d,n) ],
   E(i,d;n) = C(n,i) · 2^(i-d) · ρ^(i)_d · N(N-1)···(N-d+1), O(d,n) = prod_{t<d} (2N-2t-1) odd.

5. **Claim: v_2(E(i,d;n)) >= 1 for all i >= 1, i <= d <= 7i, even n.** Then the bracket is a 2-adic unit and
   v_2(a(n)) = v_2(C(2N,N)) = s_2(N) by Legendre/Kummer, which is the conjecture.
   * i >= 6: N(N-1)···(N-d+1) = d!·C(N,d), so v_2(E) >= i - d + v_2(d!) = i - s_2(d). Since
     d <= 7i < 2^i - 1 for i >= 6 (42 < 63, and the gap grows), d has at most i binary digits and is not
     2^i - 1, so s_2(d) <= i - 1 and v_2(E) >= 1.
   * 1 <= i <= 5 (finitely many pairs (i,d), d <= 35): m ↦ E(i,d;2m) = C(2m,i)·2^(i-d)·ρ^(i)_d·(15m)(15m-1)···(15m-d+1)
     is a polynomial in m of degree i+d with rational coefficients. `a402341_proof.py` checks with exact
     rationals that its values at m = 0, 1, ..., i+d all have 2-adic valuation >= 1. By Newton's forward
     difference formula f(m) = sum_k Δ^k f(0)·C(m,k), every value at a non-negative integer m is an integer
     combination of those i+d+1 values, so v_2(E(i,d;2m)) >= 1 for all m >= 0. ∎

The claim is sharp: E(1,1;n) = -7nN has valuation exactly 1 when n ≡ 2 (mod 4).

### Verification

`./venv/bin/python a402341_proof.py` — checks the polynomial identity of step 2 exactly, the expansion of step 3
against the definition for n = 2, 4, 6, 10, the first eight terms against OEIS (by direct polynomial powering
and by the entry's binomial-sum formula), performs the finite check of step 5, and re-tests the conjecture
directly for even n <= 400 (no counterexample). The statement concerns even n only; for odd n the proof does not
apply (15n is odd) and nothing is claimed.

### Prior art

The entry (created 2026-11-17) has only the parity comment and the conjecture. Sibling entries checked
(A005190, A025015) carry no such statement. A web search for 2-adic valuations of central coefficients of
(1+x+...+x^(2^k-1))^n found only the classical central-binomial case. No existing proof found. The same argument
should work for other 2^r in place of 16, with a different finite check; that is not carried out here.

---

## 3. A401159 — binary matrices with at most two 1's per row and column (trivial)

### Verbatim statements (A401159, fetched 2026-11-27, entry last edited 2026-11-18)

Name: "Triangle T(n,m) read by rows: the number of binary n X m matrices with at most two 1's in each row or column."

> Conjecture: T(n,2) = A086601(n).
> Conjecture: T(n,3) = 1 + n +11*n^2/4 +13*n^3/8 + n^4/8 +3*n^5/8 +n^6/8.

(A086601(n) = (A000217(n)+1)^2 = (1 + n + C(n,2))^2, offset 0. "Row or column" means each row and each column;
this reading reproduces the entry's data.) **Result: both true.**

### Proof

A column with at most two 1's can be chosen in A = 1 + n + C(n,2) ways.

* m = 2: the row condition is vacuous (rows have two entries), columns are independent: T(n,2) = A^2 = A086601(n).
* m = 3: a row violates the condition iff it is all ones. Count triples of columns (A^3) and remove those with a
  full row by inclusion–exclusion over the set S of rows required to be full: each column must contain S. For
  |S| = 1 a column has 1 + (n-1) = n choices, so n^3 triples for each of the n rows; for |S| = 2 every column
  equals S, one triple for each of the C(n,2) sets; for |S| >= 3 there are none. So
  T(n,3) = A^3 - n·n^3 + C(n,2) = (1 + n + C(n,2))^3 - n^4 + C(n,2),
  which expands to the conjectured polynomial (two polynomials of degree 6; identity checked exactly at 40 points).

`a401159_check.py` verifies the polynomial identity, brute-forces T(n,2) for n <= 8 and T(n,3) for n <= 7, and
compares with the OEIS data. Prior art: Mathar's linked note (a247158.pdf, 2014) tabulates the numbers and
gives a recurrence but no closed form for these columns. This is an exercise; a proof was presumably never
written down only because nobody bothered.

---

## 4. Candidate list and triage

Harvested with `fetch.py` (queries `conjecture keyword:new`, `conjecture keyword:changed`,
`"Conjecture: a(n) =" keyword:new`, `Conjecture: "same as"`), about 20 polite requests in total.

| Entry | Conjecture (abridged) | Triage |
|---|---|---|
| A400778 | row formulas for single-loop mirror curves | (b) transfer matrix — **done** |
| A400778 | T(n,k) <= 4^((n-1)(k-1)) | general n: no handle; partial result only |
| A402341 | v_2 of central coeff of (1+..+x^15)^n | 2-adic argument — **done** |
| A401159 | T(n,2) = A086601(n), T(n,3) polynomial | elementary — **done** |
| A001008 | Bala: H(n) = (1/m) Σ (-1)^(k+1)/k C(mk,k) C(n+(m-1)k,n-k) | follows from Lagrange inversion, but already proved (Tong Niu, arXiv:2604.23206, linked in entry) |
| A400974 | a(n) = A001511(n)·A384230(n) (2-dense divisor sublists vs. symmetric representation of sigma) | plausible target; needs the Pol/Hoft machinery; not attempted |
| A402435 | a(n) = n + 1 - v_2(A386381(n)) | not examined in detail |
| A401899 | a(4F(k)) = 3F(k), Laplacian eigenvalue multiplicities | possibly tractable; includes a vague "sparse set" clause; not attempted |
| A402181 | a(n) = A095412(n+5) for n >= 2 | digit-based; not examined |
| A060011 | same as digital root of trisection of Catalan numbers | looks false-or-hard; not examined |
| A000384 | "Empirically" number of bonds in ladder graph | tractable (transfer matrix); not attempted |
| A000085 | "Apparently" 2-adic valuation of involution numbers | known in the literature |
| A002487 | Yurramendi: frequency f(m,n) = phi(n) | likely classical; not checked |
| A002865 | Wiseman partitions conjecture | already answered in entry |
| A000312, A000203, A000045 | various | already marked proved |
| A000217 | sinusoidal-spiral genus; Sun distinct sums | vague / Sun list — skip |
| A000695 | tree construction of sums of powers | vaguely stated — skip |
| A139250 | toothpick substructure conjectures | hard to formalise — skip |
| A007323 | Bras-Amorós semigroup conjectures | famous, hard — skip |
| A064413 | EKG a(n) > n a.e. | hard — skip |
| A401897 | a(n) ~ 48n/π^2 | asymptotic; lattice-point analysis, not attempted |
| A401549 | conjectured continuation n = 16..20 | numerical optimisation — skip |
| A400942 | Hanson–Nash conjectures | already refuted in entry |
| A401900 | conjectural tree interpretation | checked n <= 8 only; bijective, uncertain — skip |
| A402170 | row-permutation conjecture (arXiv:2503.19696) | infinitude-type — skip |
| A402459 | no solution for n = 3 | infinitude-type — skip |
| A396363 | largest term conjecture | infinitude-type — skip |
| A401895 | a(n) = 1 only for n = 1, 2, 3 | digit problem, infinitude-type — skip |
| A402036, A399797, A401848 | every orbit terminates | Collatz-like — skip |
| A400520 | a(n) > 0 | existence for all n — skip |
| A402155 | walk statistics conjectures | probabilistic/asymptotic — skip |
| A399669, A400895, A399724, A399960, A401759, A401148, A402173, A402275, A402276, A398918, A402373, A402096, A402157 | primes / Goldbach / twin primes / Artin | excluded by brief |

## 5. Files

* `fetch.py`, `show.py` — cached OEIS access; `cache/` — raw JSON, b-file, author's program, Mathar's PDF.
* `mirror_tm.py`, `build6.py`, `prove_rows.py`, `prove6.log` — A400778 transfer matrix and certificates.
* `verify_independent.py`, `verify.log` — brute-force ray tracing and b-file comparison.
* `a400778_bound.py` — bound for min(n,k) <= 6.
* `a402341_proof.py` — A402341 finite check and direct tests.
* `a401159_check.py` — A401159 checks.
* `krylov_dim.py` — exploratory (dimensions of the Krylov spaces mod p).

## 6. What remains uncertain

* A400778: the proofs rest on the correctness of the transfer-matrix model of section 1.1. It is argued from
  the definition and confirmed by an independent brute force and by all 65 comparable b-file entries, but it is
  a computer-assisted proof, not a formalised one. The bound conjecture is open for min(n,k) >= 7.
* A402341: the proof is short and every step was checked by hand and by exact computation; the finite check
  (i <= 5) is machine-performed.
* Prior art was checked through the OEIS entries, their links and a few web searches; this is not an exhaustive
  literature search.
* The "odd number of spanning trees" reformulation in 1.5 is a remark, not a verified result of this work.
