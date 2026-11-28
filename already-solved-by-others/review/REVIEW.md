# Hostile review of `already-solved-by-others/`

Date: 2026-11-28. Reviewer: an independent AI referee (Claude Opus 5.5). No human review.
Scope: `oeis/REPORT.md`, `graffiti-344-AT-reading/REPORT.md`, `referee/REFEREE.md`, the scripts in those folders,
and the repository `README.md` entry for this folder.
I edited nothing outside `review/`, made no commits and submitted nothing anywhere. I wrote all scripts in `review/` myself;
I ran the authors' certificate script only to check that it reproduces.

## Verdict table

| Result | Mathematics | Statement matches source | First public proof (verified) | Formalized in Lean here? | Recommendation |
|---|---|---|---|---|---|
| A402341: v₂(a(n)) = s₂(15n/2), n even | **correct** | yes (verbatim) | Lean: `s66lem/conjectures`, 2026-11-26 07:15 UTC; then `the-omega-institute/trureturing` PR #34439, merged 09:47 UTC | no | keep; fix docs; do not formalize |
| A400778 rows 2–6 | **correct** (computer-assisted) | yes (verbatim) | C. Shtabtsovsky, Zenodo 10.5281/zenodo.24546586, registered 2026-11-26 01:22 UTC (all six conjectures, all n,k) | no | keep; fix docs; do not formalize the certificate |
| A401159: T(n,2), T(n,3) | **correct** | yes (verbatim) | Lean: `Cameron-Lyons/formal-math-lab`, 2026-11-23 06:01 UTC (T(n,3)); `nktkt/math` 2026-11-25; `s66lem/conjectures` 2026-11-26 (both) | no | keep; **fix docs (prior art wrong)**; do not formalize |
| WOWII 344, A(T) variant | **correct**, conditional on DHH (2013) | **no**: the catalogue uses A(T̄); the variant is a different statement | catalogue form: `vjdad4m/maths`, Lean, 2026-11-25 23:59 UTC; it implies the variant through A(T̄) ≤ A(T), already proved in this repo's Lean | no | **fix `REPORT.md` (critical)**; do not formalize |
| WOWII 372 (also in the 344 folder) | correct as far as checked | yes | Gebendorfer, DOI 10.13140/RG.2.2.25035.55849 (registered 2026-10-28); Lean repo `8xp4jtb47i5h/wowii372-lean` (created 2026-11-25) | no | keep as a rediscovery; mention it in README |

All five mathematical arguments survived. The problems are all in the documentation: one critical, two major, several minor.

---

## 1. Proofs

### 1.1 A402341

**Statement.** I fetched the OEIS entry on 2026-11-28. Name: "Central (largest) coefficient of (1 + x + x^2 + ... + x^15)^n.", offset 0.
"Conjecture: for even n, the 2-adic valuation of a(n) equals A000120(15*n/2). Verified for n <= 1500." The report quotes this exactly.
The entry is unchanged since revision #13 (2026-11-17), and no proof has been proposed on OEIS.

**Line by line.**
- Steps 1–2: Q(y) = y^-15 P(y²) = ∏ (y^(2^j) + y^-(2^j)). I checked u^15·(1+2ρ(u^-2)) = Σ_{e odd, |e|≤15} y^e as an exact Laurent-polynomial identity. 1+2ρ ≡ 1 (mod 2), so ρ ∈ vZ[v]. deg ρ = 7.
- Step 3: the expansion a(n) = Σ C(n,i) 2^i ρ^(i)_d C(2N−2d, N−d) equals a(n) exactly for all even n from 2 to 40. The exponents 15n − 2d ≥ n ≥ 0 because d ≤ 7i ≤ 7n.
- Step 4: C(2N−2d, N−d)/C(2N,N) = ∏_{t<d} (N−t)/(2(2N−2t−1)), which I checked by hand. This needs N − d ≥ 0, which holds since d ≤ 7n < 15n/2.
- Step 5, i ≥ 6: v₂(E) ≥ i − d + v₂(d!) = i − s₂(d). Since d ≤ 7i < 2^i − 1, d has at most i bits and is not 2^i − 1, so s₂(d) ≤ i − 1. Checked for 6 ≤ i ≤ 2000. This step also uses C(n,i), ρ^(i)_d and C(N,d) being integers, which they are.
- Step 5, i ≤ 5: m ↦ E(i,d;2m) is a polynomial of degree ≤ i+d. I confirmed that the (i+d+1)-th and (i+d+2)-th forward differences vanish. All differences Δ^k f(0), k ≤ i+d, have v₂ ≥ 1 (the minimum is exactly 1). Newton's formula then gives v₂ ≥ 1 at every m ≥ 0. I also checked spot values at m ≈ 10^6, 2^40 and 3·2^33. The authors check values rather than differences, which is equivalent.
- Conclusion: the bracket is a 2-adic unit, so v₂(a(n)) = v₂(C(2N,N)) = s₂(N) by Kummer. The proof is sound. The sharpness remark E(1,1;n) = −7nN is confirmed.

**Brute force** (`a402341_review.py`). a(n) comes from repeated prefix-sum convolution, not the entry's formula. All 830 b-file terms (n = 0..829) match, and the conjecture holds for every even n ≤ 4000. The OEIS check went to 1500, the authors' to 400 and the earlier referee's to 2200. Log: `a402341_review.log`.

### 1.2 A400778, rows 2–6

**Statement.** Fetched 2026-11-28. Approved revision #35. The five conjectures and "for k >= 4 / k >= 6 / k >= 6" are quoted verbatim in the report, and the definition in §1.1 matches the entry's comments (45° rays, reflection at the border and at mirrors, straight through elsewhere).

**Logic.** I re-read `prove_rows.py`:
- The mod-p rank only locates D. The relation Σ c_j w_j = 0 is solved over Q and then verified exactly on every coordinate, with c_D ≠ 0, so nothing depends on the prime.
- Each residual t_k is a combination of T(k−1−i) with indices ≥ k0 − r ≥ 1, so it satisfies the same order-D recurrence. D consecutive zeros therefore force t ≡ 0. This is sound.
- The proof depends on the transfer model T(n,k) = u·M^(k−1)·v0. The model is argued from the definition and has now been confirmed by four independent computations: the authors', the earlier referee's and mine, plus the prior-art closed formula.

**Reproduction.** I re-ran the authors' `prove_rows.py 2 3 4 5` and `build6.py 6 && prove_rows.py 6` from a scratch copy. The relations are identical to the report and `prove6.log`, and all residuals are 0.

**Brute force** (`mirror_review.c`, `a400778_review.py`). My C program computes two characterisations for every placement:
1. union-find over the 4nk diagonal segments, straight from the OEIS wording;
2. the "odd number of spanning trees" criterion: the reduced Laplacian of the no-mirror dot graph is invertible over GF(2).

Both agree with each other and with OEIS on 19 grids. These include 1×1, 1×5, 5×1, (2,2..11), (3,2..6), (4,3), (4,4), (4,5), (5,3) and (6,3). Log: `mirror_review.log`.

On the b-file (all 136 terms):
- The five row formulas hold on all 52 entries they apply to. They also hold at the earlier starts (4,3), (5,5) and (6,5) claimed by the report.
- The prior-art product formula, evaluated in 250-digit arithmetic, matches all 136 terms.
- The bound conjecture and its equality case hold on every term.

Side result: the GF(2) criterion agrees on every grid I tested. The report's remark in §1.5 ("odd number of spanning trees") is therefore consistent with the data, but it is still not proved there.

### 1.3 A401159

**Statement.** Fetched 2026-11-28. Name: "Triangle T(n,m) read by rows: the number of binary n X m matrices with at most two 1's in each row or column.", offset 1,1.
"Conjecture: T(n,2) = A086601(n)." "Conjecture: T(n,3) = 1 + n +11*n^2/4 +13*n^3/8 + n^4/8 +3*n^5/8 +n^6/8."
A086601 = (A000217(n)+1)², offset 0. The report quotes all of this exactly. The "each row and each column" reading reproduces every b-file term.

**Proof.** The m = 2 case is immediate. For m = 3, inclusion–exclusion over the forced-full rows gives A³ − n·n³ + C(n,2): for |S| = 1 each column has n choices, for |S| = 2 each column must equal S, and |S| ≥ 3 is impossible. The algebra is correct, and the result equals Mathar's polynomial. This is the same argument as the three earlier Lean proofs (§2).

**Brute force** (`a401159_review.py`):
- full enumeration of 2^(nm) matrices for every b-file entry with nm ≤ 20;
- a column-by-column count for m = 2, 3 and n ≤ 12;
- all 48 b-file terms;
- the polynomial identity at 50 points.

Everything agrees. Log: `a401159_review.log`.

### 1.4 WOWII 344, A(T) variant

**Statement (critical finding F1).** The live catalogue (`…/wowii/files/conjectures.json`, fetched 2026-11-28) reads, for id 344, status "open":
`γt ≤ A(<span style="text-decoration: overline">T</span>) -1 + number of components of <N(L) ∪ L>`, which is **A(T̄)**.
Entries 342 and 343 also use T̄.

The folder proves the statement with **A(T)**. The README says so. But `graffiti-344-AT-reading/REPORT.md` quotes the statement without the overline and calls it "Resolved (proved): … Conjecture 344". It does the same for 343. `referee/REFEREE.md` §4 likewise says "matches original statement: yes".

**Proof of the variant.** Both steps are correct:
- Lemma: if <S∪L> is connected then V = S∪L and γt ≤ A(T). I re-derived every step: each component of T − w contains a leaf of T; the star case; and for |S| ≥ 2, S is a total dominating set with |S| ≤ |L| ≤ A(T).
- Case c ≥ 2: this follows from DHH, γt(T) ≤ a(T)+1 (Discrete Appl. Math. 161 (2013) 349–354), which is cited, not re-proved.

**Brute force** (`g344_review.py`). All 5445 trees with 3 ≤ n ≤ 14 are generated by my own rooted-tree generator; the counts match A000055. γt is computed by subset brute force, not a DP. The following all hold with no failure: the variant, the catalogue form, DHH, both lemma claims and A(T̄) ≤ A(T). The variant's equality cases are P3, P4, P6, P10 and P14, consistent with the authors' 6 up to n = 18.

**Relation to the catalogue form.** This repository proves `Graffiti343.half_le_compl_le_tree`: ⌊n/2⌋ ≤ A(T̄) ≤ A(T) for trees with n > 2. I re-ran `AuditComplement.lean`: it uses only propext, Classical.choice and Quot.sound. So the catalogue statement implies the variant. The variant is strictly weaker than the catalogue statement, which `vjdad4m/maths` proved (§2).

### 1.5 WOWII 372 (in the same folder)

Lemma 1 (γt ≥ (2/3)(vc+1)) is correct: I re-derived the edge count. The reduction to 256 residue trees is plausible. I re-ran the authors' `check372.py 11`: 256 certificates and 20,736 extension tuples pass. I did not write an independent checker for 372 because it is outside the four requested results. The report already says that 372 is a rediscovery.

---

## 2. Prior art (verified only from GitHub API, OEIS history, DataCite)

| Result | Who / where | When (UTC) | What exactly | How I verified |
|---|---|---|---|---|
| A402341 | `s66lem/conjectures`, `lean/Conjectures/HussainA402341.lean` | first commit 2026-11-26 07:15:15 | `oeis_A402341_conjecture : Even n → padicValNat 2 (a402341 n) = (digits 2 (15n/2)).sum`, via a general `centralPolyCoeff r` (base 2^r) lemma; 0 `sorry` in the first commit | GitHub commits API, file at first SHA |
| A402341 | `the-omega-institute/trureturing` PR #34439 (issue #34422, 08:05) | created 09:32:02, merged 09:47:14 | `result : Even n → 0 < coeff ∧ padicValNat 2 coeff = (digits 2 (15n/2)).sum`, where coeff = coefficient of x^(15n/2) in (Σ_{j<16} X^j)^n. The statement matches the conjecture | PR API and patch |
| A402341 | `ndesmo/leaning` issues | from 2026-11-25 21:26 | attack and notes, not a proof at that time | issue search |
| A400778 | C. Shtabtsovsky, Zenodo DOI 10.5281/zenodo.24546586 | DataCite registered 2026-11-26 01:22:01 | closed product formula for all n,k. Its row corollary lists exactly the five row conjectures, with starts k ≥ 3, 5, 5, and the inequality corollary with its equality case | DataCite API; OEIS history #36–37 (proposed, 2026-11-26 09:57 EST, not yet approved); the paper's LaTeX in the earlier referee's download; formula checked on all 136 b-file terms |
| A400778 | trureturing issue #34493 | 2026-11-26 13:08:58, closed | T(2,k) = 4^(k−1) only | issue API (the earlier referee wrote 13:48; the API says 13:08) |
| A401159 | `Cameron-Lyons/formal-math-lab`, `three-column-matrices/` | 2026-11-23 06:01:26 (commit `fa80046`, files added) | Lean `mathar_polynomial : 8·card = n^6+3n^5+n^4+13n^3+22n^2+8n+8`, i.e. the T(n,3) conjecture; the README also cites Adler–Ross 2001, which I did not check | commits API, file at first SHA |
| A401159 | `nktkt/math`, `research/mathar_three_columns/` | 2026-11-25 13:55:02 | Lean `count_three_columns`: T n 3 + n^4 = (1+n+C(n,2))^3 + C(n,2), same inclusion–exclusion; 0 `sorry` | commits API, file at first SHA |
| A401159 | `s66lem/conjectures`, `lean/Conjectures/MatharA401159.lean` | 2026-11-26 12:19:25 | both conjectures (`mathar_A401159_conj1`, `conj2_nat`, `conj2_rat`); 0 `sorry` | commits API, file at first SHA |
| A401159 | OEIS history #10–11, Emanuele Micheletti | 2026-11-27 14:38 (proposed, not approved) | "[Conjecture proved by …]" on both formulas | OEIS history page. This comes **after** our first public commit `ca64beb` (2026-11-27 04:45:32 UTC; repository created 04:45:39 UTC), but our proof came after the three Lean proofs above |
| WOWII 344 (catalogue, A(T̄)) | `vjdad4m/maths`, `graffiti-344/Proof344.lean` | 2026-11-25 23:59:23 (repository created 20:33:37) | `conjecture344 : G.IsTree → 2 < card V → γt G ≤ annihilationNumber Gᶜ − 1 + supportLeafComponents G`, derived from DeLaViña–Larson–Pepper–Waller (catalogue 332); "does not claim research priority" | commits API, file contents (not compiled by me) |
| WOWII 372 | J. J. Gebendorfer, DOI 10.13140/RG.2.2.25035.55849 | DataCite registered 2026-10-28 17:24 | title: "…A resolution of Written on the Wall II Conjecture 372 on its defined domain" | DataCite API |
| WOWII 372 | `8xp4jtb47i5h/wowii372-lean`, `josh-hurst/wowii372-additive-lean` | repositories created 2026-11-25 16:16 and 2026-11-26 04:23 | Lean (contents not read) | repository API |
| WOWII 372 | formal-conjectures PR #8305 | 2026-11-26 07:35, **still open** | "mark solved and link Palomar proof" | PR API |

I did not compile any of the external Lean files.

---

## 3. Findings

| # | Severity | Where | Finding |
|---|---|---|---|
| F1 | **critical** | `graffiti-344-AT-reading/REPORT.md` §0, §4, §6, §7 | The report quotes 344 (and 343) with A(T), without the overline, and headlines "one conjecture resolved by proof … Conjecture 344", "status correction for two list entries" and "no resolution found". All of this is false for the catalogue statement: it uses A(T̄), and `vjdad4m/maths` proved it on 2026-11-25. Nothing inside the file says it addresses a misreading or that others were first. A reader who lands on the file directly gets a wrong claim. Fix: add a banner at the top stating (a) the catalogue reads A(T̄), and this file proves the A(T)-variant, which is not a catalogue conjecture; (b) the catalogue form was proved by vjdad4m on 2026-11-25 23:59 UTC; (c) the variant follows from that together with `half_le_compl_le_tree`; (d) no priority is claimed. Also correct "Theorem 1 (WOWII 344)" to "Theorem 1 (A(T)-variant of WOWII 344)" and the 343 corollary likewise. |
| F2 | **major** | `referee/REFEREE.md` §3, verdict row; `README.md` table row | A401159 is reported as "no prior proof found" / "New?: no prior proof found", and the README cell lists only A402341, A400778 and 342/344. Three public Lean proofs predate ours (2026-11-23, 11-25, 11-26). Fix: add them with dates, in the README cell too. |
| F3 | **major** | `oeis/REPORT.md` (whole file) | The file still presents three results as "proved" with "No existing proof found" (§1.6, §2 prior art) and lists the A400778 bound as "open in general" (§1.5, summary table). It carries no not-first notice. The README and the referee report correct this, but the report itself does not. Fix: add a top banner (not first; no priority; who proved each result first, with dates) and mark §1.5 "proved by Shtabtsovsky (Corollary 3)". |
| F4 | major | `referee/REFEREE.md` §4 verdict "matches original statement: yes" and "Errors…: repo/REPORT.md: no error found" | Wrong for the reason in F1: the referee read the same overline-stripped text. Fix: add an erratum line at the top of REFEREE.md pointing to this review. |
| F5 | minor | `referee/REFEREE.md` §1 prior art | A402341: `s66lem/conjectures` (Lean, 07:15 UTC) predates the trureturing PR cited as "decisive" (09:47 UTC). The conclusion "not new" is unchanged. |
| F6 | minor | `README.md` | The README does not mention that the 344 folder also contains a full proof of WOWII 372, which is also not first (Gebendorfer 2026-10-28). The 344 report does say so. |
| F7 | minor | `graffiti-344-AT-reading/REPORT.md` §5 | "formal-conjectures PR #8305 … marks it solved": the PR is still open, so it *proposes* to mark it solved. |
| F8 | minor | `referee/REFEREE.md` §2 | trureturing issue #34493 time: the API says 2026-11-26 13:08:58 UTC, not 13:48. |
| F9 | minor (reproducibility) | all three reports | They reference `cache/`, `venv/`, `src/`, `dl/` and paths under `conj/…`, none of which are in the repository, and run commands such as `./venv/bin/python`. Also, `prove_rows.py 6` needs `M6.npz` from `build6.py`. Fix: one line per report naming the dependencies (numpy, scipy; networkx for `verify344.py`; mpmath for `shtab_check.py`) and stating that the downloaded sources are not included. |
| F10 | cosmetic | `oeis/REPORT.md` §1.1 | The report says there are (2n−1)!! states; only n! are reachable. This is harmless (already noted by the earlier referee). |

**Documentation check (task 3).**
- The repository README claims no priority for this folder and calls it "kept for reference only".
- None of the documents attributes another person's result to us. The opposite risk is real: F1 and F3 present our proofs as resolutions without crediting earlier work inside those files.
- Credit to Shtabtsovsky, trureturing, vjdad4m and Gebendorfer appears only in REFEREE.md and in the README. Credit to the A401159 provers appears nowhere.

---

## 4. Lean (task 4)

None of these results is formalized in this repository:
- `lean/` has no module for A402341, A400778, A401159, WOWII 344 or 372, and none is listed in `lakefile.toml`.
- The only related Lean here is `Graffiti343` (definitions of γt and A, and `half_le_compl_le_tree`). I checked its axioms (`AuditComplement.lean`: propext, Classical.choice, Quot.sound only) because F1's corrected statement relies on it.

There was nothing else to build.

## 5. Recommendations (task 5)

| Result | Action | Formalize? |
|---|---|---|
| A402341 | **Keep**; fix banner/prior art (F3, F5). | **No.** Two public Lean proofs exist, one in a generalized form for 2^r. A third adds nothing. |
| A400778 rows 2–6 | **Keep**; fix banner and §1.5 (F3). | **Not the certificate.** It needs a Lean model of mirror curves plus a proof that the transfer matrix is correct: hundreds of lines for a result that is superseded. If formal work is wanted here, the useful target is Shtabtsovsky's product formula or its inequality corollary, which has no Lean proof that I found. That would be a new project, not a short proof. |
| A401159 | **Keep**; fix prior art (F2). | **No.** Three Lean proofs exist. |
| WOWII 344 variant | **Fix** (F1, F4). | **No** for the variant: it is not a catalogue conjecture, and it is already a corollary of public Lean (vjdad4m) plus our `half_le_compl_le_tree`. The one cheap and useful contribution I see is a **statement-only** PR to `google-deepmind/formal-conjectures` adding WOWII 342/343/344 with A(Gᶜ), tagged solved, with links to vjdad4m, levzzz5154 and our 343. The earlier report found no FC entries for 342–344. That is outward-facing work and needs the owner's decision. |
| WOWII 372 | **Keep** as a rediscovery; mention it in README (F6), fix the wording in F7. | **No** (two Lean repositories exist). |

Overall: keep the folder. The mathematics is sound. Apply F1–F4 before anyone treats this folder as a record; they are text-only edits.

## Files in `review/`

- `a402341_review.py`, `a402341_review.log`: §1.1 (run with argv `b402341.txt 4000`).
- `mirror_review.c`, `mirror_review.log`: brute force, two characterisations; build with `gcc -O2 mirror_review.c -o mirror_review`, run as `mirror_review n k`.
- `a400778_review.py`, `a400778_review.log`: b-file, row formulas, product formula, bound (argv `b400778.txt mirror_review.log`).
- `a401159_review.py`, `a401159_review.log`: §1.3 (argv `b401159.txt`).
- `g344_review.py`, `g344_review.log`: §1.4 (argv `14`).

The OEIS b-files and the catalogue JSON were downloaded to a scratch directory and are not included.
