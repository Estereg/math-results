# Literature, credit and contacts audit: our work on Liu, arXiv:2306.08824

Date: 2026-11-28. Referee: an independent literature agent (Claude). I wrote only this directory: `REVIEW.md`, `QUERY_LOG.md` and the `dl-*` downloads. I committed nothing and contacted no one.

Objects audited: `paper/liu-psd.tex`, `REPORT.md`, `VERIFICATION.md`, `review-2/REVIEW.md`, and the top-level `README.md` (lines 22–44). Every query is listed in `QUERY_LOG.md`.

## 0. Bottom line

| Severity | Finding |
|---|---|
| **Major (credit)** | Two of our claims were posted publicly on 2026-08-14, more than three months before our work, and we do not cite that posting: the **gap in Liu's Theorem 12** and the **11-parameter repair with independent weights**. The source is an anonymous Zenodo record, [doi:10.5281/zenodo.21938497](https://doi.org/10.5281/zenodo.21938497), with GitHub `ipitchford/frankl-concavity-obstruction`. The same note proves a **coercive PSD bound of the same type as our Theorem A**, by the same first step (discarding the Gram terms of `G(I)`), but only for `ℓ² ≤ 123/500`, not for Liu's `ℓ = 1`. The paper, REPORT, VERIFICATION and README currently present the gap and the repair as our own findings. |
| Moderate (credit) | Moffat's 2026 GitHub paper uses the same per-component slicing as our repair. Costa's single-author Zenodo record of 2026-08-23 is the first proof of `c_UC ≥ c_L`. Neither is cited. |
| Minor | Bibliography gaps: Pebody, Liu's CISS version, the Costa–Sadhu Zenodo concept DOI, Cambie v2. The state of the art on the constant is out of date. |
| Holds up | **PSD hypothesis at `ℓ = 1`, Theorem A, Corollary B, Theorem C, the divergence proposition, and the formula (80) error.** For each, I found no prior art in the sources searched (§4). |

Nobody has refuted the hypothesis. Nobody has proved it at `ℓ = 1`. I found no erratum, v2, thesis or later paper by Liu on this topic: arXiv still has only v1, and his CV (updated 2026-10-29) lists only the CISS 2024 version. I found no public mention of the (80) error.

## 1. Prior-art table

| Work (date, venue) | What it contains that bears on us | Overlap | Severity |
|---|---|---|---|
| **Anonymous, "A concavity obstruction and repaired support reductions in a Frankl entropy programme"**, v0.2.0-candidate, Zenodo [10.5281/zenodo.21938497](https://doi.org/10.5281/zenodo.21938497) (concept 21938496), 2026-08-14. GitHub `ipitchford/frankl-concavity-obstruction`, one release, same day. Unrefereed; AI-assisted. | (a) **Thm 2.2.** For `p = 1−x` and every `0 < ℓ ≤ 1`, an admissible direction of positive curvature for Liu's joint objective under the aggregate constraints (76)–(77): `P = ½δ₁+¼δ₀+¼δ_{1/2}`, `ν = δ₀−δ_{1/2}`, `q = ½`, second derivative `2βh((4+ℓ²)/16) > 0`. It "invalidates the printed joint-concavity inference in the proof of Theorem 12 of arXiv:2306.08824v1, including the 'sufficiently small ℓ' regime". (b) **Thm 3.3.** Each component's own two moments are fixed and minimized separately, giving at most 3 atoms per component with **independent weights**: "eleven scalar variables … plus q", for **general (continuous) laws** by compactness and extreme points (Winkler 1988, Pinelis 2016). It is conditional on (c). (c) **Thm 3.2 / 4.1.** For `0 ≤ s ≤ 123/500` and `∫dµ = ∫x dµ = ∫x² dµ = 0`: `−H_s(µ) ≥ (1−U) Σ_{k≥3} M_k²/(k(k−1))` with `U < 0.559042`. The proof expands `(1+u)log(1+u)` and `G(K_s)`, drops nonnegative squares, and bounds an odd-row operator by a trace-class tail that needs `4s < 1`, plus an exact rational Gershgorin certificate (200 rows). | (a) is **our Theorem 12 gap**: same location, same mechanism, different direction (we use `δ_{0.7}−δ_{0.1}`). We add only "every polynomial `p`, small `l`". (b) is **our repair proposition**, in a stronger form (general laws), for `τ ≤ 0.246`. At `ℓ = 1` the same argument goes through with our Theorem A in place of their Thm 3.2. (c) shares our first reduction (Prop. 2.3, the Gram term). Its range `s ≤ 0.246` (`ℓ ≤ 0.496`) excludes Liu's hypothesis `s = 1`, and its method cannot reach `s ≥ 1/4`. | **Major.** Must be cited in the abstract, §1, §6.1 and the README. |
| **A. Moffat, "The ceiling of the single-letter entropy method for the union-closed sets conjecture, and a protocol that reaches it"**, GitHub `moffatstudio/union-closed-constant`, release v1.1/v1.2, 2026-09-08/10. Not on arXiv, OpenAlex or S2. | Ceilings `0.3830993` (Lean) and `c** = 0.382885260`. A new conditionally i.i.d. kernel certifies `0.38284` **under two numerical hypotheses**, explicitly modelled on Liu's Theorem 13. **Prop. 5.4 "atom budget"** fixes `∫x dP_j`, `∫g₂ dP_j`, `∫g₃ dP_j` **for each j separately** and applies Bauer's principle on `𝓜₀×𝓜₁`, giving ≤ 4 atoms per law and 17 parameters. He calls this "Liu's Theorem-12 argument, generalised". His Hypothesis 5.3 ("inertia") is the analogue of Liu's PSD hypothesis for his kernel; for Liu's kernel he reports `k = 1` numerically. | Same per-component mechanism as our repair, for another kernel and with general laws. He does **not** say that Liu's printed proof has a gap. His transcript of Liu (`literature/2306.08824_liu.md`) restates Liu's aggregate-constraint proof without comment, and lists (79)–(80) without remark. | Moderate. Cite as related work for the repair. |
| **S. Costa, "Beyond Liu's 0.382709 threshold for the union-closed sets conjecture"**, Zenodo [10.5281/zenodo.22072655](https://doi.org/10.5281/zenodo.22072655), 2026-08-23, single author | Proves `c_UC ≥ c_L` and `c_L + 2·10⁻⁵`. Costa–Sadhu cite it as [5]. | Priority for "the constant of Theorem 13 has been proved". We credit only Costa–Sadhu. | Moderate |
| Costa–Sadhu, arXiv:2610.02295 (2026-10-01); Zenodo concept [10.5281/zenodo.22640478](https://doi.org/10.5281/zenodo.22640478) (v1 = 22640479, 2026-09-07, titled "Near-optimal mean-weighted product bounds…"; v2 = 22727713, 2026-09-12, arXiv title) | Bypass the hypothesis with pointwise product bounds. No "semidefinite"; no Lemma 11 / Theorem 12 / (80). | None (confirmed) | — |
| Jiang, arXiv:2609.08291 (2026-09-08) | `0.38288525`; calls Liu's value obtained "under numerically verified hypotheses". No PSD discussion. | None | — |
| Bhattacharjee–Bhattacharya, "Attaining the entropy limit for union-closed families", Zenodo concept [10.5281/zenodo.23480218](https://doi.org/10.5281/zenodo.23480218) (v1.2.1 = 23645724, 2026-10-25; GitHub `creelie/eUUR` / `anaxia-research/eUUR`). Unrefereed | Claims `c_UC ≥ C* = 0.38288525996…`, the "exact limit" of the Liu–Jiang method. Their footnote says Liu's value "rested on numerically verified hypotheses". | None on PSD. Context for our intro. | Minor |
| Maspero, GitHub `gregomaspero/union-closed-entropy-bound` (2026-10-16). Unrefereed | Claims `p ≥ C* + κ/log N`. | None on PSD | Minor (context) |
| Wang, arXiv:2609.25101; Devale–Phillips–Ramaswami, arXiv:2611.06677; Hu–Shi–Zhou 2507.11008; Hachimori–Kashiwabara 2504.13454, 2511.19833, Graphs Combin. 2024; Colbert 2412.18740; Das–Wu 2412.03862; Lu–Raz 2405.10639; Wakhare (JAT 2025); Cambie 2306.12351, 2212.12500v2 | These are the other citers of Liu (S2 and OpenAlex agree: 14). They cite Liu's constants only. | None | — |
| AHS, arXiv:2211.11731 / EJC 31(3) P3.35 (2024) | **Lemma 5**: concavity of `µ ↦ ∬h(xy)` on fixed-mean sets, proved by a CDF/integration-by-parts argument with nonnegative series coefficients. | Our attribution "positive semidefiniteness … proved by AHS" is correct. The exact moment identity `Σ M_k²/(k(k−1))` is not in AHS; it also appears in the anonymous note, eq. (3.2). Our paper derives it, which is fine. | — |
| Research logs: wustep/maths `ATTACK.md`, senamakel/math-superagent, Joe975/math-lab, nuki019/union-closed-03830, grandchallenge/MATHSOLVE | They list Liu's PSD hypothesis as unproved ("Do not claim: … that Liu's PSD hypothesis has been proved"). None mentions (80) or the Theorem 12 gap. | None | — |
| MathOverflow / Math.SE (2023-06 to now), zbMATH (58 union-closed documents, 2023–26) | Nothing on Liu's hypotheses | None | — |

**PSD-type results for kernels `h(xy·…)` / `log(1−I)` in this literature.** I found these:

- AHS Lemma 5: the i.i.d. kernel `h(xy)`, mean fixed.
- Liu, Lemma 11: `h(xy + l²f f)` for small unspecified `l`, proved perturbatively.
- Anonymous Thm 4.1: `h(K_s)` for `s ≤ 123/500` with an explicit coercive constant 0.4409.
- Moffat Hypothesis 5.3 and the inertia counts: numerical only.

None treats `s = 1`. None uses Taylor coefficients of `φ((1−a)(1−b))`, weighted-ℓ² decay or an exact head matrix. None formalizes anything in Lean beyond Moffat's ceilings.

## 2. Credit and bibliography findings

| # | Severity | Location | Issue | Fix |
|---|---|---|---|---|
| B1 | **Major** | paper abstract (l. 82), §1.3 bullet 2 (l. 173), §6.1 (l. 510–539), §8 limitations; README l. 44; REPORT §0 note; VERIFICATION §5(a), §10 | The Theorem 12 gap and the independent-weight 11-parameter repair are presented as ours ("We point out a gap…", "documents and repairs it"). Both appear in Anonymous (2026-08-14), Thms 2.2 and 3.3. | Cite it. Reword along these lines: "Anonymous [An26] observed that the joint-concavity step in the proof of Theorem 12 fails for every 0<ℓ≤1 when p=1−x, and gave the independent-weight reduction (11 variables) for ℓ² ≤ 123/500, for general laws. We give a second admissible direction, extend the observation to every polynomial p for small l, and note that with Theorem A the reduction of [An26, Thm 3.3] holds at ℓ=1. We formalize the finitely supported case in Lean." Drop or weaken "a repair … that we prove". |
| B2 | **Major** | §1.3 "We found no earlier proof…" (l. 177); §1.4 Method; REPORT §3 Remarks ("new ingredients: discarding G(I)−G(xy) as a Gram term") | The closest prior result to Theorem A is not cited: Anonymous Thm 4.1, a coercive PSD bound for `s ≤ 123/500` with the same Gram-term first step. | Cite it as a partial result for `ℓ ≤ √(123/500) ≈ 0.496`. Say that our contribution is the case `s = 1` (Liu's hypothesis), which their trace-class method cannot reach (`4s < 1`), and the route via `φ((1−a)(1−b))`. Remove "new" from the Gram-term step. |
| B3 | Moderate | §6.1 repair paragraph | Moffat's Prop. 5.4 uses the same per-component slicing, applies Bauer's principle on `𝓜₀×𝓜₁`, and works for general laws. | Cite Moffat as related work. Also cite Winkler (1988), *Math. Oper. Res.* 13(4):581–587, doi:10.1287/moor.13.4.581 (verified on Crossref), for the extreme-point count in the general-measure step that the paper leaves open. |
| B4 | Moderate | abstract l. 82; §1.3 bullet 3 (l. 174) | "The constant of Liu's Theorem 13 has already been proved … by Costa and Sadhu". The first proof is Costa's single-author Zenodo record 22072655 (2026-08-23). | Add it: "by Costa [Co26] and Costa–Sadhu [CS]". |
| B5 | Minor | bib `CS` | It cites v1 (22640479), which has the other title. | Cite the concept DOI 10.5281/zenodo.22640478. Its current version (22727713, 2026-09-12) has the arXiv title. |
| B6 | Minor | bib `Liu`; §8 "We did not consult the CISS 2024 proceedings version" | The CISS version is not in the bibliography. | Add: J. Liu, in *2024 58th Annual Conference on Information Sciences and Systems (CISS)*, IEEE, 2024, pp. 1–6, doi:10.1109/CISS59072.2024.10480167. Page range from Crossref; the anonymous note prints pp. 7–12, so use Crossref. The full text is paywalled; I could not read it either. |
| B7 | Minor | §1.1 l. 90 | Pebody independently reached `(3−√5)/2` and is missing from the list. | Add L. Pebody, *Extension of a method of Gilmer*, arXiv:2211.13139, 2022 (verified on arXiv). |
| B8 | Minor | bib `Cambie` | v2 exists (16 Feb 2025). | Optionally cite arXiv:2212.12500v2. |
| B9 | Minor (context) | §1.3 bullet 3 | The state of the art is out of date. Since October 2026 there are unrefereed claims of `C* = 0.38288525996…`: Bhattacharjee–Bhattacharya (Zenodo 23480218) and Maspero (GitHub). Moffat proves a ceiling `c**` under a hiding hypothesis. | One sentence of context, or "the best bounds currently claimed". This does not affect "we do not improve any bound". |
| B10 | OK | AHS, BS, CL, Gilmer, Jiang, Lean4, Mathlib, Sawin, Yu | Verified against arXiv / Crossref by review-2; I spot-checked AHS (Crossref: EJC 31(3) P3.35, 2024-09-20). | — |

Liu's code is cited by URL in §6.2, which is correct. Moffat records SHA-256 hashes for `frankl3/5/7.m` (2026-09-10); review-2's copies could be compared against them.

## 3. Contacts

Already contacted: **no one**.

| Who | Why | Public channel | Recommendation |
|---|---|---|---|
| **Jingbo Liu** (UIUC Statistics), the author | Our work concerns his paper: a proof of his §V-A hypothesis at `ℓ = 1`, the error in (80), and the fact that his posted `frankl7.m` implements it. He may not know about the Theorem 12 gap: the anonymous package says no correction contact was made ("No correction or withdrawal contact is published"). | The email printed in arXiv:2306.08824v1 (`main.tex` l. 53) and on his CV and homepage (`jingbol@illinois.edu`). He has no public repository for this paper. | **Yes, contact him**, after fixing B1–B4 so that the message credits the August 2026 note. Send one short, factual email with links to the paper PDF and the Lean files. Point out (80) and `frankl7.m` separately, and offer the exact check script. Make no claim about the CISS text, which neither we nor the anonymous author could read. |
| The anonymous author of Zenodo 21938497 (GitHub `ipitchford`) | Our Theorem A settles their PSD statement at `τ = 1`, which makes their Thm 3.3 unconditional at Liu's `ℓ = 1`. We also overlap with their Thm 2.2. | A GitHub issue on `ipitchford/frankl-concavity-obstruction`. No email is published. | Recommended, after B1/B2 are fixed. |
| A. Moffat (`moffatstudio/union-closed-constant`) | Their Hypothesis 5.3 is the analogue of the PSD hypothesis for their kernel; our method could address it. They reproduced Liu's check. | A GitHub issue | Optional |
| S. Costa, A. Sadhu | They bypass the hypothesis. Our paper cites them. | Emails in arXiv:2610.02295 | Optional and low priority |
| wustep/maths (`ATTACK.md` says "Do not claim … Liu's PSD hypothesis has been proved") | Its status line becomes outdated. | A GitHub issue | Optional |
| google-deepmind/formal-conjectures (`OptimizationConstants/6a.lean` cites 2306.08824); MathWorld "Union-Closed Sets Conjecture" | No bound changes. Liu's Theorem 13 stays conditional on §V-B. | — | Not needed |

## 4. Originality verdicts

These cover the sources searched: S2 and OpenAlex citations (14 each), arXiv API, Zenodo, GitHub, zbMATH, Crossref, StackExchange, Liu's homepage and CV, and every full text in §1. Google Scholar was not queried. Semantic Scholar keyword search was rate-limited. GitHub code search was partly rate-limited (QUERY_LOG #14). The CISS text was not accessible.

| Result | Verdict |
|---|---|
| Liu's PSD hypothesis (`ℓ = 1`, `p = 1−x`), general finite signed measures | **No prior art found in the sources searched.** The closest partial result is Anonymous 2026, Thm 4.1, for `ℓ² ≤ 123/500`; it must be cited. Liu's Lemma 11 covers small `l` only. |
| Theorem A (coercivity 49/100 under `M₁ = M₂ = 0`; strictness; zero set) | **No prior art found in the sources searched** at `s = 1`. The first reduction (discarding the Gram term) is prior: Anonymous 2026, (4.1). The coercive form exists for `s ≤ 0.246` with constant 0.4409 under `M₀ = M₁ = M₂ = 0`. |
| Corollary B (Lemma 11 at `l = 1`, strict concavity) | **No prior art found in the sources searched.** It follows from Theorem A by the standard bilinear-form identity. |
| Theorem C (every finite section of `[O_mn]_{m,n≥3}` is PD) | **No prior art found in the sources searched.** Only Liu's numerics, which per review-2 used a different matrix. |
| Divergence of the monomial series on part of `[0,1]²` | **No prior art found in the sources searched.** |
| Gap in the proof of Liu's Theorem 12 | **Prior art found:** Anonymous, Zenodo 10.5281/zenodo.21938497 (2026-08-14), Thm 2.2, for `p = 1−x` and every `0 < ℓ ≤ 1`. Our extension to arbitrary polynomial `p` for small `l` is a minor addition. |
| Repair proposition (finitely supported, `ℓ = 1`, 11 parameters, independent weights) | **Equivalent to / implied by known results:** Anonymous 2026, Thm 3.3 (general laws, 11 variables, conditional on their PSD theorem, proved for `τ ≤ 123/500`). At `ℓ = 1` it follows from their argument plus our Theorem A. Moffat 2026, Prop. 5.4, uses the same mechanism for another kernel. What remains ours: the Lean formalization, and the observation that `min A ≤ c` is needed. |
| Formula (80) is wrong as printed (it gives `log(1−f(x)f(y))`) and `frankl7.m` implements it | **No prior art found in the sources searched.** Moffat's transcript and the anonymous note mention (79)–(80) without remark. |

I claim no confirmed originality for any row.

## 5. Wording findings

| # | Severity | Text | Problem | Fix |
|---|---|---|---|---|
| W1 | **Major** | Abstract: "We point out a gap in the proof of Liu's Theorem 12 … and prove, also in Lean, a finitely supported repair with 11 instead of 9 parameters." README l. 44: "His Theorem 12, as written, has a gap; `liu-psd-hypothesis/` documents and repairs it." | Implies priority for a published observation. | "As first observed in [An26], …; we give a Lean-checked version of the repair at ℓ = 1." |
| W2 | **Major** | §1.3 l. 177: "We found no earlier proof of the hypothesis. Our searches … covered arXiv …, the papers citing [Liu] that we could identify, …" | The search missed Zenodo and the anonymous partial result. The listed coverage overstates the search. | Keep "no earlier proof at ℓ = 1", add the partial result, list Zenodo and GitHub among the sources, and update the date. |
| W3 | Moderate | REPORT §3 Remarks: "The new ingredients are: discarding G(I) − G(xy) as a Gram term, …" | Not new (Anonymous 2026, (4.1)). | Drop the Gram term from the "new" list. Keep the `φ((1−a)(1−b))` matrix, the decay and the head. |
| W4 | Minor | REPORT §0 table: "No prior proof found". VERIFICATION §3: "the proof … appear[s] to be original"; review-2 §5: "Our Theorems A–C appear original". | Acceptable for A–C at `s = 1`. VERIFICATION §5(a) and §10 should note the prior statement of the gap and repair. | Add a dated note pointing to this review. |
| W5 | Minor | Abstract: "We also point out an error in his formula (80)." | No prior found; fine. | Optionally add "to our knowledge". |
| W6 | OK | "We do not improve any bound"; "not peer reviewed"; Theorem 13 still conditional on §V-B | Accurate | — |

## 6. Files

- `QUERY_LOG.md`: every query and its outcome.
- `dl-api/`: S2, OpenAlex, arXiv, Zenodo, Crossref, zbMATH and StackExchange responses.
- `dl-papers/`: arXiv PDFs and text for the citers, AHS, Sawin and Cambie.
- `dl-zen-anon/`: the anonymous note, its metadata and selected repository files.
- `dl-moffat/`: Moffat's paper.tex and notes.
- `dl-zen-bb/`: the Bhattacharjee–Bhattacharya archive.
- `dl-maspero/`: Maspero's paper.tex.
- `dl-gh/`: research logs.
- `dl-web/`: Liu's homepage, his CV, and arXiv abstract pages.
