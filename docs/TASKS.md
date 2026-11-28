# Task log

This file is the persistent record of the consolidation work: tasks, dependencies, open problems,
verifications and decisions. Update it whenever a task changes state. Dates are UTC.

Every review listed here was done by an AI system. No human mathematician has reviewed anything in this
repository.

## Completion criteria

A result counts as **done** only when all of the following hold:

1. the original statement is verified;
2. the proof is complete;
3. it has passed independent audits;
4. the formalization in Lean 4 is complete;
5. the Lean kernel accepts it;
6. it uses no unjustified axioms;
7. its dependencies are verified;
8. its originality has been investigated;
9. its paper is written;
10. it can be reproduced from a clean checkout;
11. its documentation is accurate.

## Status per result (2026-11-28)

| Result | Proof | Lean | Independent audit | Paper | Published | Open items |
|---|---|---|---|---|---|---|
| Kazazi 7.8 (Dirac) | complete (computer-assisted) | **complete**: `Kazazi.kazazi_conjecture_7_8`, standard axioms | proof: 2 AI referees; Lean statement: 1 AI referee (`review-lean/`) | `kazazi-backbite-conjecture/paper/` | old version only (157cb1f) | full kernel replay (K1); Ore case in Lean (K2); search for a shorter proof (K3) |
| Kazazi, Ore form | complete (computer-assisted) | **complete**: `Kazazi.kazazi_ore` | 2 Python checkers; Lean audit K5 running | in the same paper | no | K5, K4 |
| Graffiti.pc 343 | complete, two proofs | **complete** except the Appendix A induction (a second proof) | GPT draft review, fresh Opus referee | `graffiti-343/paper/` | local commit 500894b, not pushed | Astra cross-review (G1); push (G2) |
| Liu PSD hypothesis | complete | **complete**: general measures, Theorem A (49/100), zero set, Theorem B, divergence; not formalized: Lemma 5.1 (alternative route), repair proposition, remarks on Liu's paper | earlier referee + verification; L2 running | `papers/liu/` | old version only | L2, commit |
| Frankl: equivalences, Theorem B, (3−√5)/2 weighted bound | complete | mostly complete; Poonen's theorem and Corollary C2 not formalized | referee + replay + verification | `papers/frankl/` | old version only | audit and gap list (F1); missing formalizations (F2) |
| already-solved-by-others | correct, **not first** | partial | referee | none planned | yes | audit (A1) |

## Tasks

| id | task | owner (model) | depends on | state |
|---|---|---|---|---|
| K1 | kernel replay of all 84 Kazazi certificate modules with `leanchecker` (closes R4 of `review-lean/REVIEW.md`) | coordinator | — | **done** 2026-11-28: 84/84, 0 failures, 6316 s; log in `review-lean/` |
| K2 | formalize the Ore-type theorem in Lean: checker with the Ore split rule, translate `certs_ore`, final theorem | Opus (implementer) | — | **done**: `Kazazi.kazazi_ore` (paper Thm 1.2), standard axioms, 84 Ore certificates kernel-checked (7389 s); the Dirac statement is unchanged |
| K3 | research a shorter or purely human proof of the Key Lemma | Opus (researcher) | — | **done, partial**: no human proof. Theorem A: the Key Lemma reduces by hand to (L3), paths differing in ≤ 3 edges are ≈, through 88 explicit chains. Theorem C: (L1) ⇒ (L2) ⇒ (L3) with 69 Lemma-1 splits instead of 2102. Remaining obstacle: 11 block patterns (`research-k3/REPORT.md`). Not yet independently checked or in Lean |
| K6 | independent audit of the K3 results | Opus (fresh reviewer) | K3 | **done**: Theorems A and C and Corollary B verified with its own code; §2.3 formula fixed; interpolation idea refuted (8-vertex counterexample) |
| K7 | add Theorem A, Corollary B and Theorem C to the Kazazi paper, with the K6 corrections | Opus (writer) | K6 | **done**: §10 and Appendix A; 22 pages; compiles cleanly |
| K9 | build `KL.Classes` and `KL.ClassesOre` within 7 GB | Opus (implementer) | — | **done, no change needed**: alone they need 0.7–1.0 GB and 5 s; the out-of-memory came from lake building the 84 certificates in parallel. Fix: build certificates one at a time first (CI loop); measurements in LEAN_STATUS |
| K8 | formalize Kazazi Theorems A and C and Corollary B in Lean (third proof via (L3)) | Opus (implementer) | K7 | **done**: `kazazi_conjecture_7_8_via_L3`, `kazazi_ore_via_L3`, `thmA`, `corB_dirac`, `corB_ore`; independent of the old certificates; 46 certificate modules, about 34 min, 3.4 GB; standard axioms |
| K10 | independent audit of the L3 Lean proof, with a kernel replay | Opus (fresh reviewer) | K8 | **done**. Committed locally as abf7f9d. Clean worktree: all 46 certificates, the theorem, and the audit of 28 theorems pass. The only failure was build order (an Index built before its chunks runs out of memory); CI fixed |
| K4 | commit and push Kazazi with CI | coordinator | K9 | **pushed** 1d8f442 (includes research-k3 and paper §10); clean-worktree partial check OK; full certificate build running in GitHub CI (run 46140774845) |
| K5 | independent audit of the Ore formalization and of the Dirac files (Dirac statement unchanged) | Opus (fresh reviewer) | K2 | **done**: faithful; 84/84 Ore modules replayed, 0 failures; 5 negative controls rejected (`review-lean-ore/`) |
| G1 | Astra cross-review of Opus's Lean and of the revised paper | GPT-6.2 Astra | — | **done**: no mathematical error; wording fixes applied in b42dd43 |
| G2 | push the Graffiti commit and check CI | coordinator | G1 | pushed 2026-11-28 05:56 (b42dd43, which includes the cross-review fixes); CI run 46114317864 |
| L1 | extend `Liu.PSDHypothesis` from finitely supported to arbitrary finite signed Borel measures on [0,1] | Opus (implementer) | — | **done**: `Liu.psd_hypothesis_measure`, `psd_hypothesis_signed`, `lemma11_l1_measure`; standard axioms; VERIFICATION.md §7 |
| L3 | formalize Theorem A (coercivity 49/100; REPORT Thm 1), strict positivity and the zero set; update the Liu paper | Opus (implementer) | L1 | **done**: `coercivity`, `strictPositivity`, `zeroSet`; standard axioms; the paper had proved only one direction of the zero set, now completed |
| L4 | formalize Theorem B (finite sections of [O_mn] positive definite; REPORT Thm 2; printed as Theorem C in the PDF) and the divergence proposition | Opus (implementer) | L3 | **done**: `theoremB`, `theoremB_principal`, `liuO_not_summable`, `liuO_diverge_of_gt`; 73 theorems, standard axioms |
| L2 | independent audit of all Liu results | Opus (fresh reviewer) | L4 | **done**: all 15 main Lean theorems faithful, no mathematical error, 6 minor findings (`review-2/`) |
| L5 | apply the review-2 fixes; formalize the repair proposition | Opus (implementer) | L2 | **done**: the repair proposition was **false as printed** (missing hypothesis: some point of A at most c); fixed in the paper, and both versions are in Lean (`repair`, `not_repairAsPrinted`) |
| L6 | commit Liu and push | coordinator | L5 | **pushed** efe0ce1; clean worktree: build, 257 audited theorems, exact checks against recorded outputs, paper |
| F1 | independent audit of all Frankl results, the Lean fidelity, originality, Mathlib candidates and the list of gaps | Opus (fresh reviewer) | — | **done**: no mathematical error, no unfaithful statement; gaps and documentation findings in `frankl-lean/review-2/REVIEW.md` |
| F2 | formalize what F1 lists as missing: Poonen's theorem, the real kernel K, the weighted bound for any ground type | Opus (implementer, not the F1 reviewer) | F1 | **done**: `FranklPoonen`, `FranklKernelR`, `FranklC1Any`; standard axioms. Found that the "=" form of Poonen's condition needs ∅ ∈ ℒ |
| F6 | update the docs and paper that F2 made out of date | Opus (writer) | F2 | **done**; the paper compiles |
| X1 | `leanchecker` replay of the new hand-written modules (Frankl F2, Liu measure, Graffiti) | coordinator | — | **done**: 16/16 ok (`docs/leanchecker_new_modules_2026-11-28.log`) |
| F3 | documentation and paper fixes from review-2 (C2 overclaim, bibliography, exact ≤6-point check, wording) | Opus (writer) | F1 | **done**: every review-2 item fixed except a separate reference for the first printed statement (Duffus, in Rival ed. 1985, page not verified); the paper compiles. Still open: the abstract says the kernel form is formalized, but only the rational kernel is (waits for F2) |
| F4 | CI: build every library by default, except Kazazi, whose certificates are built sequentially | coordinator | F2 | done in the working tree (lakefile `defaultTargets`); goes into the Frankl and Liu commits |
| F5 | independent audit of the F2 formalizations | Opus (fresh reviewer) | F2 | **done**: 9/9 theorems faithful; ∅ ∈ ℒ claim confirmed by hand, by script and in Lean (`review-3/`); documentation nits fixed |
| F7 | commit the Frankl work (paper moved to `frankl-lean/paper/`) | coordinator | F5, X1 | **pushed** as ef08bc8; clean worktree: build, hygiene (157 theorems), exact checks and paper all pass |
| — | Corollary C2 | — | — | not formalizable without verifying others' computer-assisted 2026 proofs for arbitrary laws; stated as conditional |
| A1 | audit `already-solved-by-others/` | Opus (reviewer) | — | **done**: the 4 proofs are correct and the OEIS statements match; the 344 variant is not the catalogue statement. Others were first on every result. The reports present them as new and credit no one: fix the docs (A2). None worth formalizing |
| A2 | fix the documentation of `already-solved-by-others/` | Opus (writer) | A1 | **done**; committed locally as e0ec785 |
| G5 | formalize the Appendix A induction of Graffiti 343 | Opus (implementer) | — | **done**: `theorem_B_induction`, same type as `theorem_B`, its dependency closure does not contain the first proof; no error found in the written proof |
| G6 | independent audit of G5 | Opus (fresh reviewer) | G5 | **done**: faithful and independent; fixes applied; committed as f946065, clean-worktree OK |
| F8 | formalize the remaining small Frankl items | Opus (implementer) | — | **done**: 32 theorems (FranklTransfer, Remarks, Small, Equidist); 3 imprecise wordings fixed; open: C2 (conditional), the written Lemma 3 as a whole, Wang's theorem, computations |
| F9 | independent audit of F8 | Opus (fresh reviewer) | F8 | **done**: 18/18 main theorems faithful; brute-force tests; M1–M3 and N1 fixed |
| X2 | push e0ec785 and abf7f9d; CI run 46152425290 | coordinator | Kazazi CI 46140774845 (**success**, 8/8 jobs, including both Lean certificate families) | pushed; CI running |
| R1 | top-level README, papers index, release and Zenodo preparation | coordinator | all | README committed locally (e0ec785), to be pushed after Kazazi CI run 46140774845; Zenodo/DOI wait for the user |

## Decisions

- 2026-11-27: Opus 5.5 replaces Fable for every role. Fable is rate-limited until Dec 2, and the second
  Claude instance is not authenticated.
- 2026-11-27: each result goes in its own commit, staged from a separate index, so that unfinished
  work on other results stays out of it.
- 2026-11-28: Kazazi certificate modules are built one at a time, because each needs about 4.2 GB.
  CI builds them in a loop.
- 2026-11-28: no preprints, no contact with authors, and no Zenodo deposit without explicit
  authorization from the user.

## Open mathematical problems (genuine, documented)

- **Kazazi Key Lemma without a computer.** No human-readable proof is known. The obstacle is
  isolated as (L4) in `kazazi-backbite-conjecture/review2/REVIEW.md`.
- **Liu's Theorem 13** remains conditional on the second hypothesis (global minimizer, §V-B). Liu's
  Theorem 12 has a gap (`liu-psd-hypothesis/VERIFICATION.md` §5). These belong to Liu's paper, not to
  our result.
- **Frankl's conjecture** is open. We prove equivalences and a weighted bound with constant
  (3−√5)/2 < 1/2.
