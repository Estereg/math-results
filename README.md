# math-results

Proofs, Lean 4 formalizations and papers from an AI-assisted research campaign (November 2026) on four
problems: Kazazi's backbite conjecture, a hypothesis of J. Liu on union-closed families, Graffiti.pc
Conjecture 343, and weighted forms of Frankl's union-closed sets conjecture.

**Use of AI and review status.**
- **Who produced the work.** The mathematics, the code and the text were produced by AI systems,
  directed by the repository owner. Claude models (Anthropic) wrote the proofs, the formalizations
  and the papers. A GPT model (OpenAI) refereed part of the work and contributed parts of it.
- **Review.** Every result was refereed by at least one AI agent that did not produce it. No
  human mathematician has checked any of it, and nothing here has been peer reviewed.
- **What Lean does and does not guarantee.** Where a result is formalized, Lean's kernel has checked
  the proof. Whether the Lean statement says what the paper says was checked by AI referees only.

**Frankl's conjecture is not proved here.** It remains open.

## Results

| | Kazazi 7.8 | Liu's PSD hypothesis | Graffiti.pc 343 | Union-closed (Frankl) |
|---|---|---|---|---|
| **Statement** | δ(G) ≥ n/2 ⇒ any two Hamiltonian paths are joined by backbites; also the Ore form d(x)+d(y) ≥ n | the PSD hypothesis of J. Liu, arXiv:2306.08824, §V-A, for every finite signed Borel measure on [0,1] | for trees, γt ≤ A(T̄) + ⌈c(⟨D₂⟩)/2⌉ | Frankl ⇔ weighted ⇔ hereditary ⇔ kernel forms; weighted bound (3−√5)/2 |
| **Proof** | computer-assisted: a written reduction, with a computer-checked coverage lemma, to 3304 finite worlds, plus machine-found derivations; a second proof via (L3) with a smaller certificate | by hand, with exact arithmetic | by hand, two proofs | by hand |
| **Lean 4** | complete: three Lean routes to 7.8 (`Kazazi.kazazi_conjecture_7_8`, `…_of_ore`, `…_via_L3`) and two to the Ore form (`Kazazi.kazazi_ore`, `Kazazi.kazazi_ore_via_L3`); they share definitions and ideas, so they are not independent proofs; the certificates are kernel-checked | complete: `Liu.psd_hypothesis_measure`, Theorems A–C, and the finitely supported version of the repair of Liu's Theorem 12 | complete, both proofs (the support-bound proof and the longest-path induction) | main results complete; not formalized: the conditional Corollary C2, the written Lemma 3 as a whole, and the 6-point computation (see `frankl-lean/VERIFICATION.md`) |
| **Independent AI review** | 2 of the proof, 3 of the Lean statements, 1 of the smaller proof, 1 literature audit | 2, plus 1 literature audit | 5 (Claude and GPT), plus 1 partly independent, 1 literature audit | 4, plus a read of the written notes, 1 literature audit |
| **Originality** | no earlier proof of the full Dirac or Ore statement found in the sources searched. Çam (26 Nov 2026; formalized in Lean on 29 Nov) and Garib (27 Nov 2026) prove the asymptotic version; on 30 Nov 2026 Çam announced an extension of our result to degree sum n−1, built on our method (not checked by us), and Garib proves the exact threshold for Dirac graphs containing a spanning K_{⌊n/2⌋,⌈n/2⌉}. The crossing lemma follows from a 2002 insertion lemma of Flandrin–Li–Shu, and Theorem C(i) is in Kazazi's paper; see the folder README | no earlier proof at l = 1 found. An anonymous Zenodo note of 2026-08-14 ([doi:10.5281/zenodo.21938497](https://doi.org/10.5281/zenodo.21938497)) has the closest partial result, for l² ≤ 123/500, and was the first to show the gap in Liu's Theorem 12 and to repair it; see the folder README | prior art found: levzzz5154's public Lean proof (commit `5fac952e5e`, 27 Nov 2026) proves 343, the support bound, the lemma s₂ ≤ c₂ (our Lemma s2) and γt ≤ ⌊n/2⌋ + ⌈c₂/2⌉. Our first proof follows it; with the classical γt(Pₙ) these give Theorem B. No prior art found in the sources searched for the exact form of Theorem B, the longest-path induction (in our first commit, about 10 hours earlier; the order of public disclosure is unknown) or the exact A(T̄). The bound A(G) ≥ ⌊n/2⌋ is Pepper's (2004). No priority claimed. WOWII still lists 343 as open (28 Nov 2026); see the folder README | no prior proof of FC ⇒ weighted FUNC found in the sources searched. W. T. Gowers asked the question on 26 Jan 2016 (blog comment, after a failed attempt by T. Bloom), and T. Fritz restated it on 18 Mar 2016. The construction is Fritz's 2016 fibre bundle, used on the Polymath wiki for the power-of-two case from strong FUNC; the added step is a normalisation that lets plain FC suffice. Poonen's theorem was formalized in Isabelle before (Marić–Vučković–Živković 2019). The rest is routine or known |
| **Importance** | modest | modest | low | small |
| **Folder** | [`kazazi-backbite-conjecture/`](kazazi-backbite-conjecture/) | [`liu-psd-hypothesis/`](liu-psd-hypothesis/) | [`graffiti-343/`](graffiti-343/) | [`frankl-lean/`](frankl-lean/) |

Every main Lean theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. Outside
comments, the sources contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`,
`unsafe`, `opaque` or `@[extern]`.

[`already-solved-by-others/`](already-solved-by-others/) holds correct proofs of OEIS A402341, A400778
(rows 2–6) and A401159, of a variant of Graffiti.pc 344, and of Graffiti.pc 372. Others published these first. They are kept
for reference and carry no priority claim.

## What remains open

- **Kazazi.** There is no computer-free proof of the Key Lemma. The research in
  `kazazi-backbite-conjecture/research-k3/` reduces it, with a finite table that can be checked by
  hand, to (L3): Hamiltonian paths P, Q with |E(P) \ E(Q)| ≤ 3 (at most three edge replacements) are
  joined by backbites. The remaining obstacle is a computer-free proof of (L3).
- **Liu.** Liu's Theorem 13 still depends on his second, global-minimizer hypothesis, which is not
  proved. The proof of his Theorem 12 has a gap. An anonymous Zenodo note of 2026-08-14
  ([doi:10.5281/zenodo.21938497](https://doi.org/10.5281/zenodo.21938497)) showed this first, and repaired
  the reduction conditionally on a PSD statement that it proves for l² ≤ 123/500. With Theorem A,
  that repair holds at Liu's l = 1. `liu-psd-hypothesis/` confirms the gap and formalizes the
  finitely supported repair in Lean.
- **Frankl.** The conjecture is open. Corollary C2, the transfer of the larger 2026 constants, is
  conditional and not formalized.

Each folder's README lists its own limitations.

## Papers

| Paper | Source and PDF |
|---|---|
| Backbite connectivity at minimum degree n/2 (Kazazi 7.8) | [`kazazi-backbite-conjecture/paper/`](kazazi-backbite-conjecture/paper/) |
| Liu's positive-semidefiniteness hypothesis | [`liu-psd-hypothesis/paper/`](liu-psd-hypothesis/paper/) |
| Graffiti.pc Conjecture 343 | [`graffiti-343/paper/`](graffiti-343/paper/) |
| Weighted forms of the union-closed sets conjecture | [`frankl-lean/paper/`](frankl-lean/paper/) |

None of these papers has been submitted anywhere.

## Reproduce

All Lean code is a single Lake project in [`lean/`](lean/), pinned to Lean `v4.35.0` and Mathlib `v4.35.0`
(`lean-toolchain`, `lake-manifest.json`).

```sh
cd lean
lake exe cache get                      # Mathlib build cache
lake build                              # every library except Kazazi
cd .. && HYGIENE_EXCLUDE='^\./Kazazi/' scripts/check_lean_hygiene.sh   # forbidden constructs + axiom audit of every non-Kazazi audit file
```

`scripts/check_lean_hygiene.sh` compiles every file under `lean/` that contains `#print axioms`, so it
needs every library those files import. Without the filter it fails on the three Kazazi audit files
until the Kazazi certificates are built (below). `HYGIENE_ONLY` selects files instead, for example
`HYGIENE_ONLY='^\./Graffiti343/'`.

The Kazazi certificate modules each need 4–6 GB of memory, so build them one at a time. Building
them in parallel runs out of memory. There are three certificate families: the Dirac and Ore
certificates and the (L3) certificates. In the (L3) family the chunk modules must be built before the
`Index` modules that import them.

```sh
cd lean
for m in $(ls Kazazi/KLCerts    | sed 's/\.lean$//'); do lake build Kazazi.KLCerts.$m;    done   # about 2 h
for m in $(ls Kazazi/KLCertsOre | sed 's/\.lean$//'); do lake build Kazazi.KLCertsOre.$m; done   # about 2 h
for m in $(cd Kazazi/L3Cert && { find . -name '*.lean' ! -name Index.lean | sed 's#^\./##; s#\.lean$##; s#/#.#g' | sort; find . -name Index.lean | sed 's#^\./##; s#\.lean$##; s#/#.#g' | sort; }); do lake build Kazazi.L3Cert.$m; done   # about 40 min
lake build Kazazi Kazazi.Ore.Theorem Kazazi.L3.Theorem
cd .. && HYGIENE_ONLY='^\./Kazazi/Audit(Ore|L3)?\.lean$' scripts/check_lean_hygiene.sh   # Audit, AuditOre, AuditL3
```

The computational checks and the paper builds are described in each folder's README.

**What CI runs.** [`.github/workflows/ci.yml`](.github/workflows/ci.yml) runs these jobs on every push:
- **Lean build and axiom audit:** `lake build` (every library except Kazazi), then
  `HYGIENE_EXCLUDE='^\./Kazazi/' scripts/check_lean_hygiene.sh`.
- **Kazazi Lean, one job per certificate family:** the Dirac, Ore and (L3) certificate modules, one at a
  time; then `Kazazi`, `Kazazi.Ore.Theorem` and `Kazazi.L3.Theorem`; then the axiom audit of
  `Kazazi/Audit.lean`, `AuditOre.lean` and `AuditL3.lean`.
- **Kazazi certificates in Python:** `proof/verify.py --roots` and `--roots --ore`, `referee/run_all.sh ci`,
  and in `review2/` the reduction check `reduction_check.py ../proof/certs 17` and `checker_ore.py` on the
  converted Ore certificates.
- **Union-closed:** the exact hereditary check on all families on at most 5 points (`enum`,
  `canon_reps.py`, `exact_hw.py`), `test_mincut.py` on 4 points, `tensor_check.py` and `hw.py c5`.
- **Liu:** `verify/exact_checks.py` and `paper/check_paper_numbers.py`, each compared with its recorded
  output.
- **Graffiti 343:** `check343.py` on all trees with n ≤ 16, and `census` on all trees with n ≤ 22.
- **Papers:** every `*/paper/*.tex`, compiled with tectonic 0.15.0.

**Manual only (not in CI):**
- Graffiti: `check343.py` to n = 20, `census` to n = 28, and `computations/check_proofB.py`;
- union-closed: the exact check on 6 points;
- Kazazi: the `research-k3/` checkers (`check_macro.py`, `check_piece_table.py`, `review/` scripts), the
  concrete replays `research-k3/run_tests.sh`, and the end-to-end tests in `proof/`
  (`exhaustive_small.py`, `coverage_*.py`);
- Liu: `verify/numeric_checks.py`, `referee/*.py` and `review-2/r2_*.py`;
- everything in `already-solved-by-others/`, and the scripts inside each review folder.

`scripts/make_archive.sh <folder> <commit>` writes a self-contained archive of one result from a pinned
commit to `$OUT` (default: the current directory). The archive holds that folder, the Lean project files
it needs, the scripts, both licence files and an `ARCHIVE.md` that names the Lake targets to build: a plain
`lake build` in an archive would look for every result's sources.

## Layout

```
<result>/README.md     statement, status, what is and is not proved, how to reproduce
<result>/paper/        LaTeX source and PDF
<result>/review*/      AI referee reports, each with its own scripts and logs
lean/                  the Lake project; lean/<Result>/ holds each result's Lean sources
scripts/               hygiene and axiom audit, archive builder
docs/TASKS.md          the task log of the consolidation work: decisions, open items, verifications
```

## License

- **Code** (Lean sources, Python, C and C++ programs, scripts, CI configuration): MIT; see [`LICENSE`](LICENSE).
- **Papers and written documents** (everything in `*/paper/`, and the reports, reviews and notes in
  Markdown): Creative Commons Attribution 4.0 International (CC BY 4.0); see
  [`LICENSE-CC-BY-4.0`](LICENSE-CC-BY-4.0). You may share and adapt them for any purpose, provided you
  give appropriate credit.
- **Third-party material keeps its own license.** The DejaVu fonts in `graffiti-343/paper/fonts/`
  come with their license file. Downloaded third-party sources are not redistributed.

Copyright (c) 2026 Estereg.
