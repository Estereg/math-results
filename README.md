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
| **Proof** | computer-assisted: a hand reduction to 3304 finite worlds plus machine-found derivations | by hand, with exact arithmetic | by hand, two proofs | by hand |
| **Lean 4** | complete: `Kazazi.kazazi_conjecture_7_8`, `Kazazi.kazazi_ore`; the certificates are kernel-checked | complete: `Liu.psd_hypothesis_measure`, Theorems A–C, the repair of Liu's Theorem 12 | complete, both proofs (the support-bound proof and the longest-path induction) | main results complete; not formalized: the conditional Corollary C2, the written Lemma 3 as a whole, and the 6-point computation (see `frankl-lean/VERIFICATION.md`) |
| **Independent AI review** | 2 of the proof, 2 of the Lean statements, 1 of the smaller proof | 2 | 3 (Claude and GPT) | 3 |
| **Originality** | no earlier proof found; another group has the asymptotic version | no earlier proof found | **not first**: levzzz5154 published a Lean proof the same day; no priority claimed | FC ⇒ weighted FUNC answers an open question of T. Fritz (2016); no earlier answer found. The rest is routine or known |
| **Importance** | modest | modest | low | small |
| **Folder** | [`kazazi-backbite-conjecture/`](kazazi-backbite-conjecture/) | [`liu-psd-hypothesis/`](liu-psd-hypothesis/) | [`graffiti-343/`](graffiti-343/) | [`frankl-lean/`](frankl-lean/) |

Every main Lean theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. Outside
comments, the sources contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`,
`unsafe`, `opaque` or `@[extern]`.

[`already-solved-by-others/`](already-solved-by-others/) holds correct proofs of OEIS A402341, A400778
(rows 2–6) and A401159, and of a variant of Graffiti.pc 344. Others published these first. They are kept
for reference and carry no priority claim.

## What remains open

- **Kazazi.** There is no human-readable proof of the Key Lemma. The research in
  `kazazi-backbite-conjecture/research-k3/` reduces it by hand to (L3): Hamiltonian paths at edge
  distance at most 3 are joined by backbites. The remaining obstacle is a human proof of (L3).
- **Liu.** Liu's Theorem 13 still depends on his second, global-minimizer hypothesis, which is not
  proved. His Theorem 12, as written, has a gap; `liu-psd-hypothesis/` documents and repairs it.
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
cd .. && scripts/check_lean_hygiene.sh  # forbidden constructs + axiom audit of every audit file
```

The Kazazi certificate modules each need 4–6 GB of memory, so build them one at a time. Building
them in parallel runs out of memory.

```sh
cd lean
for m in $(ls Kazazi/KLCerts    | sed 's/\.lean$//'); do lake build Kazazi.KLCerts.$m;    done   # about 2 h
for m in $(ls Kazazi/KLCertsOre | sed 's/\.lean$//'); do lake build Kazazi.KLCertsOre.$m; done   # about 2 h
lake build Kazazi Kazazi.Ore.Theorem
lake env lean Kazazi/Audit.lean && lake env lean Kazazi/AuditOre.lean
```

The computational checks and the paper builds are described in each folder's README.
[`.github/workflows/ci.yml`](.github/workflows/ci.yml) runs all of it on every push:
- the Lean build and axiom audit;
- both Kazazi certificate families;
- the Python checkers;
- the exact checks;
- the papers.

`scripts/make_archive.sh <folder> <commit>` writes a self-contained archive of one result from a pinned
commit. The archive holds that folder, the Lean project files it needs, the scripts and the license.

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
