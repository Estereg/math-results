# Math results: union-closed families, Liu's PSD hypothesis, Graffiti.pc 343, Kazazi 7.8

Machine-checked and refereed results from an AI-assisted research campaign (November 2026).
The mathematics, code and reports in this repository were produced by AI agents (Claude models),
directed by the repository owner. Each result was checked by an independent AI referee. None of it has
been peer reviewed by humans. Read each folder's report before relying on anything.

**Frankl's union-closed sets conjecture is NOT proved here.** The best constant reached is
(3 − √5)/2 ≈ 0.382; the conjecture asks for 1/2.

## Status at a glance

| Folder | Result | Status | Prior art found | Importance |
|---|---|---|---|---|
| [`frankl-lean/`](frankl-lean/) | Frankl ⇔ monotone-weighted Frankl ⇔ hereditary form (Lean 4) | kernel-checked, audited, independent kernel replay | none for the equivalence (bounded search) | small |
| [`frankl-lean/`](frankl-lean/) | Monotone-weighted union-closed bound with constant (3 − √5)/2 (Lean 4) | kernel-checked, audited, independent kernel replay | unweighted bound known since 2022; weighted form likely folklore; no other complete formalization found | small (verification) |
| [`liu-psd-hypothesis/`](liu-psd-hypothesis/) | Proof of the positive-semidefiniteness hypothesis of J. Liu, arXiv:2306.08824, Section V-A | written proof + exact arithmetic (finite part in Lean), independent referee: CORRECT | none found | modest |
| [`graffiti-343/`](graffiti-343/) | Proof of *Written on the Wall II* (Graffiti.pc) Conjecture 343, with a paper | fully formalized in Lean 4 (343 with and without D₂ ≠ ∅, Theorem B, exact A(T̄), sharpness); exhaustive check n ≤ 28; AI referees (Claude, GPT): correct after one repaired gap | **not first:** levzzz5154/open-problems-lean published a Lean proof on 2026-11-27 14:24 UTC; no priority claimed | low |
| [`kazazi-backbite-conjecture/`](kazazi-backbite-conjecture/) | Proof of Kazazi's Conjecture 7.8 (arXiv:2610.05068): δ(G) ≥ n/2 ⇒ backbite graph of Hamiltonian paths connected | computer-assisted, **fully formalized in Lean 4**, including the stronger Ore-type form (d(x)+d(y) ≥ n). The Dirac and Ore certificates (3304 worlds each) are kernel-checked by checkers proved sound in Lean; standard axioms only. Two AI referees of the proof and two of the Lean statements against the paper. No human review | only the asymptotic version δ ≥ (1/2+γ)n found elsewhere (2026-11-26); exact statement open as of 2026-11-27 | modest |
| [`already-solved-by-others/`](already-solved-by-others/) | Independent proofs of OEIS A402341, A400778 (rows 2–6), A401159 and a misread variant of Graffiti.pc 344 | correct, but **not first** | A402341 and A400778 were proved publicly on 2026-11-26; Graffiti.pc 342/344 on 2026-11-25 | kept for reference only |

## Details

### Frankl's conjecture (`frankl-lean/`)
Lean 4 v4.35.0 + Mathlib v4.35.0. Build with `lake build` inside `frankl-lean/`; the axiom audit files are
`Audit*.lean` and `Referee*.lean`. All main theorems depend only on `propext`, `Classical.choice`,
`Quot.sound`; no `sorry`, no `native_decide`. See [`frankl-lean/README.md`](frankl-lean/README.md),
the referee report [`frankl-lean/REFEREE.md`](frankl-lean/REFEREE.md), the replay and prior-art report
[`frankl-lean/REPLAY_AND_PRIOR_ART.md`](frankl-lean/REPLAY_AND_PRIOR_ART.md), and the literature survey
[`frankl-lean/notes/STATE_OF_THE_ART.md`](frankl-lean/notes/STATE_OF_THE_ART.md).

Credits: Gilmer; Alweiss–Huang–Sellke; Chase–Lovett; Pebody; Sawin (entropy method); Boppana (the
one-variable entropy inequality); Polymath11 (weighted FUNC).

### Liu's positive-semidefiniteness hypothesis (`liu-psd-hypothesis/`)
J. Liu, *Improving the Lower Bound for the Union-closed Sets Conjecture via Conditionally IID Coupling*,
arXiv:2306.08824, states two numerically checked hypotheses behind his Theorem 13. This folder proves the
first one (Section V-A, the case l = 1), in a slightly stronger form. It does **not** prove the second
(global-minimizer) hypothesis, so Liu's Theorem 13 remains conditional, and it does not improve any known
constant. The referee also points out a possible gap in Liu's Theorem 12 and an issue with his formula (80);
see [`liu-psd-hypothesis/referee/REFEREE.md`](liu-psd-hypothesis/referee/REFEREE.md).

### Graffiti.pc Conjecture 343 (`graffiti-343/`)
Catalogue statement (E. DeLaViña, *Written on the Wall II*, entry 343, Feb. 18, 2009, status open):
"If T is a tree on n > 2 vertices with degree 2 vertices, then γt ≤ A(T̄) + ⌈half of number of components
of <D2>⌉, where D2 = {v | deg(v) = 2}", with A(T̄) the annihilation number of the complement of T.

The proof uses the bound 2γt ≤ n + c(<D2>), which holds except for the paths P_{4k+2}, together with
A(G) ≥ ⌊n/2⌋. The paper gives two proofs of that bound.
- The first uses a support-vertex bound. In substance it is the route of the earlier Lean proof by
  levzzz5154.
- The second is an independent induction along longest paths.

The paper also determines A(T̄) exactly for every tree.

All main statements are formalized in Lean 4 (`lean/Graffiti343/`) and depend only on the three
standard axioms. The paper, reproduction instructions, computations and referee reports are in
[`graffiti-343/`](graffiti-343/README.md).

### Kazazi's Conjecture 7.8 (`kazazi-backbite-conjecture/`)
If δ(G) ≥ n/2, then any two Hamiltonian paths of G are connected by backbite moves (Conjecture 7.8 of
A. Kazazi, arXiv:2610.05068).
- **The proof.** Induction on non-edges from Kₙ, using a crossing lemma valid for every pair of
  vertices. The Key Lemma reduces to 3304 finite worlds, each with a machine-found derivation.
- **Lean.** `lean/Kazazi/` proves the theorem in Lean 4 + Mathlib.
  - The main theorem is `Kazazi.kazazi_conjecture_7_8`.
  - The reduction and the completeness of the 84 classes are proved in Lean.
  - The certificates are checked by the kernel (`decide +kernel`) against a derivation checker whose
    soundness is proved in Lean.
  - The proof uses only `propext`, `Classical.choice` and `Quot.sound`.
- **Ore form.** `Kazazi.kazazi_ore` proves the stronger Ore-type statement (d(x) + d(y) ≥ n for
  non-adjacent x ≠ y) from the Ore certificates alone. So Lean has two certificate-disjoint proofs of
  Conjecture 7.8.
- **Still open.** There is no human-readable proof of the Key Lemma. See
  [`kazazi-backbite-conjecture/README.md`](kazazi-backbite-conjecture/README.md).

### Already solved by others (`already-solved-by-others/`)
Proofs written before we found that others had published first. They are correct (independent referee)
but carry no priority claim. The Graffiti.pc 344 folder proves a variant that uses A(T) instead of the
catalogue's A(T̄); it is **not** the catalogue statement.

## License
MIT (see [`LICENSE`](LICENSE)).
