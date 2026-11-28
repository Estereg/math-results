# Graffiti.pc Conjecture 343 (Written on the Wall II)

A proof of Conjecture 343 of E. DeLaViña's catalogue *Written on the Wall II* (WOWII), with a
Lean 4 + Mathlib formalization, exhaustive computer checks and automated referee reports.

> **343.** If T is a tree on n > 2 vertices with degree 2 vertices, then
> γt ≤ A(T̄) + ⌈half of number of components of ⟨D₂⟩⌉, where D₂ = {v | deg(v) = 2}.

Here γt is the total domination number and A(T̄) is the annihilation number of the **complement** of T.
In the catalogue the overline is an HTML `text-decoration` attribute, and plain-text copies lose it.

- **Paper:** [`paper/graffiti343.pdf`](paper/graffiti343.pdf), with LaTeX source [`paper/graffiti343.tex`](paper/graffiti343.tex).
- **Lean:** [`../lean/Graffiti343/`](../lean/Graffiti343/). The repository has a single Lake project under `lean/`.

## Results

Notation:
- n = |V(T)|;
- c₂ = number of components of ⟨D₂⟩;
- s₂ = number of support vertices of degree 2.

Every statement holds for every tree T with n ≥ 3.

| Result | Statement | Status |
|---|---|---|
| Conjecture 343 | γt ≤ A(T̄) + ⌈c₂/2⌉, with or without the hypothesis D₂ ≠ ∅ | Lean: `graffiti_343`, `graffiti_343_general` |
| Theorem B | 2γt ≤ n + c₂ + ε, where ε = 1 exactly for the paths P₄ₖ₊₂ and 0 otherwise | Lean: `theorem_B` |
| Corollary C | γt ≤ ⌊n/2⌋ + ⌈c₂/2⌉ ≤ min{A(T̄), A(T)} + ⌈c₂/2⌉ | Lean: `corollary_C*`, `graffiti_343_general_self` |
| Support bound | 2γt ≤ n + s₂ | Lean: `support_bound_sharp` |
| Exact A(T̄) | A(T̄) = ⌊n/2⌋ + [n odd and T has ≥ (n−1)/2 leaves] | Lean: `annihilationNumber_compl_tree` |
| Comparison | ⌊n/2⌋ ≤ A(T̄) ≤ A(T) | Lean: `half_le_compl_le_tree` |
| Paths | lower bounds 2γt(Pₙ) ≥ n and γt(P₄ₖ₊₂) ≥ 2k+2; explicit upper bounds (paper, Lemma "paths") | Lean: `path_lower`, `exceptional_path_lower`, `two_mul_totalDominationNumber_le_path` |
| Exact γt(Pₙ), c₂(Pₙ) = 1, necessity of the exception | γt(Pₙ) = ⌊n/2⌋ + [n ≡ 2 mod 4] + [n odd]; 2γt(P₄ₖ₊₂) = n + c₂ + 1 | Lean: `totalDominationNumber_of_path`, `numCompDegTwo_eq_one_of_path`, `theorem_B_eq_of_exceptional` |
| Sharpness (paper Prop. 5.1) | P₄ₖ₊₂ and P₂ₘ₊₁ (m ≥ 3) attain equality in 343; the ceiling cannot become a floor; for even n off the exceptions, equality ⇔ 2γt = n + c₂ | Lean: `sharp_a` … `sharp_d'` |
| Second proof of Theorem B | induction along longest paths (paper, Appendix A) | written proof only; refereed, not formalized |

All Lean theorems above depend only on `propext`, `Classical.choice` and `Quot.sound`. The sources
contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe`.

**Importance.** Low. Conjecture 343 is a machine-generated inequality, and the arguments are elementary.

**Priority.** We claim none.
- `levzzz5154/open-problems-lean` (commit `5fac952e5e`, 2026-11-27 14:24 UTC) published a complete
  Lean proof of 343, including the support bound 2γt ≤ n + s₂.
- Our proof by induction was committed here at 04:45 UTC the same day. A commit time does not prove
  when content became visible to others.
- The first proof in the paper and our Lean formalization follow, in substance, the route of
  `levzzz5154`.

See paper §1.4.

## Use of AI and review status

- **Who produced the work.** The mathematics, the code and the text were produced by AI systems,
  directed by the repository owner:
  - Anthropic Claude models wrote the proofs, the formalization and the text;
  - an OpenAI GPT model acted as an independent referee.
- **All review is automated.** No human mathematician has checked this work, and it has not been
  peer reviewed.
- **Referee reports** are in [`review/`](review/). [`review/README.md`](review/README.md) records which model
  wrote each report and whether it is independent of the material it reviews.
  - The GPT referee (`astra/`) found a gap in the case s₂ = 0 of the support bound. The gap is now repaired.
  - A fresh Claude referee (`opus-referee/`) found no mathematical error in the revised paper. It found
    several descriptive errors, which are now corrected.
  - `opus/` is the formalization author's own audit. It is not an independent review.
- **What Lean does and does not guarantee.** The Lean proofs are machine-checked. Whether the Lean
  *definitions* match the catalogue's definitions (94, 31, 89, 100, 117) is argued in paper §7 and
  in two referee reports. That step cannot be machine-checked.

## Layout

```
graffiti-343/
  README.md            this file
  CITATION.cff         citation metadata
  zenodo.json          metadata for a Zenodo deposit
  paper/               graffiti343.tex, graffiti343.pdf
  computations/        exhaustive checkers and their logs
    check343.py        main checker, all trees n ≤ 20 (Python, standard library only)
    check_proofB.py    replays the case analysis of Appendix A, n ≤ 17 (needs networkx)
    sweep_comp.py, verify342.py, verify343_ref.py, explore*.py, trees_ref.py
                       earlier exploration and cross-checks (need networkx)
    logs/
  review/              referee reports (see above)
    astra/census.cpp   independent C++ checker, all trees n ≤ 28
  notes/REPORT.md      the original working report (also covers WOWII 342 and 344)
  dl/                  catalogue JSON files (not redistributed; see .gitignore)
```

`notes/REPORT.md`, `review/referee-1/` and `review/verification-1/` predate the reorganization of 27–28 November 2026. Paths
inside them refer to the old flat layout.

## Reproduce

Lean (about 10 minutes with the Mathlib cache):

```sh
cd lean
lake exe cache get
lake build Graffiti343
lake env lean Graffiti343/Audit.lean            # literal 343 (with D₂ ≠ ∅)
lake env lean Graffiti343/AuditComplement.lean  # exact A(T̄), A(T̄) ≤ A(T), path lower bounds
lake env lean Graffiti343/AuditB.lean           # Theorem B, Corollary C, 343 without D₂ ≠ ∅
lake env lean Graffiti343/AuditSharp.lean       # paths, necessity of the exception, sharpness
cd .. && scripts/check_lean_hygiene.sh          # forbidden tokens + axiom audit of every audit file
```

Each `#print axioms` line must read `[propext, Classical.choice, Quot.sound]`.

Computations:

```sh
python3 -I graffiti-343/computations/check343.py 20 13   # about 5 minutes; prints FAILURES: 0
g++ -O3 -std=c++20 graffiti-343/review/astra/census.cpp -o census && ./census 28   # about 11 minutes; aborts on any failure
pip install networkx && python3 graffiti-343/computations/check_proofB.py 17
```

Paper: `cd graffiti-343/paper && tectonic graffiti343.tex`.

CI (`.github/workflows/ci.yml`) builds the Lean library, runs the hygiene and axiom audit, runs
`check343.py` up to n = 16, and compiles the paper.

## Citation

See [`CITATION.cff`](CITATION.cff). No DOI has been minted yet. [`zenodo.json`](zenodo.json) holds the
metadata for a manual Zenodo upload of this directory.
