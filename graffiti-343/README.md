# Graffiti.pc Conjecture 343 (Written on the Wall II)

A proof of Conjecture 343 of E. DeLaViña's catalogue *Written on the Wall II* (WOWII), with a
Lean 4 + Mathlib formalization, exhaustive computer checks and automated referee reports.
The census of all trees with 3 ≤ n ≤ 28 checks Conjecture 343 (without D₂ ≠ ∅), Theorem B with
exactly the paths P₄ₖ₊₂ as exceptions, the formula for A(T̄) and A(T̄) ≤ A(T). The support bound and
the other results are checked on all trees with 3 ≤ n ≤ 20.

> **343.** If T is a tree on n > 2 vertices with degree 2 vertices, then
> γt ≤ A(T̄) + ⌈half of number of components of ⟨D₂⟩⌉, where D₂ = {v | deg(v) = 2}.

Here γt is the total domination number and A(T̄) is the annihilation number of the **complement** of T.
In the catalogue the overline is an HTML `text-decoration` attribute, and plain-text copies lose it.

**Status (2026-11-28).** The live WOWII catalogue still lists 343 as `open`, and
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) has no
entry for it.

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
| Theorem B | 2γt ≤ n + c₂ + ε, where ε = 1 exactly for the paths P₄ₖ₊₂ and 0 otherwise | Lean: `theorem_B` (first proof), `theorem_B_induction` (second proof) |
| Corollary C | γt ≤ ⌊n/2⌋ + ⌈c₂/2⌉ ≤ min{A(T̄), A(T)} + ⌈c₂/2⌉ | Lean: `corollary_C*`, `graffiti_343_general_self`. The first inequality is due to levzzz5154 (`half_order_component_bound`) |
| Support bound | 2γt ≤ n + s₂ | Lean: `support_bound_sharp`. Due to levzzz5154 (`degree_two_support_budget`) |
| Lemma s2 | s₂ ≤ c₂ if T is not a path; s₂ ≤ 2 and c₂ = 1 if it is | Lean: `card_supports_degTwo_le` (the weaker disjunction s₂ ≤ c₂ or s₂ ≤ 2). Due to levzzz5154 (`two_support_ends`) |
| Exact A(T̄) | A(T̄) = ⌊n/2⌋ + [n odd and T has ≥ (n−1)/2 leaves] | Lean: `annihilationNumber_compl_tree` |
| Comparison | ⌊n/2⌋ ≤ A(T̄) ≤ A(T) | Lean: `half_le_compl_le_tree` |
| Paths | lower bounds 2γt(Pₙ) ≥ n and γt(P₄ₖ₊₂) ≥ 2k+2; explicit upper bounds (paper, Lemma "paths") | Lean: `path_lower`, `exceptional_path_lower`, `two_mul_totalDominationNumber_le_path` |
| Exact γt(Pₙ), c₂(Pₙ) = 1, necessity of the exception | γt(Pₙ) = ⌊n/2⌋ + [n ≡ 2 mod 4] + [n odd]; 2γt(P₄ₖ₊₂) = n + c₂ + 1 | Lean: `totalDominationNumber_of_path`, `numCompDegTwo_eq_one_of_path`, `theorem_B_eq_of_exceptional` |
| Sharpness (paper Prop. 5.1) | (a)–(c): P₄ₖ₊₂ and P₂ₘ₊₁ (m ≥ 3) attain equality in 343; the ceiling cannot become a floor. (d): for even n, T not exceptional and D₂ ≠ ∅, equality in 343 ⇔ 2γt = n + c₂. (d′): the same without the hypothesis D₂ ≠ ∅ | Lean: `sharp_a`, `sharp_b`, `sharp_c`, `sharp_d` (d), `sharp_d'` (d′) |
| Second proof of Theorem B | induction along longest paths (paper, Appendix A) | Lean: `theorem_B_induction` (`TheoremBInduction.lean`), same statement as `theorem_B`; it does not use the support bound (dependency check in `AuditInduction.lean`) |

All Lean theorems above depend only on `propext`, `Classical.choice` and `Quot.sound`. The sources
contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe`.

**Importance.** Low. Conjecture 343 is a machine-generated inequality, and the arguments are elementary.

**Priority.** We claim none.
- `levzzz5154/open-problems-lean` has a public machine-checked proof of 343 at commit `5fac952e5e`
  (commit time 2026-11-27 14:24:54 UTC). It includes the support bound 2γt ≤ n + s₂
  (`degree_two_support_budget`), the lemma s₂ ≤ c₂ or (c₂ = 1 and s₂ ≤ 2) (`two_support_ends`,
  our Lemma s2) and γt ≤ ⌊n/2⌋ + ⌈c₂/2⌉ (`half_order_component_bound`, the first inequality of
  Corollary C).
- Our first proof of Theorem B, in the paper and in Lean, follows that route. It adds only the
  classical value of γt(Pₙ), which identifies the exceptional paths. Our Lean files for the support
  bound and for Lemma s2 were written after their author had read the levzzz5154 code
  (`review/verification-1/VERIFICATION.md`).
- The longest-path induction (paper, Appendix A) is separate; it is in our first commit `ca64beb`
  (commit time 2026-11-27 04:45:32 UTC).
- A commit time does not prove when content became visible to others. We do not know the order of
  first public disclosure.

See paper §1.4.

**Literature.** The literature audit [`review-lit/REVIEW.md`](review-lit/REVIEW.md) (2026-11-28)
lists every query and gives these verdicts, which the paper adopts:

| Result | Verdict |
|---|---|
| Conjecture 343 | Prior art found: levzzz5154, `Graffiti.graffiti343`, commit `5fac952e5e` (public, machine-checked) |
| Theorem B | Implied by known results: levzzz5154's `degree_two_support_budget` and `two_support_ends`, plus the classical γt(Pₙ). The statement with exactly P₄ₖ₊₂ as exceptions, and the longest-path induction: no prior art found in the sources searched |
| Support bound 2γt ≤ n + s₂ | Prior art found: levzzz5154's `degree_two_support_budget`. Published literature: no prior art found in the sources searched; undetermined for Chellali–Haynes 2004, Henning–Yeo's book (ch. 4) and Henning's 2009 survey, which could not be consulted |
| Lemma s2 and Corollary C, first inequality | Prior art found: levzzz5154's `two_support_ends` and `half_order_component_bound` |
| Exact A(T̄) for trees | No prior art found in the sources searched. Undetermined for Pepper's 2004 thesis and the exact formulas of Porto–Jaume–Lartigue 2021, Thm 3.2 |
| A(T̄) ≤ A(T) | No prior art found in the sources searched |
| A(G) ≥ ⌊n/2⌋ (paper, Lemma 2.2) | Prior art found: Pepper's 2004 thesis; Larson–Pepper 2011, Obs. 1.3; Porto–Jaume–Lartigue 2021, Thm 3.1 |
| Sharpness (paper, Prop. 5.1) | No prior art found in the sources searched; routine consequences of γt(Pₙ) and Theorem B |

Related published bounds discussed in the paper: Chellali–Haynes 2004, γt ≤ (n + s)/2, and
Krzywkowski 2015, who characterizes its equality case; DeLaViña–Larson–Pepper–Waller 2010, Theorem 4
(catalogue entry 332) and Theorem 1, which is incomparable with the support bound; Henning–Yeo 2007,
the analogue for connected graphs with minimum degree at least 2 and maximum degree at least 3, which
generalizes Lam–Wei 2007.

## Use of AI and review status

- **Who produced the work.** The mathematics, the code and the text were produced by AI systems,
  directed by the repository owner:
  - Anthropic Claude models wrote the original proofs, most of the formalization and the text;
  - an OpenAI GPT model (GPT-6.2 Astra) refereed the work and also contributed to it: the repaired
    proof of the support bound in the case s₂ = 0, the census program `review/astra/census.cpp`,
    and the Lean files `Complement.lean` and `PathLower.lean`.
- **A contributor is not an independent reviewer of its own contribution.** The GPT referee's
  reports are not an independent check of the support-bound repair, the census, `Complement.lean`
  or `PathLower.lean`.
- **All review is automated.** No human mathematician has checked this work, and it has not been
  peer reviewed.
- **Referee reports** are in [`review/`](review/). [`review/README.md`](review/README.md) records which model
  wrote each report and whether it is independent of the material it reviews.
  - The GPT referee (`astra/REVIEW.md`) found a gap in the case s₂ = 0 of the support bound and
    supplied the repair now in the paper.
  - A fresh Claude Opus 5.5 referee (`opus-referee/`) found no mathematical error in the revised paper.
    It found several descriptive errors, which are now corrected. It did not audit `Sharp.lean`,
    which was unfinished at the time.
  - A GPT-6.2 Astra cross-review (`astra/CROSS_REVIEW.md`, 2026-11-28) checked the finished paper and
    Lean files, including `Sharp.lean`, at commit `500894b`.
  - A fresh Claude Opus 5.5 literature referee (`review-lit/REVIEW.md`, 2026-11-28) audited credit
    and citations. Its findings are applied: the credit to levzzz5154 now covers Lemma s2 and
    Corollary C, Lemma 2.2 is attributed to Pepper, and Henning–Yeo 2007, Lam–Wei 2007,
    Krzywkowski 2015 and DLPW 2010, Theorem 1 are discussed.
  - `opus/` holds the formalization author's own audits (`LEAN_B.md`, `LEAN_SHARP.md`). They are not
    independent reviews.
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
    check343.py        main checker, all trees 3 ≤ n ≤ 20 (Python, standard library only)
    check_proofB.py    numerical case checks for Appendix A, 3 ≤ n ≤ 17 (needs networkx)
    sweep_comp.py, verify342.py, verify343_ref.py, explore*.py, trees_ref.py
                       earlier exploration and cross-checks (need networkx)
    logs/
  review/              referee reports (see above)
  review-lit/          literature, credit and contacts audit (REVIEW.md), with its query log and scripts
    astra/census.cpp   separate C++ census by the GPT referee, all trees 3 ≤ n ≤ 28
  notes/REPORT.md      the original working report (also covers WOWII 342 and 344)
  dl/                  catalogue JSON files (not redistributed; see .gitignore)
```

`computations/logs/check_proofB_n17.log` and `review/astra/proof-replay.log` were produced before
`check_proofB.py` changed its output wording; they print "every proof step verified", which means
only that the numerical case checks passed (see the script's header).

`notes/REPORT.md`, `review/referee-1/` and `review/verification-1/` predate the reorganization of 27–28 November 2026. Paths
inside them refer to the old flat layout, and their status lines are old too: where `notes/REPORT.md` says
"not formalized", the result has since been formalized in Lean (`lean/Graffiti343/`, 27–28 November 2026).
Reviews dated before 28 November 2026 cite the paper at `papers/graffiti343/`; it is now at `paper/`.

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
lake env lean Graffiti343/AuditInduction.lean   # second proof of Theorem B (Appendix A induction)
cd .. && HYGIENE_ONLY='^\./Graffiti343/' scripts/check_lean_hygiene.sh   # forbidden tokens + axiom audit of the Graffiti audit files
```

Each `#print axioms` line must read `[propext, Classical.choice, Quot.sound]`.

Computations:

```sh
python3 -I graffiti-343/computations/check343.py 20 13   # about 5 minutes; prints FAILURES: 0, exits nonzero otherwise
g++ -O3 -std=c++20 graffiti-343/review/astra/census.cpp -o census && ./census 28   # about 11 minutes; aborts on any failure
pip install networkx && python3 graffiti-343/computations/check_proofB.py 17
```

Paper: `cd graffiti-343/paper && tectonic graffiti343.tex`.

CI (`.github/workflows/ci.yml`) builds the Lean library, runs the hygiene and axiom audit, runs
`check343.py` up to n = 16 and `census` up to n = 22, and compiles the paper. The runs to n = 20 and
n = 28 and `check_proofB.py` are manual only.

## Licence

The code is under the MIT licence ([`../LICENSE`](../LICENSE)). The paper and the written documents are under CC BY 4.0 ([`../LICENSE-CC-BY-4.0`](../LICENSE-CC-BY-4.0)). The DejaVu Sans
Mono fonts in `paper/fonts/` keep their own licence, in
[`paper/fonts/LICENSE-DejaVu`](paper/fonts/LICENSE-DejaVu).

## Citation

See [`CITATION.cff`](CITATION.cff). No DOI has been minted yet. [`zenodo.json`](zenodo.json) holds the
metadata for a manual Zenodo upload of this directory.
