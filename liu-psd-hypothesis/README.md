# Liu's positive-semidefiniteness hypothesis

A proof, formalized in Lean 4 + Mathlib, of the positive-semidefiniteness (PSD) hypothesis of J. Liu,
*Improving the lower bound for the union-closed sets conjecture via conditionally IID coupling*,
arXiv:2306.08824v1, Section V-A.

> **Hypothesis (Liu, §V-A, in the variable x = s̄).** Let h be the binary entropy function and
> I(x, y) = xy(1 + x̄ȳ). For every finite signed Borel measure μ on [0, 1] with
> ∫dμ = ∫x dμ = ∫x² dμ = 0, one has −∬ h(I(x, y)) dμ(x) dμ(y) ≥ 0.

Liu verified the hypothesis numerically on a grid. It is the first of the two hypotheses of his
Theorem 13. This folder proves it, with a quantitative constant, and does not touch the second
hypothesis (the global-minimizer structure of §V-B).

- **Paper:** [`paper/liu-psd.pdf`](paper/liu-psd.pdf), with LaTeX source [`paper/liu-psd.tex`](paper/liu-psd.tex).
- **Lean:** [`../lean/Liu/`](../lean/Liu/) and [`../lean/LiuHead.lean`](../lean/LiuHead.lean). The repository has a single Lake project under `lean/`.

## Use of AI and review status

- **Who produced the work.** The mathematics, the code and the text were produced by AI systems
  (Claude models, Anthropic), directed by the repository owner. One agent found the proof, two further
  agents checked it independently, and one of those also formalized it in Lean. Another agent wrote
  the paper from those reports.
- **All review is automated.** Two independent AI referee reports exist (see [Reviews](#reviews)). No
  human mathematician has checked this work, and it has not been peer reviewed.
- **What Lean does and does not guarantee.** Lean's kernel has checked the proofs listed below. Whether
  the Lean statements say what Liu's paper says was checked by AI referees only.

## Results

Numbering follows the paper. The paper's Theorem C is `Liu.theoremB` in Lean and Theorem 2 in
[`REPORT.md`](REPORT.md); the paper's Theorem A is Theorem 1 in `REPORT.md`.

| Result (paper) | Statement | Lean |
|---|---|---|
| Hypothesis 1 | Liu's PSD hypothesis, for every finite signed Borel measure on [0, 1] | `Liu.psd_hypothesis_measure`, `Liu.psd_hypothesis_signed`; finitely supported case `Liu.psd_hypothesis` |
| Theorem A | under M₁ = M₂ = 0: −∬h(I) dμ dμ ≥ (49/100) Σ_{k≥3} M_k²/(k(k−1)); strict positivity; the zero set is {M₀δ₀} | `Liu.coercivity`, `Liu.strictPositivity`, `Liu.zeroSet` |
| Corollary B | Liu's Lemma 11 at l = 1, f(x) = x(1 − x): strict concavity on the constraint set | `Liu.lemma11_l1_measure`, `Liu.lemma11_l1_measure_strict`; finitely supported `Liu.lemma11_l1` |
| Theorem C | every section [O_mn]_{3≤m,n≤L} of Liu's coefficient matrix is positive definite | `Liu.theoremB`, `Liu.theoremB_principal` |
| Proposition (divergence) | the monomial series of (78) diverges on part of [0, 1]², so Theorem C does not give the hypothesis by termwise integration | `Liu.liuO_not_summable`, `Liu.liuO_unbounded`, `Liu.liuO_diverge_of_gt` |
| Proposition (repair) | the finitely supported version, at l = 1, of the repair of Liu's Theorem 12 given by Anonymous (2026), Thm 3.3: 11 parameters instead of 9 | `Liu.repair`; our first statement lacked the hypothesis min A ≤ c and is false: `Liu.not_repairAsPrinted` |

All the Lean theorems above depend only on `propext`, `Classical.choice` and `Quot.sound`. The
audit files are `lean/Liu/Audit.lean`, `AuditMeasure.lean`, `AuditCoercive.lean`, `AuditTheoremB.lean`
and `AuditRepair.lean`; their recorded outputs are in [`verify/`](verify/).

**Not formalized** (paper §"What is not formalized"):
- the Hilbert–Schmidt estimate of the tail lemma and the Cauchy-estimate remark (Lean uses a different
  argument);
- the rest of the section on Liu's paper: the gap in the proof of Liu's Theorem 12, the numbers that
  show it, the passage from finitely supported to general measures (Anonymous 2026, Thm 3.3, combined
  with Theorem A), the count of 11 parameters, and the remarks on Liu's formula (80) and on his code;
- the numerical remarks on [O_mn], including the exact LDLᵀ checks up to 41 and the sections that
  contain the row m = 2;
- the sharpness remark, which is experimental.

**What this does not do.**
- It does not prove Liu's Theorem 13. That theorem also needs the global-minimizer hypothesis of §V-B,
  and the reduction of his Theorem 12, whose proof has a gap for mixture weights 0 < q < 1.
- It does not improve any bound for the union-closed sets conjecture. S. Costa (Zenodo,
  [doi:10.5281/zenodo.22072655](https://doi.org/10.5281/zenodo.22072655), 2026-08-23) first proved Liu's
  threshold. S. Costa and A. Sadhu (arXiv:2610.02295) proved a stronger bound. Neither uses this hypothesis.

## Prior work on the gap and the repair (note added 2026-11-28)

The first version of this folder, of 27 November 2026, presented the gap in Liu's Theorem 12 and its
repair as our own findings. Both were published earlier. A literature audit
([`review-lit/REVIEW.md`](review-lit/REVIEW.md)) found an anonymous, unrefereed note, *A concavity
obstruction and repaired support reductions in a Frankl entropy programme*, Zenodo, 2026-08-14,
[doi:10.5281/zenodo.21938497](https://doi.org/10.5281/zenodo.21938497), with source at
[github.com/ipitchford/frankl-concavity-obstruction](https://github.com/ipitchford/frankl-concavity-obstruction).

- **The gap.** Its Thm 2.2 is the first public account. For p(x) = 1 − x and every 0 < l ≤ 1, it
  gives an admissible direction of positive curvature under Liu's aggregate constraints (76)–(77).
  Our paper uses a different direction. We keep it as an independent confirmation.
- **The repair.** Its Thm 3.3 gives the reduction to independently weighted components with at most
  three atoms each, 11 parameters, for general laws. It is conditional on a PSD statement that the note
  proves only for l² ≤ 123/500. Their Thm 3.3 together with our Theorem A gives the repair at l = 1.
  What remains ours is the Lean formalization of the finitely supported version (`Liu.repair`), and the
  fact that this version needs the hypothesis min A ≤ c (some admissible pair exists), which our first statement omitted
  (`Liu.not_repairAsPrinted`). Their general statement does not need that hypothesis, because there a
  point mass at s = 0 is always admissible.
- **The PSD hypothesis.** Its Thm 4.1 is the closest partial result to our Theorem A: a coercive bound
  of the same type for l² ≤ 123/500, by the same first step of dropping the Gram terms. It does not
  cover Liu's case l = 1.

A. Moffat (GitHub `moffatstudio/union-closed-constant`, September 2026) uses the same per-component
slicing for another kernel.

**Importance.** Modest. **Originality.** No earlier proof of the hypothesis at l = 1 was found in a
bounded literature and web search up to 28 November 2026 (`VERIFICATION.md` §3 and
[`review-lit/REVIEW.md`](review-lit/REVIEW.md)). The gap in Liu's Theorem 12 and the repair are not
original; see above.

## Reviews

- [`referee/REFEREE.md`](referee/REFEREE.md) (2026-11-27): an independent AI referee. Verdict: correct;
  five inaccuracies in the remarks. Its own scripts are in `referee/`.
- [`VERIFICATION.md`](VERIFICATION.md) (2026-11-27): a hostile re-check of the proof by the agent
  that also wrote the first Lean proof (§4). Sections 7–10, added on 28 November, document the later
  formalizations. It is not an independent review of the Lean work.
- [`review-2/REVIEW.md`](review-2/REVIEW.md) (2026-11-28): a second independent AI referee (Claude). It
  rechecked the paper, the scripts and the Lean statements; all main Lean theorems faithful, no
  mathematical error, six minor findings, since fixed. It found that the repair proposition was false
  as first printed.
- [`review-lit/REVIEW.md`](review-lit/REVIEW.md) (2026-11-28): an independent AI literature audit. It
  found the anonymous Zenodo note above, which our first version did not cite. Its queries are in
  [`review-lit/QUERY_LOG.md`](review-lit/QUERY_LOG.md).

[`REPORT.md`](REPORT.md) is the original working report of 2026-11-27. Some of its statements are
superseded; its header lists them. Reviews dated before 28 November 2026 cite the paper at
`papers/liu/`; it is now at `paper/`.

## Reproduce

From the repository root:

```sh
python3 -I liu-psd-hypothesis/verify/exact_checks.py | diff - liu-psd-hypothesis/verify/exact_checks.expected   # stdlib only, ~2 s
python3 -I liu-psd-hypothesis/paper/check_paper_numbers.py | diff - liu-psd-hypothesis/paper/check_paper_numbers.expected   # stdlib only, <1 s
(cd lean && lake exe cache get && lake build Liu)
(cd lean && for f in Liu/Audit.lean Liu/AuditMeasure.lean Liu/AuditCoercive.lean Liu/AuditTheoremB.lean Liu/AuditRepair.lean; do lake env lean $f; done)
HYGIENE_ONLY='^\./Liu' scripts/check_lean_hygiene.sh   # forbidden constructs + axiom audit of the Liu audit files
```

`liu-psd-hypothesis/verify/build_lean.sh` does the same Lean steps one module at a time and writes the
audit outputs to a fresh temporary directory, or to `$OUT` if set. Set `LEAN_WRAP` to a command prefix
to run each Lean process under it, for example a memory cap:
`LEAN_WRAP='systemd-run --user --scope -q -p MemoryMax=7G' liu-psd-hypothesis/verify/build_lean.sh`.
`OUT=liu-psd-hypothesis/verify` refreshes the committed outputs.

`verify/numeric_checks.py` (needs mpmath, about ten minutes) runs the adversarial floating-point tests.
The referee scripts are `referee/ref_exact.py`, `ref_extra.py`, `ref_numeric.py`, and
`review-2/r2_exact.py`, `r2_numeric.py`. Paper: `cd liu-psd-hypothesis/paper && tectonic liu-psd.tex`.

CI runs the first two commands, the Lean build and the axiom audit, and compiles the paper. The
numeric checks and the referee scripts are manual only.

## Credits

- J. Liu: the conditionally-IID coupling framework, the hypothesis, its numerical verification and the
  coefficient matrix [O_mn] (arXiv:2306.08824).
- R. Alweiss, B. Huang and M. Sellke: the identity for the i.i.d. coupling that Theorem A generalizes.
- Anonymous, Zenodo [doi:10.5281/zenodo.21938497](https://doi.org/10.5281/zenodo.21938497) (2026-08-14): the first account of the gap in the proof of Liu's Theorem 12
  (Thm 2.2), the repair with independent weights for general laws (Thm 3.3), and a PSD bound for
  l² ≤ 123/500 (Thm 4.1).
- S. Costa (Zenodo, doi:10.5281/zenodo.22072655, 2026-08-23): the first proof of Liu's threshold.
- S. Costa and A. Sadhu (arXiv:2610.02295; Zenodo, doi:10.5281/zenodo.22640478): a stronger bound, by a
  different route.
- A. Moffat (GitHub `moffatstudio/union-closed-constant`, 2026): the same per-component slicing for
  another kernel.

## Licence

The code is under the MIT licence ([`../LICENSE`](../LICENSE)). The paper and the written documents
are under CC BY 4.0 ([`../LICENSE-CC-BY-4.0`](../LICENSE-CC-BY-4.0)). Liu's paper and code are not
redistributed here.
