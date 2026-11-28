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
| Proposition (repair) | a finitely supported repair of Liu's Theorem 12, with 11 parameters instead of 9 | `Liu.repair`; the statement as first printed is false: `Liu.not_repairAsPrinted` |

All the Lean theorems above depend only on `propext`, `Classical.choice` and `Quot.sound`. The
audit files are `lean/Liu/Audit.lean`, `AuditMeasure.lean`, `AuditCoercive.lean`, `AuditTheoremB.lean`
and `AuditRepair.lean`; their recorded outputs are in [`verify/`](verify/).

**Not formalized** (paper §"What is not formalized"):
- the Hilbert–Schmidt estimate of the tail lemma and the Cauchy-estimate remark (Lean uses a different
  argument);
- the rest of the section on Liu's paper: the gap in the proof of Liu's Theorem 12, the numbers that
  show it, the passage from finitely supported to general measures, the count of 11 parameters, and
  the remarks on Liu's formula (80) and on his code;
- the numerical remarks on [O_mn], including the exact LDLᵀ checks up to 41 and the sections that
  contain the row m = 2;
- the sharpness remark, which is experimental.

**What this does not do.**
- It does not prove Liu's Theorem 13. That theorem also needs the global-minimizer hypothesis of §V-B,
  and the reduction of his Theorem 12, whose proof has a gap for mixture weights 0 < q < 1.
- It does not improve any bound for the union-closed sets conjecture. S. Costa and A. Sadhu
  (arXiv:2610.02295) proved Liu's threshold, and a stronger bound, by a different route that does not
  use this hypothesis.

**Importance.** Modest. **Originality.** No earlier proof of the hypothesis was found in a bounded
literature and web search up to 27 November 2026 (`VERIFICATION.md` §3).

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
- S. Costa and A. Sadhu (arXiv:2610.02295): a separate proof of Liu's threshold, by a different route.

## Licence

The code is under the MIT licence ([`../LICENSE`](../LICENSE)). The paper and the written documents
are under CC BY 4.0 ([`../LICENSE-CC-BY-4.0`](../LICENSE-CC-BY-4.0)). Liu's paper and code are not
redistributed here.
