# Already solved by others

This folder holds correct proofs of results that other people published first. We keep them for reference
only. **We claim no priority for anything here.**

> **Use of AI and review status (note added 2026-11-28).** The proofs, the scripts and the reports here
> were produced by AI systems (Claude models, Anthropic), directed by the repository owner. They have been
> reviewed only by AI referee agents that did not produce them (`referee/`, `review/`). No human
> mathematician has checked them, and nothing here has been peer reviewed.

Status as of 2026-11-28. All facts in this file come from the independent audit
[`review/REVIEW.md`](review/REVIEW.md), which checked the prior art through the GitHub API, OEIS history and
DataCite. None of these results is formalized in Lean in this repository.

## Results

| Result | What we prove | Who was first (UTC) | Our report |
|---|---|---|---|
| OEIS A402341 | For even n, v₂(a(n)) = s₂(15n/2), where a(n) is the central coefficient of (1 + x + … + x^15)^n. | [`s66lem/conjectures`](https://github.com/s66lem/conjectures), Lean, `lean/Conjectures/HussainA402341.lean`, first commit 2026-11-26 07:15:15. Then [`the-omega-institute/trureturing` PR #34439](https://github.com/the-omega-institute/trureturing/pull/34439), merged 2026-11-26 09:47:14. | [`oeis/REPORT.md`](oeis/REPORT.md) §2 |
| OEIS A400778, rows 2–6 | The five row conjectures T(2,k) … T(6,k) for single-loop mirror curves (computer-assisted transfer-matrix certificate). | C. Shtabtsovsky, Zenodo, DOI [10.5281/zenodo.24546586](https://doi.org/10.5281/zenodo.24546586), registered 2026-11-26 01:22:01. A closed product formula for all n and k. It also proves the inequality T(n,k) ≤ 4^((n−1)(k−1)) with its equality case (Corollary 3), which our report lists as open. | [`oeis/REPORT.md`](oeis/REPORT.md) §1 |
| OEIS A401159 | T(n,2) = A086601(n) and the degree-6 polynomial for T(n,3). | [`Cameron-Lyons/formal-math-lab`](https://github.com/Cameron-Lyons/formal-math-lab), Lean, 2026-11-23 06:01:26 (T(n,3)). [`nktkt/math`](https://github.com/nktkt/math), Lean, 2026-11-25 13:55:02 (T(n,3)). [`s66lem/conjectures`](https://github.com/s66lem/conjectures), Lean, 2026-11-26 12:19:25 (both). | [`oeis/REPORT.md`](oeis/REPORT.md) §3 |
| WOWII 344, A(T) variant | γt(T) ≤ A(T) − 1 + c(⟨N(L) ∪ L⟩) for trees with n > 2, conditional on Desormeaux–Haynes–Henning (2013). This is **not** the catalogue statement, which uses A(T̄). The same argument gives the A(T) variant of 343. | The catalogue form (A(T̄)): [`vjdad4m/maths`](https://github.com/vjdad4m/maths), Lean, `graffiti-344/Proof344.lean`, 2026-11-25 23:59:23. It implies our variant, because `Graffiti343.half_le_compl_le_tree` in this repository gives A(T̄) ≤ A(T). | [`graffiti-344-AT-reading/REPORT.md`](graffiti-344-AT-reading/REPORT.md) §4 |
| WOWII 372 | γt(T) ≥ vc(T)/(p(T) − 1) for trees with n > 2. A self-contained proof: Lemma 1 for p ≥ 3, and an open-packing certificate over 256 residue trees for p = 2. | J. J. Gebendorfer, DOI [10.13140/RG.2.2.25035.55849](https://doi.org/10.13140/RG.2.2.25035.55849), registered 2026-10-28 17:24. Lean repositories [`8xp4jtb47i5h/wowii372-lean`](https://github.com/8xp4jtb47i5h/wowii372-lean) (created 2026-11-25 16:16) and [`josh-hurst/wowii372-additive-lean`](https://github.com/josh-hurst/wowii372-additive-lean) (created 2026-11-26 04:23). formal-conjectures PR #8305 (2026-11-26 07:35) proposes to mark 372 solved; it is **still open, not merged**. | [`graffiti-344-AT-reading/REPORT.md`](graffiti-344-AT-reading/REPORT.md) §5 |

## Folder contents

- [`oeis/`](oeis/): the OEIS report and its scripts.
- [`graffiti-344-AT-reading/`](graffiti-344-AT-reading/): the WOWII 344 variant and the WOWII 372 proof, with scripts.
- [`referee/`](referee/): the first referee report, 2026-11-27. It has a correction note at the top.
- [`review/`](review/): the independent audit, 2026-11-28, with its own scripts and logs.

Each report has a dated notice at the top. The text below each notice is the original report, kept as history.

## Running the scripts

The reports refer to directories that are not in this repository: `venv/`, `cache/`, `src/` and `dl/`. Commands
such as `./venv/bin/python …` will not work as written. Use Python 3 with the packages below instead:

| Scripts | Needs |
|---|---|
| `oeis/a402341_proof.py`, `oeis/a401159_check.py`, `oeis/a400778_bound.py`, `graffiti-344-AT-reading/scripts/certify372.py`, `check372.py`, `explore372.py`, `referee/a401159_ref.py`, `trees_ref.py`, `mirror_ref.py` | standard library only |
| `oeis/mirror_tm.py`, `build6.py`, `prove_rows.py`, `krylov_dim.py` | numpy, scipy. `prove_rows.py 6` needs `M6.npz`, which `build6.py 6` writes. |
| `graffiti-344-AT-reading/scripts/verify344.py`, `exhaustive372.py`, `sweep_trees.py` | networkx |
| `oeis/verify_independent.py` | numpy, scipy, and the OEIS b-file at `oeis/cache/b400778.txt` |
| `referee/mirror_cert.py`, `shtab_check.py`, `a402341_ref.py` | the OEIS b-files in `referee/dl/` (`b400778.txt`, `b402341.txt`); `shtab_check.py` also needs mpmath |
| `review/*.py` | OEIS b-files passed as arguments; see the file list at the end of `review/REVIEW.md` |

`oeis/fetch.py` and `oeis/show.py` download from OEIS into `cache/`. The downloaded sources (OEIS entries and
b-files, the WOWII snapshot, the catalogue JSON) are not included.

For example, from `oeis/`: `python3 prove_rows.py 2 3 4 5`, then `python3 build6.py 6 && python3 prove_rows.py 6`.
From `graffiti-344-AT-reading/scripts/`: `python3 certify372.py`, `python3 check372.py 11`, `python3 verify344.py 18`.
