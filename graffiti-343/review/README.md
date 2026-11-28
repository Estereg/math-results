# Reviews of the Graffiti 343 work

Every review here is automated, written by an AI system. No human mathematician has reviewed this work.
The coordinating agent (Claude Opus 5.5) records the model, snapshot and scope of each report here.
Some reports also name their model in their header (`opus/LEAN_B.md`, `opus-referee/REVIEW.md`,
`astra/CROSS_REVIEW.md`, `induction-review/REVIEW.md`); the others do not.

A reviewer who contributed a fix or a module is not the independent reviewer of that fix or module.

| Directory | Reviewer (model, provider) | What it reviewed | Independent of the authors? |
|---|---|---|---|
| `referee-1/` | Claude model (Anthropic) | the original report `notes/REPORT.md` (then at `graffiti-343/REPORT.md`); independent C code `ref3.c`, n ≤ 22 | yes: separate session, own code |
| `verification-1/` | Claude model (Anthropic) | re-derivation of `notes/REPORT.md`; checker `computations/check343.py`, n ≤ 20; first Lean formalization (`Main.lean`) | partly: it also wrote Lean code |
| `astra/REVIEW.md` | GPT-6.2 "Astra" (OpenAI), run through Codex | a draft of `paper/graffiti343.tex`, Lean definitions, prior art. **Contributions, not only review:** the repaired proof of the support bound in the case s₂ = 0; the C++ census `census.cpp`, 3 ≤ n ≤ 28; the Lean files `Complement.lean` and `PathLower.lean` | yes, for the draft paper: different provider, fresh context. **No** for its own contributions (the support-bound repair, the census, `Complement.lean`, `PathLower.lean`). Its run ended at a usage limit after `REVIEW.md` was written; the coordinator then built and audited its Lean files (`lean-build-and-audit.log`) and re-ran `census.cpp` (`census_rerun_coordinator.log`, identical counts) |
| `opus/` | Claude Opus 5.5 (Anthropic) | its own Lean formalization: Theorem B and Corollary C (`LEAN_B.md`, with an audit of Appendix A), and `Sharp.lean` (`LEAN_SHARP.md`) | **no**: author's self-audit |
| `opus-referee/` | Claude Opus 5.5 (Anthropic), fresh context; names its model in its header | the revised paper (snapshot SHA-256 `66d256b1…`), every proof, the Lean statements of the files then finished, and every factual claim; own checker `ref_check.py`, which constructs the lifted sets of Appendix A for every minimum TDS, 3 ≤ n ≤ 14. It did **not** audit `Sharp.lean`, which was unfinished at the time (its F2 and Appendix 1) | yes for the material it reviewed: fresh context, did not write any of it. Same provider as the authors |
| `astra/CROSS_REVIEW.md` | GPT-6.2 "Astra" (OpenAI), run through Codex, 2026-11-28; names its model in its header | the finished paper and Lean files at commit `500894b`, including `Sharp.lean`: statement fidelity, fresh build, the audits `AuditB.lean` and `AuditSharp.lean`, a fresh census run to n = 22 | yes for Opus's modules (`TheoremB`, `CorollaryC`, `Sharp`) and the paper; **no** for its own support-bound repair, `Complement.lean`, `PathLower.lean` and census |
| `induction-review/` | Claude Opus 5.5 (Anthropic), fresh context, 2026-11-28; names its model in its header | the Lean formalization of the second proof of Theorem B (`InductionTools.lean`, `TheoremBInduction.lean`, `AuditInduction.lean`) against paper Appendix A, its independence from the support bound, and the paper text that describes it; fresh build, audit and `leanchecker` replay | yes: fresh context, did not write any of it. Same provider as the authors |

The findings of `astra/REVIEW.md`, `opus-referee/` and `astra/CROSS_REVIEW.md` were applied to the paper. In particular:

- **`astra/`, support bound:** the gap in the case s₂ = 0 of the support bound is repaired.
- **`astra/`, other corrections:**
  - the K₂ exception to the formula for A(T̄);
  - the Chellali–Haynes reference;
  - the scope of the claims about each checker;
  - the small-order counts.
- **`opus-referee/`:**
  - the scope of the formalization claims;
  - the review history;
  - the DLPW09 list of open conjectures;
  - file paths and citations.
- **`astra/CROSS_REVIEW.md`:**
  - no ranking of first public disclosure;
  - review and authorship coverage, including GPT's contributions;
  - the exact predicates and ranges of each computation;
  - the wording and exit status of the checkers;
  - metadata and table labels.
