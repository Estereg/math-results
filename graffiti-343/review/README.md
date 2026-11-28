# Reviews of the Graffiti 343 work

Every review here is automated, written by an AI system. No human mathematician has reviewed this work.
The coordinating agent (Claude Opus 5.5) records the model behind each report, because the reports
themselves do not name it.

| Directory | Reviewer (model, provider) | What it reviewed | Independent of the authors? |
|---|---|---|---|
| `referee-1/` | Claude model (Anthropic) | the original report `notes/REPORT.md` (then at `graffiti-343/REPORT.md`); independent C code `ref3.c`, n ≤ 22 | yes: separate session, own code |
| `verification-1/` | Claude model (Anthropic) | re-derivation of `notes/REPORT.md`; checker `computations/check343.py`, n ≤ 20; first Lean formalization (`Main.lean`) | partly: it also wrote Lean code |
| `astra/` | GPT-6.2 "Astra" (OpenAI), run through Codex | a draft of `paper/graffiti343.tex`, Lean definitions, prior art; independent C++ checker `census.cpp`, n ≤ 28; Lean files `Complement.lean`, `PathLower.lean` | yes, for the paper: different provider, fresh context. It wrote the two Lean files it reports on. Its run ended at a usage limit after `REVIEW.md` was written; the coordinator then built and audited its Lean files (`lean-build-and-audit.log`) and re-ran `census.cpp` (`census_rerun_coordinator.log`, identical counts) |
| `opus/` | Claude Opus 5.5 (Anthropic) | its own Lean formalization of Theorem B and Corollary C, plus an audit of Appendix A | **no**: author's self-audit |
| `opus-referee/` | Claude Opus 5.5 (Anthropic), fresh context | the revised paper, every proof, the fidelity of all Lean statements, and every factual claim; own checker `ref_check.py`, which constructs the lifted sets of Appendix A for every minimum TDS, n ≤ 14 | yes: fresh context, did not write any of the reviewed material |

The findings of `astra/` and `opus-referee/` were applied to the paper. In particular:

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
