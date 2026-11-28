# Query log: literature audit of the Liu PSD work (2026-11-28)

Only mathematical search terms were sent. Downloads are in `dl-*` and were read with `pdftotext`, `grep` or `python3 -I`.

| # | Source | Query | Result |
|---|---|---|---|
| 1 | Semantic Scholar API | `paper/arXiv:2306.08824/citations` | 14 citers (`dl-api/s2_cit.json`). The paper-details call returned HTTP 429. |
| 2 | Semantic Scholar API | keyword search ×3 (PSD kernel, concavity, conditionally IID) | HTTP 429 every time, so no results |
| 3 | OpenAlex | `title.search:conditionally IID coupling`; `cites:W4393407100` | Liu = W4393407100 (CISS DOI plus arXiv). 14 citers, including a Zenodo record 23480218 that S2 does not list (`dl-api/oa_citers.json`) |
| 4 | OpenAlex | search: "positive semidefinite binary entropy union-closed", "union-closed entropy coupling", "single-letter entropy method union-closed ceiling", "concavity obstruction union-closed Liu" (from 2023) | nothing new on the PSD hypothesis. The Moffat paper and the anonymous note are not indexed |
| 5 | arXiv API | `abs:"union-closed"`, `abs:"union closed"`, `ti:"union-closed"`, `abs:"Frankl's conjecture"`, `all:"conditionally IID"`, `abs:"union-closed" AND abs:entropy` (2023+) | list in `dl-api/arxiv_*.xml`. Entropy-method papers after Liu: Jiang 2609.08291, Costa–Sadhu 2610.02295, Wakhare 2312.14743, Ho 2601.19327 |
| 6 | arXiv API | `au:Liu_Jingbo` | no later union-closed paper by Liu |
| 7 | arxiv.org/abs/2306.08824 | submission history | v1 only |
| 8 | Liu homepage, CV (updated 2026-10-29) | "union", "erratum" | CISS 2024 listed. No journal version and no erratum. Code files frankl3/5/7.m |
| 9 | Crossref | 10.1109/CISS59072.2024.10480167; 10.37236/12232; 10.1287/moor.13.4.581 | CISS 2024, pp. 1–6, Liu. AHS EJC 31(3) P3.35. Winkler 1988 |
| 10 | Zenodo API | `title:"union-closed"`, `title:"union closed"`, `description:"union-closed sets conjecture"`, `description:"conditionally IID"`, `title:Frankl` | **21938497** (anonymous, 2026-08-14), 22072655 (Costa, 2026-08-23), 22640478/22640479/22727713 (Costa–Sadhu), 23480218 → 23645724 (Bhattacharjee–Bhattacharya) |
| 11 | Zenodo files | 21938497 PDF; 23645724 zip | read in full / `paper/main.tex` grepped |
| 12 | GitHub | `gh search repos`: "union-closed liu", "union-closed entropy", "union-closed conjecture lean", "frankl union-closed constant", "union-closed semidefinite" | gregomaspero/union-closed-entropy-bound |
| 13 | GitHub | `gh search code "2306.08824"` | ~40 files. Read: moffatstudio/union-closed-constant (via contents API), ipitchford/frankl-concavity-obstruction, anaxia-research/eUUR, wustep/maths, senamakel/math-superagent, nuki019/union-closed-03830, Joe975/math-lab, grandchallenge/MATHSOLVE |
| 14 | GitHub | code search "union-closed semidefinite", "frankl7", and 3 more | 0 relevant hits, then HTTP 403 rate limit. The last 3 queries did not run |
| 15 | StackExchange API | `union-closed` on mathoverflow and math (since 2023-06) | no question on Liu's hypotheses |
| 16 | zbMATH Open API | `union-closed py:2023-2026` (58 hits) | nothing on the PSD hypothesis or the Theorem 12 gap |
| 17 | Full texts grepped for semidefinite, PSD, Theorem 12, Lemma 11, (80), hypothes | Jiang 2609.08291, Costa–Sadhu 2610.02295, Wang 2609.25101, Devale et al. 2611.06677, Cambie 2306.12351 and 2212.12500v2, Hu–Shi–Zhou 2507.11008, Hachimori–Kashiwabara 2511.19833, AHS 2211.11731, Sawin 2211.11504, Bhattacharjee–Bhattacharya, Maspero, Moffat paper.tex and notes, anonymous note | see REVIEW.md §1 |
| — | Google Scholar | not queried (blocks automated access) | — |
| — | CISS 2024 full text | not accessible (IEEE paywall) | — |
