# Query and source log (review-lit, 2026-11-28)

Every query used only mathematical search terms. No names of the repository owner, no e-mail
addresses and no repository URLs were sent to any external service. Raw downloads are in the
`dl-*` subdirectories. The scripts in `scripts/` were run with `python3 -I`.

## Polymath11 (Gowers's Weblog), fetched with curl, parsed by `scripts/comments.py`

| page | comments extracted | how read |
|---|---|---|
| 2016/01/21 frankls-union-closed-conjecture-a-possible-polymath-project | 149 | post read where it mentions weights; comments keyword-scanned |
| 2016/01/29 func1-strengthenings-variants-potential-counterexamples | 132 | same |
| 2016/02/08 func2-more-examples | 104 | post sections "Products" and "More twisted products" read |
| 2016/02/13 func3-further-strengthenings-and-variants | 154 | same |
| 2016/02/22 func4-further-variants | 158 | post section "Weighted FUNC" read; every comment dated 18 Mar 2016 or later listed (75 comments including Fritz's comment-155439; the last dated 27 Jul 2023) |

No comment pagination exists on these pages. Keywords: `weighted FUNC`, `power of 2`, `powers of 2`,
`strong FUNC`, `monoton*`, `weight`. Every comment that contains `weighted FUNC` was read in full.
The category page `/category/polymath11/` and the blog search for `union-closed` show no
Polymath11 post after FUNC4.

## Polymath wiki (Wayback Machine)

* `Frankl's_union-closed_conjecture`, snapshot 20250825004641 (revision oldid 9869, last edited
  27 Oct 2016). I read the sections Strengthenings, Weighted FUNC, Uniform weighted FUNC and
  Relationships.
* `Lattice_approach`, snapshot 20250715223130 (oldid 9863, last edited 21 Mar 2016). I read the
  sections "General observations" (cartesian powers) and "From strong FUNC to weighted FUNC"
  (Fritz's power-of-2 proof).
* `Horn_clause_formulation`: fetched, nothing relevant.

## arXiv (export.arxiv.org API; many requests got HTTP 429)

Successful:
* the `id_list` lookups of all cited arXiv ids (2 batches) and the ids of related papers;
* `abs:"union-closed" OR ...` (125 records), `abs:"union-closed"` (108), `ti:"union-closed"` (72),
  merged into `arxiv_uc_records.txt` (128 distinct), with every abstract grepped for
  `weight|monoton|hereditar|up-set|upset|upper set|equivalen|reformulat|kernel|coupling of|every distribution|arbitrary distribution|measure`;
* `all:"union-closed"` (110, newest 2610.02833), `all:"union closed" AND all:weight` (8),
  `all:Frankl AND all:"union"` (74, newest 2610.25049).

Failed (HTTP 429, not retried): separate `abs:` queries for weighted, monotone, equivalent,
hereditary, coupling, measure, distribution, Poonen, FC-family, Lean and Polymath. These are
covered by the local grep of the 128 union-closed abstracts, but not independently.

I downloaded the full texts (pdftotext) and grepped them for `monotone weight`, `weighted FUNC`,
`for every/any distribution/measure`, `arbitrary distribution/measure`, `Polymath`, `Gowers`,
`weight`, `monoton`, `up-set` and `upper set`:
2211.09055, 2211.11731, 2211.11689, 2211.11504, 2211.13139, 2212.00658, 2212.12500, 2306.08824,
2306.12351, 2305.19338, 2504.13347, 1512.00083, 1603.01215, 2208.03803, 2310.02482, 2301.01331,
1702.05947, 1903.02317, 2004.05210, 2609.11358, 2608.25147, 2606.26191, 1309.3297, 2412.18622,
2607.24414, 2211.12401, 2601.19327, 2609.08291, 2610.02295, 2609.25101, 1207.3604, 1902.08765,
and the TU Chemnitz Master's thesis of N. Nagel.

## zbMATH Open (api.zbmath.org `_search`)

`union-closed weighted` (7), `union-closed monotone` (1), `union-closed weight function` (4),
`Frankl conjecture weighted` (8), `union-closed equivalent` (28), `union-closed families Poonen` (9),
`FC-families` (4), `union-closed entropy` (10), `union-closed sets conjecture` (111). I read all
the titles. The relevant hits are cited in REVIEW.md.

## OpenAlex (api.openalex.org/works?search=)

`union-closed weighted`, `union-closed monotone weight`, `Frankl conjecture weighted`,
`union-closed equivalent formulation`, `union-closed Poonen weights`, `union-closed Lean`,
`union-closed entropy distribution`, `Frankl union-closed lattice weight`, `union-closed families`
(50 results each, filtered to titles with "union" or "Frankl"; listing in `dl-db/openalex.txt`).
New leads: Harrafa (HAL hal-05727548), Sadhu–Ursin (Zenodo), several 2026 Zenodo items.

## Semantic Scholar

Seven searches, all refused with HTTP 429. Not used.

## Crossref (api.crossref.org/works/{doi} and query.bibliographic)

DOIs checked: 10.1109/SFCS.1985.5, 10.1016/0097-3165(92)90068-6, 10.37236/12232, 10.37236/9956,
10.1007/s00373-014-1515-0, 10.3390/e25050767, 10.1109/CISS59072.2024.10480167,
10.1007/978-3-642-31374-5_17, 10.1080/10586458.2024.2410964, 10.37236/5749. Bibliographic queries:
Cambie's NAW survey (no DOI found; I checked the NAW PDF itself) and Marić–Vučković–Živković 2019 (no DOI found).

## HAL (api.archives-ouvertes.fr)

`halId_s:hal-05727548` (metadata and abstract); `"union-closed"` (10 records). The PDF of
hal-05727548 is behind a bot challenge (Anubis), so I read only the abstract.

## Zenodo (zenodo.org/api/records)

`"union-closed" AND (weight OR weighted OR monotone)` (6), `"union closed" AND (...)` (5),
`"union-closed" AND (Lean OR formalization OR formalised OR formalized)` (12),
`"union-closed" AND (equivalent OR equivalence OR reformulation)` (2),
`"union-closed" AND (Poonen OR "FC-family" OR "FC-families")` (1), `"union-closed sets conjecture"` (31),
`"weighted FUNC"` (0). I flagged descriptions that mention weights or monotonicity and read them.
Records read: 16884633, 23645724, 24609066, 23459425, 21269439, 23273232, 24437414, 22225967, 23322347.

## MathOverflow / Math.SE (api.stackexchange.com search/advanced)

`union-closed weighted`, `union-closed monotone`, `Frankl weighted`, `union closed weight` on both
sites. I read questions 490226, 481791 (with answers and comments) and 230153.

## GitHub (gh)

* google-deepmind/formal-conjectures: `FormalConjectures/Wikipedia/UnionClosed.lean` (read in full),
  its commit history, `FormalConjectures/OptimizationConstants/6a.lean` (read), issues and PRs
  matching "union closed", "union-closed" and "Frankl" (issues 2285, 5001, 7524; PRs 123, 684, 1255,
  2599, 3123, 3749, 5839, 7528, 8534).
* lefttosolve2/open-math-agents (upstream of the local fork): PRs matching
  `Constant6a OR union_closed OR UnionClosed OR union-closed` (50 listed); the repository tree;
  the files `proofs/Constant6a.*.lean`, `proofs/UnionClosed.union_closed.variants.yu.lean` and
  `reductions/UnionClosed.*`, `reductions/Constant6a.*`, `reductions/opg-frankls-*`,
  `reductions/wp-frankl-*`.
* nuki019/union-closed-03830 (metadata, README, tree), boonsuan/entropy-inequality (metadata, tree).
* Repository search: `union-closed`, `union closed Lean`, `frankl conjecture`.
  Code search: `"weighted FUNC"` (1 hit: senamakel/math-superagent, read), `"weighted union-closed"`,
  `"monotone weight" union-closed`, `"union-closed" "monotone weight"`,
  `UnionClosed monotone weight lean`, `"weighted Frankl"` (no hits).

## Other web

* WebSearch (3 queries): `"weighted FUNC" union-closed`; `union-closed sets conjecture equivalent
  weighted version monotone weights up-set proof` (extended); `mathoverflow union-closed conjecture
  weighted monotone weight Frankl equivalent`.
* teorth.github.io/optimizationproblems/constants/6a.html (read).
* NAW 5/24 nr. 4 (Dec 2023): first pages of the PDFs for pp. 219 (Cambie) and 225 (Roos).

## Not reached

Google Scholar (not tried); Semantic Scholar (429); the full text of Poonen 1992 (earlier reviewers
reported a 404 or 403 error; I did not retry); Vaughan 2002/2003/2004 and Morris 2006 (metadata
only); the full text of Harrafa 2026 (bot wall); Lean Zulip; the AFP entry page (empty response).
