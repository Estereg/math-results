# Literature, credit and contacts review: the union-closed (Frankl) results

Date: 2026-11-28. Independent literature referee pass over the paper
`frankl-lean/paper/weighted-union-closed.tex` and the files `frankl-lean/README.md`, `VERIFICATION.md`,
`REPLAY_AND_PRIOR_ART.md`, `notes/*`, `review-2/`, `review-3/` and `review-4/`.
I did not edit any file outside `frankl-lean/review-lit/`. I committed nothing, pushed nothing
and contacted no one. The query log is in [QUERIES.md](QUERIES.md). Downloads are in `dl-*/` and
scripts in `scripts/`.

Severity scale: **High** means a referee would require the fix before circulation (credit or an
overclaim). **Medium** means a referee would expect the fix. **Low** is a nit.

## 0. Bottom line

1. **Theorem A, direction FC ⇒ weighted FUNC: I found no prior art.** I scanned all 697
   comments of the five Polymath11 posts, read every FUNC4 comment posted after Fritz's remark,
   and searched the Polymath wiki, arXiv (abstracts plus 33 full texts), zbMATH, OpenAlex, HAL,
   Zenodo, MathOverflow and GitHub. None of them proves or states this implication.
2. **The paper's account of who asked the question, and of where the construction comes from,
   is incomplete (High).**
   * The question was raised publicly by **Gowers on 26 January 2016**, right after
     **T. Bloom** recorded a failed proof attempt on 25 January 2016. That is seven weeks before
     Fritz's remark of 18 March 2016, which the paper presents as the source of the question.
   * The cube extension (Lemma `ext` with b = 2) is a special case of **Fritz's "fibre bundle"
     construction**. Gowers described that construction in FUNC2 (8 Feb 2016), and Fritz used
     it in his power-of-two proof on the Polymath wiki page *Lattice approach*, which the paper
     does not cite.
   * The k-fold product of a family is also a Polymath11 tool (FUNC2; Fritz's lemma on the wiki).
3. **Poonen's theorem had been machine-checked before (High).** Marić, Vučković and Živković
   (arXiv:1902.08765, 2019) formalised in Isabelle/HOL both certificate directions of Poonen's
   theorem: a weight certificate implies FC (their Theorem 1), and a dual certificate implies
   non-FC (their Theorem 2, which they call "the first time that it is formalized"). The paper
   cites only their 2012 paper. `FranklPoonen` looks like the first *Lean* proof, and the first
   formal proof stated as a single "iff" via a theorem of the alternative. It is not the first
   formalisation of the theorem.
4. **Other Lean proofs of unweighted family-level bounds are missing from the paper and the
   README (Medium).** The open-math-agents registry (`lefttosolve2/open-math-agents`) merged
   Lean proofs of `(3 − √5)/2 ≤ C6a` (PR #2846, 27 Nov 2026 05:23 UTC) and of larger constants up
   to `0.38273 < C6a` (PR #2871). They prove the statements of formal-conjectures'
   `OptimizationConstants/6a.lean`. They are all unweighted. I found no formalisation of a
   *weighted* union-closed bound other than this repository's.
5. **Overclaim (High):** the public GitHub description of the repository reads "Lean-checked and
   **refereed** results". The paper itself says it has not been peer reviewed.
6. **Weighted `(3 − √5)/2` (Corollary C1):** it follows from Sawin's Theorem 2, which is stated
   for an arbitrary distribution, together with Gibbs' inequality, as the paper says. A lead the
   paper misses: Yu (Entropy 2023) defines his quantity Γₙ(t) as an infimum over **arbitrary
   laws** with marginals ≤ t and a supremum over self-couplings. If so, Theorem C would turn
   Yu's 0.38234 into a weighted bound without further assumptions. I did not check this to the
   end.
7. **Related 2026 work that the paper should mention (Medium):** C. Harrafa, HAL hal-05727548
   (26 Aug 2026), proves weighted FUNC with constant 1/2 for strictly positive monotone weights
   under an extra "hereditary correlation condition". I read only the abstract. It is a special
   case, not the equivalence.

## 1. Prior-art table

| # | Item | What I found | Verdict |
|---|---|---|---|
| 1 | Statement of weighted FUNC (monotone weights on a UC family) | **Bloom**, initial-post comment-153807 (25 Jan 2016): "a weighting μ on a union-closed family 𝒜 such that μ(A∪B) ≥ μ(A)". On a UC family this is exactly monotonicity. Then Gowers, FUNC1 (max and min versions), FUNC3 (geometric mean), Edgington's reduction to monotone weights, and FUNC4 §"Weighted FUNC" (22 Feb 2016). Polymath wiki §5.1.3. | known (correctly attributed to Gowers in the paper; Bloom's earlier formulation is not cited) |
| 2 | The question "does weighted FUNC follow from FUNC?" | **Gowers**, comment-153830 on the initial post (26 Jan 2016), verbatim: "I think it would be interesting to decide whether weighted FUNC follows from FUNC itself. I had tried it too without getting anywhere. The idea I looked at was to try to compress the weights somehow until they were all the same…". Bloom's comment-153807 is a failed attempt at the same implication ("I thought briefly that it easily followed from FUNC, before I realised my error"). Fritz, FUNC4 comment-155439 (18 Mar 2016, 10:06), verified verbatim. | open in 2016; no later answer found |
| 3 | FC ⇒ weighted FUNC for all monotone weights (Theorem A, (a)⇒(c)) | Not in any of the 74 FUNC4 comments posted after Fritz's remark (through 27 Jul 2023). Not in the wiki (main page revision of 27 Oct 2016: only "injection-to-superset ⇒ uniform weighted FUNC ⇒ weighted FUNC; uniform weighted FUNC ⇒ injection-to-larger"). Not in any of 128 arXiv union-closed abstracts, 33 full texts, zbMATH, OpenAlex, Zenodo, HAL, MathOverflow (481791 restates weighted FUNC in a 2024 comment without an answer) or GitHub code. | **no prior art found in the sources searched** |
| 4 | Power-of-two case and the extension construction | Polymath wiki, *Lattice approach*, §"From strong FUNC to weighted FUNC" (page last edited 21 Mar 2016): "Strong FUNC implies weighted FUNC in the special case where every weight is a power of 2. Proof sketch: Use the fibre bundle construction with base 𝒜. For the fibre 𝒜_B, take a Boolean algebra of size w(B)…". The fibre bundle is from FUNC2 (8 Feb 2016, §"More twisted products", credited to Fritz). Lemma `ext` (b = 2) is this construction in set language. The difference is the normalisation min g = 0: it makes every new element strictly rare, so plain FC suffices. In Fritz's version the new elements have abundance exactly 1/2, hence his need for strong FUNC. Theorem B's extension with fibre 𝓗₀ is a fibre bundle with fibre 𝓗₀. | **partly anticipated (cite FUNC2 and the wiki page)** |
| 5 | Product and symmetric-power step | Products of families with disjoint ground sets: FUNC2 §"Products". k-fold powers to dilute the ground set: Fritz, FUNC4 comment-155451, and wiki *Lattice approach* §"General observations". I did not find the symmetrisation by a coordinate transposition (Lemma `sym`) or the finitary mixing lemma. Methodological analogue: deducing weighted statements from unweighted ones by blow-up (Galvin–Tetali, as recalled in Samotij's survey arXiv:2607.24414). | standard tools; the specific combination was not found |
| 6 | MWF ⇔ HW per family (LP duality); layer cake | The LP is in FUNC4 (Gowers) and FUNC3 comment-154584 (Fritz, optimisation form). Gowers' duality computation is FUNC4 comment-154751. The decomposition of a monotone weight into indicators of up-sets is **Fritz, FUNC3 comment-154704** (21 Feb 2016). The element-distribution reformulation for one family is in Gowers's initial post ("does there exist a probability distribution on the elements…"), where he calls it a trivial yes under FC. HW is the fractional (LP) relaxation of "uniform weighted FUNC" (one element good for every up-set), which **Edgington** disproved (FUNC3 comment-154685, ℤ₅ with 2-intervals, the 7 sets containing {2,3}). I did not find HW stated. | **equivalent/implied by known results** (LP duality of the FUNC4 formulation); the explicit HW form was not found |
| 7 | Kernel form K (HW ⇔ K) | Not found. It is routine (Hall, Strassen or max-flow). Nearest Polymath relatives: injection-to-superset (FUNC1, wiki) and Balla's disjoint-intervals conjecture (wiki §5.1.6). | **no prior art found in the sources searched** (routine) |
| 8 | Theorem B (an attained optimum transfers to weights) | No source discusses attainment of c*. Related: Poonen's "strong FUNC" (as stated on the wiki), K. Roos, NAW 5/24 nr. 4 (2023) p. 225, Conjecture 3 (tight families have 2^k members; formal-conjectures `cardinality_even_of_union_closed_tight`), Tao's constant 6a = c* (formal-conjectures `OptimizationConstants/6a.lean`), and the Pulaj–Raymond–Theis optimisation view (EJC 23(3) 2016 P3.23). None of them addresses weights or attainment. | **no prior art found in the sources searched** (search narrow by nature) |
| 9 | Theorem C / Corollary C1 (weighted (3 − √5)/2) | Sawin, arXiv:2211.11504, Theorem 2, is stated for "independent samples from a distribution over subsets of [n]". Gilmer, arXiv:2211.09055, asks the arbitrary-distribution question himself ("Does it hold for any distribution A with Pr[Aᵢ = 1] ≤ p…"). Sawin's Question 9 is phrased for any measure μ. Theorem C is one Gibbs step on top of these. No paper states the monotone-weight form ("weight" occurs 0 times in Gilmer, AHS, CL, Sawin, Pebody, Yu and Cambie). Constant-1/2 special classes: Zargar 2023 (product weights), Gendler 2025 (product measures), Harrafa 2026 (monotone weights with an extra condition; abstract only). | **equivalent/implied by known result** (Sawin 2022, Thm 2, plus Gibbs; the weighted statement itself was not found written) |
| 10 | Larger weighted constants (paper's conditional remark) | Yu, arXiv:2212.00658, p. 5: "Relaxing P_{Xⁿ} = Unif(𝒜) to arbitrary distributions such that P_{Xᵢ}(1) ≤ t, we obtain Γₙ(t) ≤ 1 where Γₙ(t) := inf_{P_{Xⁿ}: P_{Xᵢ}(1) ≤ t} sup_{couplings} H(Zⁿ)/H(Xⁿ)". This is the self-coupling form E(c) of the paper. | lead, not checked: Yu's 0.38234 probably transfers unconditionally |
| 11 | Local certificates transfer to monotone weights (Lemma `cert-upset`, Cor. `cert`) | The argument is the trace-class argument behind Poonen's theorem, applied to each up-set. It is not stated for weights on sets in Bruhn–Schaudt (the only weights are Poonen's and Marković's element weights, and Leck–Roberts–Simpson size weights), Pulaj (arXiv:1702.05947, arXiv:1903.02317), Pulaj–Wood 2024, MZV 2012 or MVŽ 2019 (full-text search). Poonen 1992, Vaughan 2002–2004 and Morris 2006 were not reached. | **undetermined**: the primary sources where a remark of this kind would sit (Poonen 1992, Vaughan, Morris) were not read |
| 12 | HW when a member has size 1 or 2 (Prop. `small`) | The unweighted case is Sarvate–Renaud 1989 (as cited by BS15). The weighted case follows from item 11. | weighted form: no prior art found; unweighted form classical (cite Sarvate–Renaud) |
| 13 | Poonen's characterisation, Lean formalisation (`FranklPoonen`) | Isabelle/HOL: MVŽ 2019 (arXiv:1902.08765), Theorems 1 and 2. Their Theorem 2 (a dual sequence (𝓕ᵢ, cᵢ) with Σ cᵢ(2·#ₐ𝓕ᵢ − \|𝓕ᵢ\|) < 0 for all a shows non-FC) is the hard direction, and they write that "this is the first time that it is formalized". No Lean formalisation found. | **prior art found (Isabelle: Marić–Vučković–Živković, arXiv:1902.08765)**; Lean version not found |
| 14 | HW for ≤ 6 points (computation), ≤ 5 points (proof) | Not found. FC itself is known for ≤ 12 elements (Vučković–Živković 2017) and ≤ 50 sets; unrefereed 2026 Zenodo claims give ≤ 54 sets (Bhattacharjee–Bhattacharya, 10.5281/zenodo.23645724) and ≤ 62 sets (Peng, 10.5281/zenodo.24386036). These do not transfer to weights. | **no prior art found in the sources searched** |
| 15 | Weighted bounds in Lean or another prover | formal-conjectures: unweighted only. OMA: unweighted only (I grepped the six Constant6a proofs and the Yu proof; "weight" appears only for convex-combination weights). nuki019: unweighted. Ho: Boppana's inequality only. AFP / Koutsoukou-Argyraki–Paulson: transitive case. Hachimori–Kashiwabara: ideal families. | **no prior art found in the sources searched** |

## 2. Credit and bibliography findings

### 2.1 Findings with fixes

**C1 (High). The question of FC ⇒ weighted FUNC is credited only to Fritz.** The abstract ("T. Fritz
asked whether the converse holds"), §1, the README of `notes/` and PROOF.md cite only Fritz,
18 March 2016. *Fix:* "Gowers asked whether weighted FUNC follows from FUNC (comment of 26 January
2016 on the initial Polymath11 post, after an attempted proof by T. Bloom), and Fritz recorded on
18 March 2016 that the question was still open." Add two bibliography entries:
* T. Bloom, comment of 25 Jan 2016 (#comment-153807);
* W. T. Gowers, comment of 26 Jan 2016 (#comment-153830);

both on <https://gowers.wordpress.com/2016/01/21/frankls-union-closed-conjecture-a-possible-polymath-project/>.

**C2 (High). The extension lemma is Fritz's fibre-bundle construction.** The paper says "The
power-of-two case is close to Fritz's 2016 remark … The new ingredients are a normalisation …, a
symmetric-power construction, and a finitary approximation (mixing) lemma". It does not say that
the cube extension *is* the construction of Fritz's power-of-two proof. *Fix:*
* cite FUNC2 (W. T. Gowers, "FUNC2 — more examples", 8 Feb 2016,
  <https://gowers.wordpress.com/2016/02/08/func2-more-examples/>, §"More 'twisted' products") and
  the wiki page *Lattice approach* (Wayback snapshot 20250715223130 of
  `michaelnielsen.org/polymath/index.php?title=Lattice_approach`,
  §"From strong FUNC to weighted FUNC");
* state in Lemma `ext` that the construction is the fibre bundle with Boolean-algebra fibres
  (fibre 𝓗₀ in general), and that the new point is the normalisation min g = 0, which makes plain
  FC suffice;
* drop "symmetric-power construction" from the list of new ingredients, or narrow it to the
  symmetrisation step. Products and k-fold powers are FUNC2 §"Products" and Fritz's FUNC4
  comment-155451.

**C3 (High). Prior Isabelle formalisation of Poonen's theorem.** Add F. Marić, B. Vučković,
M. Živković, *Fully automatic, verified classification of all Frankl-complete (FC(6)) set
families*, arXiv:1902.08765 (I found no DOI; check before citing a venue). Change "Poonen's
characterisation, which we formalise" to "which we formalise in Lean; both certificate directions
were formalised in Isabelle/HOL in [MVŽ19]". The same change applies to the README (Result 3),
VERIFICATION.md (G1) and §"Formalisations" of the paper.

**C4 (Medium). Other Lean formalisations of unweighted bounds are not mentioned.** In the paper
(§"Formalisations") and the README ("Other formalizations"), add:
* formal-conjectures `FormalConjectures/OptimizationConstants/6a.lean` (Tao's constant 6a, with
  `c6a_lower_bound_first : (3 − √5)/2 ≤ C6a` stated with `sorry`);
* the merged open-math-agents proofs of `Constant6a.c6a_lower_bound_first` (PR #2846, merged
  2026-11-27 05:23 UTC), `c6a_lower_bound_intermediate` (#3049), `c6a_lower_bound` (#3085),
  `c6a_lower_bound_improved` (`0.38272 < C6a`, #2871, merged 2026-11-27 17:05 UTC) and
  `UnionClosed.union_closed.variants.yu` (#3250), all in `github.com/lefttosolve2/open-math-agents`,
  directory `proofs/`, all unweighted.

The two "no other formalisation" sentences quoted in §4, W4 must then be corrected.

**C5 (Medium). Missing Polymath credits for the routine parts.**
* Lemma `layer` (layer cake): Fritz, FUNC3 comment-154704 (21 Feb 2016) gives exactly this
  decomposition, including the non-uniqueness remark.
* LP and duality: Fritz, FUNC3 comment-154584; Gowers, FUNC4 comment-154751.
* HW is the fractional relaxation of the wiki's "uniform weighted FUNC", which Edgington
  disproved (FUNC3 comment-154685). That is worth one sentence.
* The ℤ/5 up-set of `FranklA.cyc5Up_no_matching` (ADDENDA §5) is Edgington's family; credit him.

**C6 (Medium). Missing classical and optimisation references a referee would expect.**
* Sarvate–Renaud 1989 for members of size 1 and 2 (take the exact reference from BS15's
  bibliography, entries [62]/[63]; I did not verify it independently).
* Pulaj–Raymond–Theis, *New conjectures for union-closed families*, Electron. J. Combin. **23**(3)
  (2016), P3.23, doi:10.37236/5749. This is the "recent paper" that FUNC4 links for the
  optimisation formulation (verified via Crossref).
* Pulaj, *Cutting planes for families implying Frankl's conjecture*, doi:10.1090/mcom/3461
  (Math. Comp., per OpenAlex), and Pulaj–Wood, *Local configurations in union-closed families*,
  Exp. Math. **34**(4) (2024), 719–727, doi:10.1080/10586458.2024.2410964 (Crossref).
  Both compute Poonen weights.
* Vaughan and Morris (FC-families), if §7 discusses which certificates are known.

**C7 (Low). Related work to mention.**
* Harrafa, HAL hal-05727548 (2026): weighted FUNC with constant 1/2 under an extra condition.
* MathOverflow 481791 (2024): a product-weight strengthening. Under Theorem A, its "x_k → 1"
  version is equivalent to FC.
* Sadhu–Ursin, Zenodo 10.5281/zenodo.23322346 (12 Oct 2026): an unrefereed claim
  c ≥ 0.382977. This belongs in the larger-constants remark if that remark is meant to be current.
* Roos, NAW 2023, p. 225, Conjecture 3. Poonen's strong FUNC is relevant to Example `zero` and
  the observation that the families with t* = 0 are block power sets.

### 2.2 Bibliography entries checked against a primary record

| key | check | result |
|---|---|---|
| AEL20 | Crossref 10.37236/9956 | EJC 28(2) P2.3, 2021: correct |
| AHS22 | Crossref 10.37236/12232 | EJC 31(3) P3.35, 2024, title correct |
| Bop85 | Crossref 10.1109/SFCS.1985.5 | FOCS 1985, pp. 20–29: correct |
| Bop23 | arXiv 2301.09664 | correct |
| BS15 | Crossref | Graphs Combin. 31(6) 2043–2074: correct |
| Cam22, CL22, Gil22, Peb22, Saw22, Zar23, Gen25 | arXiv API | titles, authors, ids correct |
| Cam23 | NAW PDF p. 219 | NAW 5/24 nr. 4 (Dec 2023), begins p. 219; the next article begins p. 225, consistent with 219–224 |
| CS26 | arXiv 2610.02295 | correct (Simone Costa, Ankan Sadhu) |
| FormalConj | GitHub | file path and `UnionClosed.union_closed` correct |
| Fri16 | FUNC4 page | comment-155439, 18 Mar 2016 10:06, quote verbatim |
| Gow16a/c/d | fetched | URLs and dates correct; **Gow16b (FUNC2) and the initial post are missing** (C1, C2) |
| Ho26 | arXiv 2601.19327; GitHub | correct; the repository contains only `entropy.lean` |
| Jia26 | arXiv 2609.08291 | correct (first name Yunjiang) |
| Liu23 | Crossref | CISS 2024, pp. 1–6: correct |
| MZV12 | Crossref | LNCS (CICM 2012) 248–263: correct |
| Nuki | GitHub API | created 2026-11-26T10:33:14Z: correct |
| PolyWiki | Wayback | correct; also cite the *Lattice approach* page (C2) |
| Poo92 | Crossref | JCTA 59(2) 253–268, 1992: correct |
| Wan26 | arXiv 2609.25101 | correct |
| Yu22 | Crossref | Entropy 25(5) 767, 2023: correct |
| AFP | not re-checked | the entry page returned an empty response; review-2 verified it |

I found nothing of others presented as the authors' own, apart from the omissions C2 and C3.

## 3. Contacts

Nobody has been contacted (as stated in the task). Two conditions should hold before anyone is
contacted: a human mathematician has checked §4 of the paper, and C1–C3 are fixed. The
message should ask whether the result is known. It should not claim novelty.

| who | why | public channel | priority |
|---|---|---|---|
| **T. Fritz** | Recorded the open question (18 Mar 2016); gave the power-of-two case and the fibre-bundle construction that Lemma `ext` reuses. | The e-mail address on his current institutional page or recent arXiv papers. Optionally, a public reply under FUNC4 comment-155439. | **yes, first** |
| **W. T. Gowers** | Posed weighted FUNC and asked the question himself (26 Jan 2016); host of Polymath11. | One public comment on the FUNC4 post (gowers.wordpress.com), linking the preprint and citing comments 153830 and 155439. That reaches the Polymath11 participants. An e-mail via his institutional page is optional. | **yes** |
| T. Bloom | Attempted the implication (25 Jan 2016). | Covered by the same blog comment; courtesy only. | low |
| formal-conjectures maintainers (google-deepmind/formal-conjectures) | Optional: propose a statement `union_closed.variants.weighted` (monotone weighted, `research open`), with a note that it is proved equivalent to `union_closed` in Lean. Their file needs no correction: `FranklA.frankl_iff_formalConjectures` agrees with it. | A GitHub issue on that repository, after a public preprint exists. | optional |
| C. Harrafa | Overlapping 2026 work on weighted FUNC with constant 1/2. | The address on the HAL deposit hal-05727548. | low, optional |
| Y. Wang | The paper's dichotomy (monotone weights versus min-type weights) uses his result. | The address on arXiv:2609.25101. | low, optional |
| Polymath wiki | The "Relationships" section could record the equivalence. | The wiki is archived (Wayback); I know of no working edit channel. | skip |

No one else needs to be told: Ho, nuki019, the OMA contributors and the Isabelle authors have
results that are only cited.

## 4. Originality verdicts

| result | verdict |
|---|---|
| Theorem A, (a) ⇒ (c): FC ⇒ weighted FUNC | **no prior art found in the sources searched**: the comments of the five Polymath11 posts (initial post and FUNC1–4), the wiki (2 pages), arXiv (128 records, 33 full texts), zbMATH (9 queries), OpenAlex (9), HAL, Zenodo (7), MathOverflow and Math.SE (8), GitHub repository and code search; see QUERIES.md. The power-of-two case and the extension construction are partly anticipated (Fritz, wiki *Lattice approach*). |
| Theorem A, MWF ⇔ HW per family | **equivalent/implied by known result**: LP duality of the FUNC4 formulation (Gowers 2016; Fritz FUNC3 comments 154584 and 154704) |
| Theorem A, HW ⇔ K | **no prior art found in the sources searched** (routine Hall/max-flow) |
| Theorem B | **no prior art found in the sources searched** (same sources; no source discusses attainment of c*) |
| Weighted (3 − √5)/2 (Theorem C, Cor. C1) | **equivalent/implied by known result**: Sawin, arXiv:2211.11504, Theorem 2 (arbitrary distributions) plus Gibbs' inequality. Not found written for monotone weights. |
| Local certificates ⇒ weighted FUNC (Lemma `cert-upset`, Cor. `cert`, `cor:fcfamily`) | **undetermined**: Poonen 1992, Vaughan and Morris were not read, and these are the likely places for such a remark |
| HW for members of size 1 or 2 | weighted: **undetermined** (as above); unweighted: prior art (Sarvate–Renaud 1989) |
| Lean formalisation of Poonen's theorem | **prior art found**: Isabelle/HOL, Marić–Vučković–Živković, arXiv:1902.08765 (both directions as certificate tests). The Lean "iff" form: no prior art found. |
| Lean formalisation of a weighted bound / of Theorems A, B | **no prior art found in the sources searched** |

## 5. Wording and rigor findings

* **W1 (High).** GitHub description of `Estereg/math-results`: "Lean-checked and refereed
  results". Not refereed. Change to "Lean-checked results with AI audit reports; not peer
  reviewed".
* **W2 (High).** Paper abstract and §1, notes/README.md and notes/PROOF.md attribute the question
  to Fritz alone (C1).
* **W3 (High).** Paper §1 "What is and is not new": "The new ingredients are a normalisation …, a
  symmetric-power construction, and a finitary approximation (mixing) lemma." The extension is
  Fritz's fibre bundle, and powers are standard (C2). Same sentence in PROOF.md ("New here … The
  power-of-2 case is Lemma 1") and VERIFICATION.md ("The new ingredients are …").
* **W4 (Medium).** Two statements are outdated:
  * `notes/STATE_OF_THE_ART.md` §1.5: "I found no formalisation of the family-level (3−√5)/2
    theorem other than this campaign's";
  * `REPLAY_AND_PRIOR_ART.md`, Conclusion item 4: "I found no Lean, Isabelle or Coq formalization
    of the family-level (3 − √5)/2 theorem".

  nuki019 (created 26 Nov 2026) and OMA #2846 (merged 27 Nov 2026) contradict both. Mark both
  files as superseded on this point, or correct them (C4).
* **W5 (Medium).** In the paper, "We also formalise Poonen's characterisation" (abstract, §7)
  should say "in Lean" and cite MVŽ19 (C3).
* **W6 (Medium).** The larger-constants remark in §6 may undersell Yu (item 10 of the table).
  Check whether Yu's main theorem bounds Γₙ(t) as defined; if so, state weighted 0.38234 as a
  corollary (with "not formalised").
* **W7 (Low).** PROOF.md still says "the Polymath wiki pages could not be fetched at the time".
  The parenthesis that follows updates this. Cite the *Lattice approach* page as well.
* **W8 (Low).** STATE_OF_THE_ART §3 says R1 "settles a question two Polymath participants left
  open". It was three (Bloom, Gowers, Fritz), and Gowers first.
* **Confirmed, no change needed.**
  * The quotation and date of Fritz's remark.
  * "the Polymath wiki … 'relationships' section gives no converse implication" (revision of
    27 Oct 2016).
  * "Fritz's question has no later answer on the FUNC4 page" (I read all comments after
    18 Mar 2016).
  * Gowers' phrase "a genuine strengthening", and Edgington's reduction of the geometric-mean
    condition.
  * The description of Wang's result as the min-type form; Wang's paper does not mention
    monotone weights.
  * The statement that formal-conjectures proves only small cases: it proves `univ_card_two`,
    `singleton_mem` and `sharpness`; the other variants carry `sorry`.
  * The disclaimers "not a proof of Frankl's conjecture" and "not peer reviewed" in the paper
    and READMEs are adequate. The only overclaim found is W1.

## 6. Limits of this review

* Not reached: Poonen 1992, Vaughan 2002–2004 and Morris 2006 (full texts), Harrafa 2026 (full
  text behind a bot wall), Google Scholar, Semantic Scholar (HTTP 429) and Lean Zulip.
* Several arXiv keyword queries failed with HTTP 429. Their ground is covered only by a local grep
  of 128 union-closed abstracts.
* The Polymath comments were scanned by keyword. I read in full the comments that matched and all
  FUNC4 comments after 18 Mar 2016, but not every comment of FUNC1–FUNC3.
* A search that finds nothing is not evidence of novelty. The verdicts above say only what was
  and was not found.
