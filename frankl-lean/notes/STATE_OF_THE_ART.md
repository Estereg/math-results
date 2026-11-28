# Frankl's union-closed sets conjecture: state of the art and assessment of R1–R4

Date: 2026-11-27. Literature search and assessment only; no new proofs. *Updated 2026-11-28 after the
literature audit [`../review-lit/REVIEW.md`](../review-lit/REVIEW.md): credits for R1 (Gowers, Bloom,
Fritz's fibre bundle), the earlier Isabelle proof of Poonen's theorem, and other Lean proofs of the
unweighted (3−√5)/2 theorem. The superseded sentences are marked in place.*

**Bottom line.** The conjecture is open. Nothing in R1–R4 moves the constant 1/2. R1 is a small, genuine
result for which no prior proof was found in the sources searched (it answers a question Gowers asked in
Polymath11 in January 2016), R2 is an easy
corollary of published theorems, R3 is a narrow conditional statement, and R4 is an untested-by-others
conjecture at least as hard as an open special case.

## How to read the source labels

* **[full]**: I read the relevant part of the full text (arXiv PDF converted to text, or the web page).
* **[abs]**: arXiv abstract and metadata only (from the arXiv API).
* **[snip]**: search-engine snippet only; not opened. Treat as a lead, not as evidence.
* **[local]**: a file of this campaign.
* **[memory]**: standard background I did not re-fetch in this session.

"Not found" always means "not found in this bounded search". The search was: two arXiv API listings
(all records matching "union-closed" or "Frankl's conjecture", newest first, back to 2020), about ten
web searches, and the full texts listed below.

Sources I could **not** access: Poonen's 1992 paper itself (the author's page has no link to it; the
publisher returned 403), MathOverflow (no relevant thread surfaced; question 228119 was mentioned in a
snippet and not opened), the Vučković–Živković paper, Zenodo records, ResearchGate and HAL items.
The local file `fable2/transitive2/poonen.txt` is a paper by J. Pfaltz that claims a proof, not
Poonen's paper (the campaign's own report already says so).

---

## 1. State of the art (November 2026)

### 1.1 Best proved constant

| Constant | Who | Status |
|---|---|---|
| 0.01 | Gilmer, arXiv:2211.09055 | Published line of work; first constant. [abs] |
| (3−√5)/2 ≈ 0.381966 | Alweiss–Huang–Sellke 2211.11731; Chase–Lovett 2211.11689; Sawin 2211.11504; Pebody 2211.13139 | Established. AHS is in Electron. J. Combin. 31(3) (2024) per a third-party log [snip]. Chase–Lovett and Sawin read [full]. |
| ≈ 0.3823455 | Sawin's dependent coupling, made explicit by Yu 2212.00658 (Entropy 25(5):767, 2023) and Cambie 2212.12500 | Established, computer-assisted. Cambie determines the exact optimum of Sawin's scheme, 0.382345533366…, so this scheme cannot do better. [full] |
| "> 0.3823455", unspecified | Liu 2306.08824, Theorem 6 | Proved analytically. [full] |
| ≈ 0.382709 | Liu 2306.08824, Theorem 13 | **Conditional** on two numerically checked hypotheses (a positive-semidefiniteness hypothesis and a conjectured global minimiser). Often quoted as "proved" (Lu–Raz 2405.10639, Wikipedia per [snip]); it was not. [full] |
| 0.382709087918735 (= Liu's value, now unconditional) and 0.3828852549667978 | Costa–Sadhu 2610.02295 (1 Oct 2026; first version on Zenodo 7 Sep 2026), Theorems 1.1 and 1.2 | **Unrefereed preprint, v1, computer-assisted** (interval verification in a supplement). [full, proofs not audited] |
| 0.38288525 (= 1531541/4000000) | Jiang 2609.08291 (8 Sep 2026), Theorem 1.1 | **Unrefereed preprint, v1, computer-assisted.** Not independent of Costa: it states that its auxiliary profile "is adapted from Costa [9]". Acknowledges GPT-6 Astra as an AI assistant. [full, proofs not audited] |

Calibrated statement: the best constant that is refereed and uncontested is ≈ 0.38234 (Yu, Cambie) with
Liu's unspecified improvement on top. The best *claimed* constant is ≈ 0.38288525, in two related
September–October 2026 preprints with no journal reference on arXiv. I found no later improvement and
no published objection to either. The campaign re-ran Jiang's program but did not audit its interval
arithmetic [local].

### 1.2 Barriers of the entropy method

* **Independent sampling caps at (3−√5)/2.** Chase–Lovett, Example 1.4: the family
  `{|x| = ψn + n^{2/3}} ∪ {|x| ≥ (1−ψ)n}` is (1−o(1))-approximately union-closed and every element has
  frequency ψ + o(1), ψ = (3−√5)/2. So any argument that survives an o(1) fraction of failures of union
  closure, which includes the i.i.d. entropy argument, cannot beat ψ. A proof of 1/2 must use exact
  closure. [full]
* **Sawin's coupling scheme caps at 0.3823455** (Cambie's exact answer to "Question 2 (Sawin)"). [full]
* **Liu's conditionally-i.i.d. protocols with pointwise product estimates cap at 0.3828852599667978**
  (Jiang, Proposition 4.1; Costa–Sadhu, Section 7). The current bound is within 5.1·10⁻⁹ of that
  ceiling. A broader product form is capped below 0.40036117 (Costa–Sadhu, Proposition 7.2). Both
  papers stress these are limits of the proof method, not of the truth. [full]
* **Not known to be capped:** general dependent couplings. Sawin's Question 9 (quoted in Section 4)
  asks for exactly this at 1/2 and is open. Gilmer's own conjectured route to 1/2 was refuted
  immediately (Ellis 2211.12401 [abs]; Sawin's paper, which says its Theorem gives a negative answer to
  a question of Gilmer [full]).
* Cambie's survey 2306.12351 concludes that because Sawin's improvement "turned out to be tinier than
  expected … it seems that the focus should go towards essential new ideas". [full]

### 1.3 Other directions

* **Small ground set:** true for |U| ≤ 12 (Vučković–Živković 2017). Still the record: the Polymath
  wiki, the Bruhn–Schaudt survey, Aaronson–Ellis–Leader, and DeepMind's formal-conjectures file all
  give 12 [full for those four]; a search for a 13-element verification found none. The 2017 authors
  call 13 "probably a difficult task" [snip].
* **Small families:** true for |F| ≤ 50, from the 12-element case and the Lo Faro / Roberts–Simpson
  lemma that a counterexample with minimal ground set size m has at least 4m − 1 members
  (Bruhn–Schaudt, Lemma 18 and Corollary 19). [local full]
* **Large families:** |F| ≥ (2/3)·2^n (Balla–Bollobás–Eccles); |F| ≥ (1/2 − c)·2^n for a small absolute
  c (Karpas). [full, as cited in Aaronson–Ellis–Leader]
* **Small members:** true if the family has a member of size 1 or 2 (Sarvate–Renaud); false as a
  local statement for size 3. Ellis–Ivan–Leader 2201.11484: the smallest set can consist of elements
  of frequency (1+o(1))·log k / 2k, so "look inside the smallest set" fails [full, via Cambie's survey].
* **Average set size:** Reimer: average size ≥ ½·log₂|F|. Averaging cannot prove the conjecture in
  general (there are families with average frequency below half). [local full, survey]
* **Lattice form:** true for lower semimodular lattices (Reinhold), distributive and geometric
  lattices (Poonen), subgroup lattices of finite groups (arXiv:1606.00011 [snip]). Minimal
  counterexample conditions: Bouchard 2503.00277 (Le Matematiche 2026) [abs]. Height of the inclusion
  poset: Tian 2608.25147 proves the empty-set-free form for height ≤ 4 and gives a structure theory for
  height 5, explicitly claiming no height-5 theorem (unrefereed preprint) [full, parts].
* **FC-families (local configurations):** Poonen's characterisation; Morris; Vaughan;
  Marić–Živković–Vučković (Isabelle-verified); Pulaj (cutting planes, 1702.05947 [snip]);
  Pulaj–Wood 2301.01331 (answers a question of Vaughan on symmetric weights and a question of
  Ellis–Ivan–Leader; generalises Poonen's theorem to some Non-FC families) [full, parts].
* **Transitive families:** Aaronson–Ellis–Leader 2010.08795: for a finite abelian group G and R ⊆ G,
  the family of all unions of translates of R has average size ≥ |G|/2. One generator set, abelian
  group only. [full] Nived J M 2411.06588 extends to some further cyclic-shift families [abs].
  A snippet of a 2026 item says the conjecture "is open for all frequency-regular and all
  automorphism-transitive families" [snip]. I found no proof of the general transitive case.
* **Variants settled recently:** Das–Wu 2412.03862 prove Nagel's conjecture on the k-th most frequent
  element for k ≥ 2 [abs]. Wang 2609.25101 disproves the *min-type* weighted conjecture for every
  constant [full, intro].

### 1.4 Claimed full proofs or disproofs, 2023–2026

None is accepted. Every 2026 specialist paper read here (Tian, Jiang, Costa–Sadhu, Wang,
Koutsoukou-Argyraki–Paulson) describes the conjecture as open.

| Claim | Status |
|---|---|
| Scandone, arXiv:2302.03484, "A proof of the union-closed sets conjecture" | **Withdrawn in effect**: the author's arXiv comment reads "There is a mistake in the proof of Proposition 1.2". [abs] |
| Demontis, arXiv:2405.03731, "The union-closed set conjecture is true" (May 2024) | Unverified; v1 only, no journal reference, not cited as a proof by anyone I read. [abs] |
| Pfaltz, "Union-Closed Systems of Sets and the Frankl Conjecture" | Claims a proof; unverified; I do not know its date or venue. [local] |
| Agama, arXiv:1711.02665 (revised into 2026) | Unverified, repeatedly revised. [snip] |
| ResearchGate/HAL items of 2026 (an "algorithmic proof", a "semantic closure proof" described as AI-assisted, one more) | Unverified; one of them reportedly proves only the dismantlable-lattice case. [snip] |
| Disproofs | None found. |

### 1.5 Formal verification and AI-assisted work

* **DeepMind formal-conjectures**, `FormalConjectures/Wikipedia/UnionClosed.lean`: states the
  conjecture as `category research open` with `sorry`, plus solved variants (Yu's 0.38234, |U| ≤ 12)
  stated without proof. [full] An issue and a pull request about a mis-stated tightness lemma exist
  [snip]. This is a statement repository, not a proof effort.
* **Isabelle:** AFP entry "Transitive Union-Closed Families" (Jan 2025) and the paper
  Koutsoukou-Argyraki–Paulson 2609.20876 formalise the Aaronson–Ellis–Leader theorem [full, parts].
  Earlier Isabelle work verifies FC-families and small cases (Marić–Živković–Vučković; arXiv:1902.08765
  [snip]). *(2026-11-28: arXiv:1902.08765, by Marić, Vučković and Živković, formalises both certificate
  directions of Poonen's theorem in Isabelle/HOL, their Theorems 1 and 2 [full]. The campaign's
  `FranklPoonen` is a Lean formalisation that comes after it.)*
* **Lean:** Ho 2601.19327 (generalised Boppana inequality, formalised) [abs]; Hachimori–Kashiwabara
  2504.13454 (average rarity of ideal families) [abs]; a "ceiling" formalisation that assumes Gilmer's
  reduction as a hypothesis [local, from the earlier prior-art search]. ~~I found no formalisation of
  the family-level (3−√5)/2 theorem other than this campaign's.~~ *Superseded 2026-11-28:* other Lean
  proofs exist. The open-math-agents registry (github.com/lefttosolve2/open-math-agents, `proofs/`)
  merged a proof of formal-conjectures' `Constant6a.c6a_lower_bound_first`, `(3−√5)/2 ≤ C6a`, on
  2026-11-27 (PR #2846, 05:23 UTC), and proofs of larger constants up to `0.38273 ≤ C6a` (PR #2871,
  17:05 UTC). nuki019/union-closed-03830 (created 2026-11-26) claims Lean proofs of 0.38288525 and
  0.3830. All of these are unweighted. In the sources searched, no formalisation of a weighted bound
  other than this campaign's was found.
* **AI-assisted mathematics:** Jiang's preprint (Axiom Math; GPT-6 Astra acknowledged) [full];
  Costa–Sadhu disclose ChatGPT use [snip]; a public GitHub research log (wustep/maths) reports an
  AI-driven attempt that reached 0.38285 numerically in August 2026 and says plainly it is not a
  theorem [full, first part]. No Polymath-style revival, and nothing from FunSearch / AlphaEvolve /
  AlphaProof, was found.

---

## 2. Is R1–R4 already in the literature?

### R1. Frankl ⇔ weighted FUNC ⇔ hereditary form HW

**Verdict: not found in this bounded search; the hard direction was explicitly open in 2016 and I found
no later answer.** Parts of it are known:

* *Known:* the statement of weighted FUNC, its reduction to monotone weights, the LP formulation, and
  the decomposition of monotone weights into up-set indicators (Gowers FUNC3/FUNC4 and comments, 2016)
  [local, read by the campaign]. HW is the LP dual of that, so the equivalence weighted FUNC ⇔ HW
  "follows easily from known material".
* *Known:* the power-of-two case of FUNC ⇒ weighted FUNC (Fritz, 18 March 2016, from Poonen's strong
  form) [local]. *(2026-11-28: the proof is on the wiki page* Lattice approach*, section "From strong
  FUNC to weighted FUNC", last edited 21 March 2016 [full]. It uses Fritz's "fibre bundle"
  construction (FUNC1 #comment-154199, 5 Feb 2016; FUNC2, 8 Feb 2016), which is the cube extension of
  R1's Lemma 1. What R1 adds is the normalisation min g = 0, which lets plain FUNC replace strong FUNC.
  k-fold products are also from Polymath11.)*
* *Known (added 2026-11-28):* the question itself. Gowers asked it on 26 January 2016
  (#comment-153830 on "Frankl's union-closed conjecture — a possible Polymath project?"), in reply to
  T. Bloom's failed proof of the same implication (#comment-153807, 25 January 2016). Fritz's remark of
  18 March 2016 (FUNC4 #comment-155439) is a later restatement [full].
* *New in this session:* the **Polymath wiki page** (archived copy, last modified 27 October 2016)
  [full]. It lists "Weighted FUNC" under "Conjectures that imply FUNC" and records only "uniform
  weighted FUNC implies weighted FUNC". No converse. It also lists a "fibre bundle construction" among
  general constructions (link not followed). This closes the gap the campaign notes left open ("wiki
  could not be fetched") and is consistent with the question being open when the project stopped.
* *Not the same thing:* Poonen's Theorem (as stated in Bruhn–Schaudt, Theorem 16 [local full]) puts
  real weights c₁…c_k ≥ 0 on **elements** and characterises FC-families; it says nothing about weights
  on **sets**. Marigo–Schipani's "weight function" reformulations are also weights on elements
  (a map into the simplex Δ_n) [full, parts]. Zargar 2305.19338 and Gendler 2504.13347 treat *product*
  measures on the cube and prove special cases, not an equivalence [abs]. Wang 2609.25101 treats the
  min-type condition and does not mention monotone weights [full, intro].
* I could not read Poonen 1992 directly, so "Poonen has no set-weighted reformulation" rests on the
  survey and on secondary descriptions.

The up-set / hereditary form as a standalone statement: not found.

### R2. Monotone-weighted bound with constant (3−√5)/2, in Lean

**Verdict: follows easily from known results; not found written down. The Lean formalisation of the
weighted form: none other found in the sources searched.** *(2026-11-28: the earlier wording "appears to
be new" covered the unweighted theorem too, which open-math-agents also proved in Lean; see §1.5.)* Sawin's Theorem 2 is stated for an arbitrary distribution, and the step from it to the
union-closed bound is "the union is supported on F, and uniform maximises entropy". Replacing the
uniform law by a monotone weight needs one extra line (Gibbs' inequality). Sawin's Question 9 is
already phrased for arbitrary measures, which shows specialists think in those terms. The honest
description is "one-line corollary, likely folklore". The value of R2 is the kernel-checked proof of
the (unweighted) (3−√5)/2 theorem, which I did not find formalised elsewhere. *(Superseded 2026-11-28:
open-math-agents PR #2846 is another Lean proof of it, merged on 2026-11-27.)*

### R3. Theorem B (optimal weighted constant = optimal unweighted constant if the infimum is attained)

**Verdict: not found; and of little independent content.** If Frankl is true, the infimum 1/2 is
attained by {∅, {1}} and the conclusion is already R1. So Theorem B says something beyond R1 only in
the world where Frankl is false *and* the infimum is attained. Nobody appears to have asked the
question.

### R4. Conjecture PM for transitive families (a bijection φ with S ∪ φ(S) = ground set)

**Verdict: not found.** The nearest published statement is the Aaronson–Ellis–Leader bijection
f(S) = −(G ∖ Int_R(S)), which satisfies |S| + |f(S)| ≥ |G|, a cardinality inequality and not
S ∪ f(S) = G, and only for one generator set in an abelian group. A search for lattice permutations
with x ∨ φ(x) = 1 returned nothing relevant. Since PM implies Frankl for all transitive families,
which is open, PM is a conjecture and not a result.

---

## 3. Assessment

* **None of R1–R4 is progress on the constant 1/2**, and none gives a new special case of the
  conjecture.
* **R1 is the only item that others have not made, as far as this search shows.** It settles a
  question three Polymath participants left open (Gowers first, on 26 January 2016, after Bloom's
  attempt; then Fritz, on 18 March 2016), with a machine-checked proof. No prior proof was found in the
  sources searched. Its significance is
  modest: it is an equivalence between two open statements, the proof is a tensor-power argument, and
  the question drew little attention after 2016. Fair size: a short note. Two real uses: (i) with
  Wang's theorem it gives a clean dichotomy (monotone weights: equivalent to Frankl; min-type weights:
  false for every constant); (ii) it shows weighted FUNC is *not* a strictly stronger induction
  hypothesis, which was Gowers's hope for it, so that route offers no extra leverage.
* **R2 is a formalisation result, not a mathematical one.** The weighted extension is a remark. The
  Lean proof of the (3−√5)/2 theorem has value as verification infrastructure, especially now that the
  two newest bounds are unrefereed and computer-assisted.
* **R3 is negligible** for the reason given above.
* **R4 is a conjecture supported by computation.** It is at least as hard as the open transitive case.
  The campaign's own notes record that earlier strengthenings survived all n ≤ 5 tests and died at
  n = 9, so the evidence should be weighted accordingly.
* **Caveat on novelty.** The R1 priority check covers the Polymath11 posts, the wiki, the 2022–2026
  arXiv record and a handful of searches. It does not cover MathOverflow, unpublished notes, or
  Poonen's original text. Before any public claim, ask Fritz or Gowers directly. *(Note added 2026-11-28: this
  has not been done. The repository and the paper now state only that no prior proof of FC ⇒ weighted
  FUNC was found in the sources searched. The literature audit of 2026-11-28 added MathOverflow, HAL,
  Zenodo, zbMATH, OpenAlex and GitHub to the search; Poonen 1992, Vaughan and Morris were still not
  read.)*

---

## 4. Routes beyond the barrier, and attackable sub-problems

There is no consensus route. The published evidence is negative about incremental entropy work
(Section 1.2) and says a proof of 1/2 must use exact union closure. The live ideas are: dependent
"global" couplings (Sawin's Question 9; Jiang's Section 10), local configurations and exhaustive
case work (FC-families), and structured special classes (transitive families, bounded height,
lattice classes). None is close to the full conjecture.

Sub-problems that are open as far as I found, smaller than the conjecture, and would count as progress:

1. **Sawin's Question 9** (arXiv:2211.11504, end of paper [full]): "For any probability measure µ on
   subsets of [n], with nonzero entropy, such that µ({A ⊆ [n] | i ∈ A}) < 1/2 for all i ∈ [n], do there
   exist random variables A, B, identically distributed with measure µ but not necessarily
   independent, such that H(A ∪ B) > H(A)?" A positive answer implies Frankl. A *negative* answer on a
   measure not supported on a union-closed family would close the last uncapped entropy route.
   (a) Desktop: yes for the refutation side. For fixed µ, maximising H(A ∪ B) over couplings is a
   concave maximisation over a transport polytope; searching over µ on n ≤ 5 is feasible in 16 GB.
   (b) Formal: a found counterexample is a finite certificate, easy to check.
2. **Break the pointwise ceiling.** Prove any universal constant above C* = 0.3828852599667978
   (Jiang, Proposition 4.1 and Section 10.7; Costa–Sadhu, Section 7 [full]). Jiang's stated open point:
   whether the entropy gain of the global coupling "can remain comparable to ln N in families whose
   maximum frequency is small". (a) Desktop: numerical exploration of global couplings on small
   families, yes. (b) Formal: a more realistic target is to **kernel-check Costa–Sadhu Theorem 1.1 or
   Yu–Cambie's 0.38234** on top of the existing Lean chain. That is verification of unrefereed
   computer-assisted claims, useful, but not progress on the conjecture.
3. **Transitive families beyond one abelian generator.** Aaronson–Ellis–Leader, Theorem 2 [full]:
   "Let (G, +) be a finite Abelian group, and let R ⊂ G with R ≠ ∅. Let F = {A + R : A ⊂ G} … Then the
   average size of a set in F is at least |G|/2." Open as far as I found: the same statement for
   non-abelian G (the published bijection maps unions of left translates to unions of right
   translates), and for families generated by the translates of two or more sets. (a) Desktop: exact
   enumeration is what the campaign already does. (b) Formal: the abelian case is already in Isabelle,
   so an extension has a template.
4. **Height five.** Tian 2608.25147 [full, parts]: Frankl for empty-set-free union-closed families
   whose inclusion poset has height 5 is open; the paper isolates "Problem 6.4 (Critical projection
   transfer): prove that every 5-minimal counterexample has a critical element p such that
   c_p − 2j_p(z) ≤ 2δ_z for every z ≠ p", and reduces the case to explicit three- and four-cover
   configurations. Unrefereed, so check the reduction first. (a) Desktop: plausible for the finite
   configurations. (b) Formal: suitable, the objects are small.
5. **Exact FC thresholds, and the 13-element case.** Pulaj–Wood 2301.01331, Conjecture 1 [full]: "For
   fixed n > k ≥ 3, if [S_m] is an FC-family for some positive integer m and has universe size n, then
   FC(k, n) ≤ m"; they also state that their lower bounds for FC(k, 10) are not verified to be tight.
   Settling those values is a finite SAT/IP problem. The 13-element case of the full conjecture is
   also open, but the 2017 authors rate it hard and I would not expect it to fit a 16 GB desktop
   without new reductions. (b) Formal: FC-family certificates are LP certificates and have been
   verified in Isabelle before.

Not recommended as sub-problems: the Cui–Hu two-abundant-elements conjecture (it implies Frankl, so it
is not smaller); further weighted or hereditary reformulations (R1 shows they carry no extra
strength).

---

## Sources

Full text read (at least the cited part):
* Sawin, https://arxiv.org/abs/2211.11504
* Chase–Lovett, https://arxiv.org/abs/2211.11689
* Cambie, https://arxiv.org/abs/2212.12500 and survey https://arxiv.org/abs/2306.12351
* Liu, https://arxiv.org/abs/2306.08824
* Jiang, https://arxiv.org/abs/2609.08291
* Costa–Sadhu, https://arxiv.org/abs/2610.02295
* Wang, https://arxiv.org/abs/2609.25101
* Tian, https://arxiv.org/abs/2608.25147
* Aaronson–Ellis–Leader, https://arxiv.org/abs/2010.08795
* Koutsoukou-Argyraki–Paulson, https://arxiv.org/abs/2609.20876
* Pulaj–Wood, https://arxiv.org/abs/2301.01331
* Polymath wiki, archived: https://web.archive.org/web/2020/http://michaelnielsen.org/polymath1/index.php?title=Frankl%27s_union-closed_conjecture
* formal-conjectures: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/UnionClosed.lean
* Marigo–Schipani: https://www.math.uzh.ch/aa/fileadmin/user/dschip/publikation/FranklConjRevised2.pdf
* Third-party log: https://github.com/wustep/maths/blob/main/problems/union-closed/RESEARCH.md
* Bruhn–Schaudt survey, https://arxiv.org/abs/1309.3297 (local copy)
* Gowers FUNC1–FUNC4 (read earlier by the campaign): https://gowers.wordpress.com/2016/02/22/func4-further-variants/

Abstract only: arXiv 2211.09055, 2211.11731, 2211.12401, 2212.00658, 2302.03484, 2305.19338,
2405.03731, 2405.10639, 2411.06588, 2412.03862, 2503.00277, 2504.13347, 2504.13454, 2601.19327,
2610.02833.

Snippet only: arXiv 1606.00011, 1702.05947, 1711.02665, 1902.08765; Vučković–Živković 2017; the
ResearchGate and HAL proof claims; formal-conjectures issue 5001 and PR 5839.
