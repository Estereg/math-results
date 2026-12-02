# Literature, credit and contacts audit: Graffiti.pc / WOWII Conjecture 343

Referee: Claude Opus 5.5 (Anthropic), fresh context, acting as an independent literature referee under
`lit_common.md`. Date: 2026-11-28 (UTC). I did not commit, push or contact anyone. No user data was sent to
external services; every query used only mathematical terms, catalogue numbers, or the names of third-party
authors and repositories.

Material read: `paper/graffiti343.tex` (all 571 lines), `README.md`, `CITATION.cff`, `zenodo.json`,
`review/README.md`, the literature sections of `review/astra/REVIEW.md`, `review/astra/CROSS_REVIEW.md`,
`review/opus-referee/REVIEW.md` and `review/astra/sources.{py,log}`, and the headers of
`lean/Graffiti343/{Domination,Components}.lean`.

Every query is listed in [`queries.log`](queries.log) (163 lines). Raw responses are in `dl-api/`, `dl-web/`,
`dl-pdf/`, `dl-lev/` and `dl-geb/`. Scripts are in `scripts/`.

## Summary

| # | Severity | Finding |
|---|---|---|
| C1 | **High (credit)** | levzzz5154's public file also contains **Lemma 3.2 (`lem:s2`)**, as `two_support_ends`, with the same disjunction and the same proof idea. It also contains **the first inequality of Corollary C / Theorem 1.1**, as `half_order_component_bound`. The paper credits levzzz5154 only for the support bound, and line 107 implies that Lemma s2 and the deduction of Theorem B are ours. `Components.lean` has no attribution. |
| C2 | Medium (credit) | Lemma 2.2 (Fact 1, A(G) ≥ ⌊n/2⌋) is due to **Pepper (2004 thesis)**. It is Observation 1.3 in Larson–Pepper, EJC 18 (2011) #P180. The paper attributes it to PJL 2021, Thm 3.1, and PJL themselves say that Pepper obtained the bound first. |
| C3 | Medium (missing citation) | **Henning–Yeo 2007** is the δ ≥ 2 analogue of Theorem B: 2γt ≤ n + p₀ + p₁ + p₃, where pᵢ counts certain components of ⟨D₂⟩. The paper mentions it only as "does not apply to trees". A referee will expect the analogy to be stated, together with **Lam–Wei 2007**, which HY07 generalizes. |
| C4 | Medium (missing citation) | **Krzywkowski 2015** (Bull. Iranian Math. Soc. 41, 1339–1344) characterizes the trees with γt = (n+s)/2. It is the natural reference next to "the support bound strengthens Chellali–Haynes". |
| C5 | Low | DLPW10 **Theorem 1**, 2γt ≤ n + \|S*\| − (ℓ − s) for non-stars, is not discussed. It is incomparable with the support bound; examples are below. |
| C6 | Low | Bibliography completions: pages of DLPW10, issue and DOI of DHH, DOIs of Faj and Graffiti.pc, and the journal version of PJL. |
| C7 | Low (review files) | `review/astra/REVIEW.md` gives a T&F DOI for Chellali–Haynes 2004 that **does not exist**. Do not copy it into the paper. |
| S1 | Info | WOWII 343 is still `open` in the live catalogue (fetched 2026-11-28). Neither formal-conjectures nor Palomar has an entry, issue or PR for 343. The only other public proof found is levzzz5154's. |

**Recommendation on contacts:** send to Prof. DeLaViña as planned. Also send levzzz5154 a short courtesy note
through a GitHub issue on `open-problems-lean`, after C1 is fixed. Do **not** message the formal-conjectures
maintainers. If anyone files an intake issue there, it should credit levzzz5154's proof first (see §4).

## 1. Prior-art table

"levzzz" means `levzzz5154/open-problems-lean`, commit `5fac952e5e` (2026-11-27 14:24:54 UTC). I read its files
`Graffiti343.lean` and `Graffiti/DegreeTwoEnds.lean` at that commit (`dl-lev/`).

| Our result | Closest prior or parallel work | Relation |
|---|---|---|
| Conjecture 343 (with and without D₂ ≠ ∅) | levzzz `Graffiti.graffiti343`, without D₂ ≠ ∅ | **Same result, machine-checked, public.** Already credited. |
| Thm 1.1 / Cor. C, first inequality γt ≤ ⌊n/2⌋ + ⌈c₂/2⌉ | levzzz `half_order_component_bound`: `γt ≤ n/2 + (c₂+1)/2` (natural division), for all trees with n > 2 | **Same statement.** Not credited (C1). Our induction route had it earlier in `ca64beb`, through Theorem B. |
| Support bound 2γt ≤ n + s₂ | levzzz `degree_two_support_budget` | **Same statement.** Credited. Our proof follows that route; the depth-mod-4 colouring is theirs. |
| Lemma s2: s₂ ≤ c₂, or (path, s₂ ≤ 2, c₂ = 1) | levzzz `two_support_ends`: `s₂ ≤ c₂ ∨ (c₂ = 1 ∧ s₂ ≤ 2)`; its docstring reads "Distinct support ends in one degree-two component saturate a path from leaf to leaf" | **Same statement and the same proof idea.** Not credited (C1). `Components.lean` first appears in `500894b`, at 2026-11-28 02:15 UTC, after levzzz's commit. `ca64beb:graffiti-343/REPORT.md` contains no s₂ lemma (I grepped it). |
| Theorem B (2γt ≤ n + c₂ except P₄ₖ₊₂) | levzzz's two lemmas give 2γt ≤ n + c₂ + [T is a path] at once. The classical γt(Pₙ) (Henning–Yeo book Obs. 2.9, via Alikhani–Fatehi–Mynhardt 2019 Obs. 3.1) narrows the exception to P₄ₖ₊₂. Henning–Yeo 2007 is the analogue for connected graphs with δ ≥ 2 and Δ ≥ 3. | The exact statement is **not** found anywhere. It is **implied by levzzz's public lemmas plus a classical value**. The longest-path induction (Appendix A) has no prior art in the sources searched. |
| Exact A(T̄) for trees | Porto–Jaume–Lartigue 2021 (Nordhaus–Gaddum bounds for A(G) + A(Ḡ) and their extremal graphs); Pepper 2009; Larson–Pepper 2011 | No prior art found. PJL give general bounds and extremal graphs, not a formula for trees. |
| A(T̄) ≤ A(T) | none | No prior art found. It is an immediate consequence of the formula. |
| Fact 1: A(G) ≥ ⌊n/2⌋ | **Pepper 2004** (thesis); Larson–Pepper 2011, Obs. 1.3; PJL 2021, Thm 3.1 | Known. Attribution fix needed (C2). |
| Sharpness (Prop. 5.1: P₄ₖ₊₂, P₂ₘ₊₁, the ceiling, the equality criterion (d)) | classical γt(Pₙ) | Routine consequences. No prior statement found. |
| Neighbouring catalogue work | DLPW10 Thm 4 = WOWII 332, γt ≤ (n + \|S*\|)/2; vjdad4m/maths 342 and 344 (25 Nov 2026); Gebendorfer 2026 on WOWII 365, γt ≥ iso(⟨S⟩) + ⌊e(D₂)/3⌋ + 1 (a **lower** bound) | No overlap with 343. I checked the Gebendorfer PDF (`dl-geb/`): it is a lower bound only. |

### Is "2γt(T) ≤ n + s₂" or "γt ≤ (n + s₂)/2" known in the published literature?

I found no published source. Sources and results:

- **zbMATH.** `"total domination" & tree & "support vertices"` gave 18 hits and `"total domination" & tree & "degree two"` gave 3; I checked every title. `ti:"total domination" & ti:tree` gave 14.
- **OpenAlex full text** for `"support vertices of degree two" "total domination"` gave 5 hits:
  - the Gebendorfer 365 preprint;
  - Hosseini Moghaddam–Mojdeh–Samadi–Volkmann, DMGT 2016, an upper bound n − 2(s − s′) on the **signed** total domination number, with s′ = number of degree-2 supports. It uses the same parameter, but it is not γt.
  - semitotal and disjunctive domination papers, which do not bound γt.
- **OpenAlex full text** for `"support vertices of degree 2" "total domination"` gave 5 hits, none relevant.
- **Citers of Chellali–Haynes 2004** (25), of DLPW10 (5) and of HY07 (25): no paper bounds γt by s₂.

Krzywkowski 2015 characterizes equality in γt ≤ (n+s)/2 by three attachment operations. By the support bound,
every tree in that family has s = s₂. I generated the family under a literal reading of the operations for n ≤ 16
(`scripts/krzy_family.py`): 24 trees, all with γt = (n+s)/2 and s = s₂. No conflict.

**Not accessible:**
- the full text of Chellali–Haynes 2004 (AKCE);
- Henning–Yeo, *Total Domination in Graphs*, ch. 4 "Total Domination in Trees", pp. 31–38 (Springer returned a JS challenge);
- Henning's 2009 survey in DM 309 (ScienceDirect returned 403).

The bound could appear in any of these. The verdict for the published literature is therefore "no prior art found
in the sources searched", not "new".

### Annihilation number of a complement; Nordhaus–Gaddum

- arXiv `abs:"annihilation number"`: all 15 hits; no abstract mentions complements or Nordhaus–Gaddum.
- zbMATH `ti:annihilation & ti:number`: 24 hits; `ab:"annihilation number"`: 29 hits.
- OpenAlex full text `"annihilation number"`: 127 hits; I read all titles.
- OpenAlex full text `"annihilation number of the complement"`: **0** hits.
- OpenAlex `"annihilation number" Nordhaus-Gaddum`: 3 hits; the only relevant one is PJL.
- Pepper 2009 (WSEAS, read): introduces a(G); no complement result.
- Larson–Pepper 2011 (read): Obs. 1.3 gives a ≥ ⌊n/2⌋ and Lemma 1.4 gives monotonicity.
- PJL chapter (read): Thm 3.1 gives ⌊n/2⌋ ≤ a ≤ n. Thm 3.2 gives Nordhaus–Gaddum bounds with extremal graphs; for odd n these are G or Ḡ empty, or a star plus isolates. PJL omit their proofs. The formula images in Thms 3.1 and 3.2 did not survive text extraction, so I could not read the exact NG expressions. Nothing in the text gives A(T̄) for trees.
- Pepper's 2004 thesis itself was not accessible.

### WOWII 343 status and the formal record (2026-11-28)

- **UHD live JSON:** entry 343 has status `open`; its comment field holds only "Feb. 18, 2009". No contact address is on the WOWII index page.
- **formal-conjectures:**
  - `FormalConjectures/WrittenOnTheWallII/` has no `GraphConjecture343.lean`; its 65 Lean files (including `Test.lean` and `160.lean`) have no number in 330–399 except 372.
  - PR and issue searches for 343 / Graffiti / WOWII / WrittenOnTheWallII (305 items, saved in `dl-api/fc_wowii_prs.txt`) found nothing on 343, 342 or 344.
  - levzzz5154 has no PR or issue there.
  - The public transcription `Kuberwastaken/c5-k4` keeps `A( bar(T) )` and records `in_formal_conjectures: false`.
- **Palomar registry:** API searches `Graffiti`, `Written Wall`, `total domination`, `annihilation` and `Graffiti 343` found no 343 entry. Neither levzzz5154/open-problems-lean nor Estereg/math-results is registered.
- **GitHub code search** (`graffiti343`, `degreeTwoComponents`, `GraphConjecture343`, `conjecture343`, `wowii343`, `graffiti-343`) found only levzzz5154 and our repository. Commit search for `"Graffiti.pc" 343` found only our `ca64beb`. vjdad4m/maths has `graffiti-342` and `graffiti-344` but no 343.
- **Zenodo:** I listed all records matching `"Written on the Wall"` (29), `WOWII` (10) and `"Graffiti.pc"` (31), and the creator Gebendorfer (75 most recent). None concerns 343. The nearest are 380 (Huang), 361 and 365 (Gebendorfer), and 256 (Newton).
- **MathOverflow and Math.SE:** nothing relevant.
- **Not searched:** Google Scholar (refused automated queries in the earlier session; I did not retry). Semantic Scholar returned HTTP 429; ResearchGate returned 403. Private repositories cannot be searched.

## 2. Credit and bibliography findings

### C1 (High): levzzz5154 also proved Lemma s2 and the first inequality of Corollary C

`DegreeTwoEnds.lean` states:

```
theorem two_support_ends (ht : T.IsTree) (_hn : 2 < Fintype.card V) :
    (supportVertices T ∩ degreeClass T 2).card ≤ degreeTwoComponents T ∨
    (degreeTwoComponents T = 1 ∧ (supportVertices T ∩ degreeClass T 2).card ≤ 2)
```

`Graffiti343.lean` states:

```
theorem half_order_component_bound (ht : T.IsTree) (hn : 2 < Fintype.card V) :
    totalDominationNumber T ≤ Fintype.card V / 2 + (degreeTwoComponents T + 1) / 2
```

The first is our Lemma `lem:s2`. Our Lean `card_supports_degTwo_le` is the same disjunction, and the paper's
"closed under adjacency, hence the whole tree" is levzzz's "saturate a path from leaf to leaf; by connectedness no
vertex can lie outside". The second is the first inequality of Corollary C and of Theorem 1.1.

What the paper says about this:
- Line 107: "It proves the support bound 2γt ≤ n + s₂ in full … Together with Lemma s2 and the known value of γt(Pₙ) this already implies Theorem B; this is our deduction, not a statement made there." The deduction of Theorem B is indeed not stated by levzzz. But Lemma s2 and the path-free form of the conclusion **are** there, so the sentence misattributes Lemma s2.
- Line 207: "The argument of this section is, in substance, that of levzzz5154". This sentence covers §3, which includes Lemma s2, so §3 is partly credited. Lines 107, 109, 247 and the README still describe only the support bound as theirs.
- `lean/Graffiti343/Components.lean` has no attribution. `Domination.lean` does have one.

**Fix:**
- In §1.4, add after the `degree_two_support_budget` sentence: "It also proves the disjunction s₂ ≤ c₂ or (c₂ = 1 and s₂ ≤ 2) (lemma `two_support_ends`, our Lemma s2) and the bound γt ≤ ⌊n/2⌋ + ⌊(c₂+1)/2⌋ (lemma `half_order_component_bound`, the first inequality of Corollary C). With the classical value of γt(Pₙ) these give Theorem B; that last step is ours."
- After Lemma s2, cite levzzz explicitly, and say that our Lean `card_supports_degTwo_le` was written after reading `two_support_ends`, if that is what happened. The commit times suggest so; the author should confirm.
- Add the same attribution to the `Components.lean` docstring and to the README "Priority" bullet: "including the support bound, the lemma s₂ ≤ c₂ (or the path case) and γt ≤ ⌊n/2⌋ + ⌈c₂/2⌉".

The longest-path induction (Appendix A) and its Lean version remain separate work. They are in `ca64beb`, 9.7 h
before levzzz's commit, and the paper's account of them is accurate.

### C2 (Medium): Fact 1 is Pepper's

- Larson–Pepper, EJC 18 (2011) #P180, Observation 1.3, reads: "(Pepper [12]) For any graph G, a(G) ≥ ⌊n(G)/2⌋", where [12] is R. Pepper, *Binding Independence*, Ph.D. dissertation, University of Houston, 2004.
- PJL's conclusion section reads: "a cota inferior apresentada no Teorema 3.1 já foi obtida por R. Pepper (2004)".

**Fix:** "Lemma 2.2 is due to Pepper [Pepper04]; see [LP11, Observation 1.3]. A second proof is [PJL, Theorem 3.1], where it is shown to be attained by regular graphs." Add:
- R. Pepper, *Binding Independence*, Ph.D. dissertation, University of Houston, 2004;
- C. E. Larson and R. Pepper, Graphs with equal independence and annihilation numbers, *Electron. J. Combin.* **18**(1) (2011), #P180, doi:10.37236/667 (zbMATH 1238.05198).

### C3 (Medium): state the Henning–Yeo analogy and cite Lam–Wei

HY07 (EJC 14 (2007) #R65; abstract read): for G connected with δ ≥ 2 and Δ ≥ 3, let L be the vertices of
degree ≥ 3. Then each component of G − L, that is, each component of ⟨D₂⟩, is a path, and
γt ≤ (n + p₀ + p₁ + p₃)/2, where the pᵢ count components of certain residues mod 4 with conditions on their
attachments. In particular 2γt ≤ n + c(⟨D₂⟩).

Theorem B is exactly the tree analogue of this: the same parameter, and an exceptional family governed by
residues mod 4. The current text (line 113, "bound γt for graphs with minimum degree at least two in terms of paths
of degree-2 vertices. That bound does not apply to trees") is correct but undersells the relationship. It also
omits the hypothesis Δ ≥ 3.

**Fix:** "Henning and Yeo [HY07] proved, for connected graphs with δ ≥ 2 and Δ ≥ 3, that 2γt ≤ n + p₀ + p₁ + p₃, where the pᵢ count certain components of ⟨D₂⟩; in particular 2γt ≤ n + c(⟨D₂⟩). This generalizes Lam and Wei [LW07]. Theorem B is an analogue for trees, where δ = 1; it does not follow from [HY07]." Add P. C. B. Lam and B. Wei, On the total domination number of graphs, *Utilitas Math.* **72** (2007), 223–240. I took this reference from HY07's bibliography and did not access Lam–Wei itself; mark it as such if cited.

### C4 (Medium): cite Krzywkowski 2015 next to Chellali–Haynes

M. Krzywkowski, On trees attaining an upper bound on the total domination number, *Bull. Iranian Math. Soc.*
**41** (2015), no. 6, 1339–1344 (zbMATH 1373.05143; PDF read from bims.iranjournals.ir). It characterizes the trees
with γt = (n+s)/2.

It also states the Chellali–Haynes theorem "for every tree T of order n ≥ 3 with s support vertices". That
supports the paper's "n ≥ 3", contrary to opus-referee F10, and gives a second secondary source for the CH
statement.

Suggested remark after Remark 3.2: "By Theorem 3.1, every tree with γt = (n+s)/2 (characterized in [Krz15]) has all its support vertices of degree 2."

### C5 (Low): DLPW10 Theorem 1

DLPW10 Thm 1, for non-star trees: γt ≤ (n + |S*|)/2 − (ℓ − s)/2. It is incomparable with the support bound. I
checked all 93 trees with 3 ≤ n ≤ 9 (`scripts/compare_dlpw.py`, `compare_dlpw_n9.log`):
- Thm 1 is the stronger bound on 61 of them, e.g. P₄: 4 against n + s₂ = 6;
- the support bound is the stronger on 3, e.g. the spider with legs 1, 3, 3 (n = 8): n + s₂ = 10 against 11.

The paper compares the parameters s₂, c₂, s and |S*| (line 113) but not this bound. Add one sentence.

Side observation, not a literature claim: on the same 93 trees the common strengthening 2γt ≤ n + |S* ∩ D₂| held
with no failure. I found it nowhere and did not test it further.

### C6 (Low): bibliography entries checked against primary records

| Key | Record checked | Status / fix |
|---|---|---|
| CH | DLPW10 ref [1]; Krzywkowski ref [2]; Henning–Yeo book bibliography (Crossref) | AKCE 1(2) (2004) 69–75 is consistent across all three. Full text not read. |
| DHH | zbMATH 1255.05134 | DAM **161**, **no. 3**, 349–354 (2013). Add the issue and doi:10.1016/j.dam.2012.09.006. Statement checked second-hand only: Hua et al. 2022 say the conjecture is proved for trees. |
| GraffitiPC | zbMATH 1094.05053; Crossref | DIMACS 69, AMS 2005, 71–79 is correct. Optionally add doi:10.1090/dimacs/069/05. |
| WOWII | live JSON, 2026-11-28 | OK. |
| DLPW10 | authors' publication list (math1um.github.io/Research); Krzywkowski ref [4] | Add **pages 85–95**. |
| Faj | zbMATH 0711.68081 | OK. Optionally add doi:10.1016/0012-365X(88)90199-9. |
| HY07 | EJC PDF | OK. |
| HYbook | zbMATH 1408.05002 | OK (doi:10.1007/978-1-4614-6525-6). |
| AHK | zbMATH 1411.05196 | OK. AJC 73(2) 313–333; arXiv:1711.04363. |
| Jiang | zbMATH 1345.05072 | OK. I read the summary only: "resolve several" of the DLPW09 conjectures. |
| DLPW09 | zbMATH 1213.05136; r05.pdf | OK. The open conjectures there are lower bounds (#347, #349, #350, #367, #370, #379; #368 refuted), so the paper's statement is correct. |
| PJL | Crossref | The chapter DOI 10.22533/at.ed.0772128041 resolves (pp. 1–8, 2021-04-28). The same paper appeared as *Braz. J. Develop.* **7**(3) (2021) 29011–29020, doi:10.34117/bjdv7n3-561. Cite the journal version as well. |
| levzzz, vjdad, OEIS, ours | GitHub API | OK. vjdad4m commit 3f9a1b5780, 2026-11-25 23:59:16 UTC. |

### C7 (Low, review files only)

`review/astra/REVIEW.md` line 110 links Chellali–Haynes 2004 to doi:10.1080/09728600.2004.12088782. Crossref
returns 404 and the doi.org handle API returns responseCode 100 (handle not found). The paper does not use this
DOI. Keep it that way, and note the error in `review/README.md` if those reports are cited.

### Nothing of others presented as ours, apart from C1

- The colouring proof is credited to levzzz and the s₂ = 0 repair to the GPT referee.
- The path value is credited to the Henning–Yeo book via AHK.
- DLPW10 is credited for 332, which settles 342 and 344.
- The longest-path induction is a standard technique in the area. The paper does not claim the technique, only this proof.

## 3. Originality verdicts

| Result | Verdict |
|---|---|
| Conjecture 343 | **Prior art found:** levzzz5154, `Graffiti.graffiti343`, commit 5fac952e5e (public, machine-checked; credited). |
| Theorem B | **Implied by known results:** levzzz `degree_two_support_budget` and `two_support_ends`, plus the classical γt(Pₙ) [HY book Obs. 2.9; AHK Obs. 3.1]. The statement with exactly P₄ₖ₊₂ as exceptions, and the longest-path induction: **no prior art found in the sources searched** (§1). |
| Support bound 2γt ≤ n + s₂ | **Prior art found:** levzzz `degree_two_support_budget` (credited). Published literature: **no prior art found in the sources searched**. **Undetermined** for Chellali–Haynes 2004, the Henning–Yeo book ch. 4 and Henning's 2009 survey, which were not accessible. |
| Lemma s2 and Cor. C, first inequality | **Prior art found:** levzzz `two_support_ends` and `half_order_component_bound` (not credited; C1). |
| Exact A(T̄) for trees | **No prior art found in the sources searched:** all annihilation-number papers indexed by zbMATH, arXiv and OpenAlex full text; PJL; Pepper 2009; Larson–Pepper 2011. **Undetermined** for Pepper's 2004 thesis and the exact formulas of PJL Thm 3.2. |
| A(T̄) ≤ A(T) | **No prior art found in the sources searched.** |
| Fact 1, A(G) ≥ ⌊n/2⌋ | **Prior art found:** Pepper 2004; Larson–Pepper 2011, Obs. 1.3; PJL 2021, Thm 3.1. The paper calls it known (fix the attribution, C2). |
| Sharpness (Prop. 5.1) | **No prior art found in the sources searched.** These are routine consequences of the classical γt(Pₙ) and of Theorem B. |

## 4. Contacts

| Who | Why | Public channel | Contacted? | Recommendation |
|---|---|---|---|---|
| Prof. Ermelinda DeLaViña (UHD), curator of WOWII | Status of entry 343, which is still `open` | delavinae@uhd.edu, from the header of DLPW10 (2010, open version r08.pdf). The WOWII page lists no address, so the 2010 address may be stale; check the UHD faculty directory before sending. | no | **Send**, as planned. Mention both proofs and put levzzz5154's first. Say plainly that the work is AI-produced and AI-refereed and that no priority is claimed (as CROSS_REVIEW suggests). Fix C1 first, because she may compare the two repositories. |
| levzzz5154 | Their public proof of 343 contains the support bound, Lemma s2 and Cor. C (first inequality), which our paper uses or reproves | GitHub issues on `levzzz5154/open-problems-lean` (enabled). Their profile also names a Discord handle, which I do not recommend using. | no | **Notify, low priority, after C1 is fixed.** One short courtesy issue: we cite your proof, here is how we credit it, please correct any misdescription. The paper says we "inspected the source and did not compile it". Do not ask them to act. |
| formal-conjectures maintainers (google-deepmind) | No 343 entry exists, so there is nothing to correct | GitHub issues/PRs; CONTRIBUTING §5 says solved statements link a proof via `@[formal_proof]` | no | **Do not message the maintainers.** Filing an intake issue or PR for `GraphConjecture343` is optional, and better left to levzzz5154 or done with their agreement. Any entry should link levzzz's proof first, and may also link ours. Mind CONTRIBUTING's 25–50-line limit on proofs in the repository: only a `formal_proof` link fits. |
| Co-authors of the 2009 batch papers (C. E. Larson, R. Pepper, B. Waller) | Authors of DLPW09/DLPW10 | emails in r08.pdf | no | Not needed. Optionally cc Pepper, who introduced the annihilation number. |
| Gebendorfer (GitHub `RhudeJJJJ`), vjdad4m, Huang, Palomar | Neighbouring WOWII work (lower bounds 340–381; 342/344; 380); registry | GitHub, Zenodo | no | Not needed: no overlap with 343. |

## 5. Wording and claims

1. **Line 107** "this is our deduction, not a statement made there". Accurate only for the final step. Rewrite per C1. *High.*
2. **Line 113** "The support bound … apart from [levzzz] we did not find it in the literature." Acceptable. Add "we could not consult [CH] or [HYbook, ch. 4]", because those are the most likely places for it. *Low.*
3. **Line 113** "We did not find Theorem B … stated in the literature." True as worded. Add that it follows from levzzz's two lemmas plus the classical γt(Pₙ), so that a reader does not take Theorem B as a novelty beyond that. *Medium.*
4. **Line 113**, the HY07 sentence: add "and Δ ≥ 3" (C3). *Low.*
5. **Line 113** "Lemma 2.2 is known: it is the lower bound of [PJL, Thm 3.1]". Reattribute to Pepper (C2). *Medium.*
6. **Line 111** "Searches … found no other proof of Conjecture 343". Confirmed as of 2026-11-28 for GitHub (code, commits, repositories), Zenodo, formal-conjectures, Palomar and the live catalogue. Fine as worded, with its existing caveat.
7. **Importance and priority** (README "Low"; "We claim no priority"): appropriate. No overclaim of review status: every place says the review is AI-only.
8. **Abstract**: "this is the route of a public machine-checked proof … which our first proof follows". Extend it to "whose support bound and component lemma our first proof follows". *Medium; same issue as C1.*

## 6. Log of sources

[`queries.log`](queries.log) records every external request with a UTC timestamp. Sources used:
- zbMATH Open API;
- arXiv export API (it rate-limited once, with HTTP 429);
- Crossref (it rate-limited several times);
- OpenAlex search, full-text filter and `cites:`;
- Zenodo search and record API;
- DataCite;
- the GitHub API and `gh search`;
- the Palomar API;
- the StackExchange API (MathOverflow, Math.SE);
- the UHD WOWII JSON;
- PDFs from combinatorics.org, bims.iranjournals.ir, math1um.github.io, projetos.uel.br and wseas.us;
- the Gebendorfer intake archive, attached to formal-conjectures issue #7238.

Failed or blocked:
- ResearchGate, ScienceDirect, T&F and SpringerLink returned 403 or a JS challenge;
- Semantic Scholar returned 429;
- Google Scholar was not attempted.

OEIS is not applicable to these statements.
