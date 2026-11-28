# Referee report: "Total domination, the annihilation number of the complement, and degree-two vertices in trees: a proof of Graffiti.pc Conjecture 343"

Referee: Claude Opus 5.5 (Anthropic), acting as a fresh hostile referee. This is an automated (AI) review. Its provider is the same as the one that produced the paper, so it is not independent in that sense.
Date: 27 November 2026 (local, UTC−3); 28 November UTC.
Snapshot under review: `graffiti-343/paper/graffiti343.tex`, SHA-256 `66d256b17851e501ec2614c4fed1698c84ad85c39fd2d9879c87b09a5ca77473` (555 lines). Line numbers refer to this file.
Lean snapshot: the SHA-256 of every file is listed in Appendix 1. I edited nothing except files in `graffiti-343/review/opus-referee/`.

**Recommendation: minor revision before sending.** The mathematics is correct. I checked every proof the brief lists line by line, and my own brute-force replay found no counterexample. The Lean statements say what the paper says they say, and the build and the axiom audits are clean. What has to change before the paper goes to Prof. DeLaViña is the following:

1. The abstract overclaims the extent of the formalization, and Section 7 is internally inconsistent about it (F1, F2).
2. The paper cites repository content that is not yet public (F3).
3. The review history and the role of AI referees are misdescribed (F4, F5).
4. One literature statement is wrong: #368 is not open in DLPW09 (F6).
5. Three file paths are wrong (F7).

None of these touches a proof.

## 1. Verdict table

| Claim | Lines | Verdict |
|---|---|---|
| Statement of 343, verbatim JSON, definitions 94/31/89/117/100 | 59–84 | Correct. I compared it with `graffiti-343/dl/*.json` character by character. `comments.json` holds only the date for entry 343 (line 56). |
| K₂ remark A(K̄₂)=2>1=A(K₂) | 76 | Correct. |
| Lemma `lem:basic` (a)–(d) | 125–140 | Correct. (d): the case \|D\|=2k+1 suffices because n≤2\|D\| already gives \|D\|≥2k+1 (nit N1). |
| Formula for A(G), monotonicity | 143–147 | Correct. |
| Lemma `lem:fact1` | 149–157 | Correct. It needs no connectivity, so it applies to the disconnected T̄ of a star. |
| Prop. `prop:Atbar` | 159–181 | Correct. I re-derived (eq:Atb). Even n: k=m+1 gives RHS 0 and σ_{m−1}≥1. Odd n: k=m+2 gives RHS −m<0 and k=m+1 gives RHS m. This also holds at n=3. Brute-force check for n≤14 in my script. |
| Cor. `cor:AtbAT` | 183–189 | Correct. When ℓ=m, the m+1 non-leaves have degree sum 3m<3(m+1), so one has degree 2, and m+2≤2m since m≥2. |
| Equivalent form of 343 | 191–195 | Correct. |
| Lemma `lem:fact2` | 197–203 | Correct. |
| **Thm. `thm:support` (repaired support bound)** | 209–231 | **Correct.** Details in §2.1. I also checked the construction literally on every tree with n≤14, for every choice function f, every s₀∈S and every neighbour r of s₀ in T−R. Both D_A and D_B were always TDSs with \|D_A\|+\|D_B\|=n+s₂. |
| Remark `rem:support` | 233–235 | Mathematically correct. The attribution needs fixing (F5). |
| Lemma `lem:s2` | 237–245 | Correct. l_u≠l_v because a leaf has one neighbour. X is closed, so X=V. |
| **Lemma `lem:path` (explicit TDS, exact value)** | 249–255 | **Correct.** I checked every residue by hand. Script: the explicit set is a TDS of the stated size for 3≤n≤200, and the formula ⌊n/2⌋+⌈n/4⌉−⌊n/4⌋ matches an exact DP for n≤200 and brute force for n≤16. |
| **Theorem B, first proof** | 259–269 | **Correct.** For n≡2 (mod 4) and n≥3, n=4k+2 with k≥1, so ε=1 exactly where Lemma `lem:path` gives n+2. |
| Necessity of the exception | 271 | Correct. |
| **Corollary C / Theorem 1.1** | 273–284, 94–100 | **Correct.** P_{4k+2}: γt≤(n+2)/2=⌊n/2⌋+⌈1/2⌉. |
| Remark `rem:compare` | 286–288 | Correct. |
| **Prop. `prop:sharp` (a)–(d)** | 292–307 | **Correct.** (b) needs m≥3 exactly: P₃ and P₅ fail equality, as my script prints. (d) holds both ways. It does not use D₂≠∅, which serves only to match the catalogue's hypothesis. |
| Spider 3,3,2: n=9, c₂=3, γt=6, A(T̄)=4 | 309 | Correct (brute force). |
| Equality counts ↔ Prop. `prop:sharp`(d), the n=4 exception | 309, Table 1 | Correct. I recomputed every column against `check343_n20.log`. 3–13 sums: 2,286 trees, 2 exceptional paths, 29, 64 and 107. The D₂=∅ column agrees with OEIS A000014. |
| **Appendix A, every case** | 437–504 | **Correct.** Details in §2.2. Every case was replayed on every *minimum* TDS of T′ for all trees n≤14, including every exceptional-T′ branch. |
| Computational claims (§6) | 313–340 | Correct, except the three paths in F7. Totals: 1,346,022 trees (n≤20) and 3,222,181,086 trees (3≤n≤28, sum of A000055). The six exceptional paths have orders 6,…,26. The runtimes are about 5:17 and about 635 s. ref3 at n=22 gives 664 and 665. |
| Lean definitions faithful | 346–355 | Correct. See §3. |
| `#check` output of `graffiti_343`, `graffiti_343_general` | 359–368 | Matches the actual `#check` output, up to line breaks. |
| Lean ↔ paper table | 372–392 | Correct row by row, with the partial row noted in N4. |
| "imports all files"; formalization scope | 49, 344, 416–421 | **Overclaim / inconsistent** (F1, F2). |
| Axiom audit | 409–414 | Correct for Audit, AuditComplement and AuditB: every line shows `[propext, Classical.choice, Quot.sound]`. The `#eval` values match. AuditSharp is outside this review (F2). |
| Prior-art timeline | 105–111 | Correct against `gh api`. Path detail in F8. |
| levzzz5154 content | 107, 234 | Correct. `degree_two_support_budget` states 2γt≤n+s₂. The annihilation number there is `sup card` over D with Σdeg≤\|E\|. Components of T−R are coloured separately. CI on `5fac952e5e` succeeded. |
| vjdad4m 342/344 files | 113, 551 | Correct. Repo created 2026-11-25 20:33 UTC; files committed 23:59 UTC. |
| Chellali–Haynes data taken from DLPW10 | 113, 509 | Correct. r08.pdf, §1 and reference [1], match verbatim. |
| DLPW10 bound (n+\|S\*\|)/2, n≥3, = entry 332 | 113 | Correct (r08.pdf, Theorem 4). |
| "332 settles 342 and 344 in a few lines" | 113 | Consistent: the implication ⌊(n+\|S\*\|)/2⌋ ≤ RHS holds for all trees n≤14 for both (`sibling344_n14.log`). |
| DLPW09 open conjectures list | 113 | **Error** (F6). |
| AHK Observation 3.1 cites [HY, Obs. 2.9] | 113 | Correct (AJC 73(2), 313–333, checked against the PDF). |
| Jiang, DLPW09, DLPW10 bibliographic data | 521, 533, 536 | Correct against zbMATH. DLPW10 is AKCE 7, **no. 1** (2010); add the issue (N6). |
| AI use / review status | 36, 49, 423–433 | Transparent in spirit. The review history is misdescribed (F4, F5). |

## 2. Mathematics

### 2.1 Theorem `thm:support` (lines 209–231)

f is injective because a leaf has one neighbour. |R|=|H|, R⊆L and R∩S=∅. T⁻=T−R is a tree containing S. Only the vertices of H lose a neighbour, exactly one each, and keep degree ≥2. The root r exists: if s₀∈H it keeps ≥2 neighbours, and if s₀∉H then f(s₀)∉R by injectivity. Domination comes in three cases:

- A vertex with a neighbour in S is dominated by both sets. This covers all leaves of T, all of R, and r.
- Any other x is in T⁻ with x≠r and deg_T x≥2, so deg_{T⁻} x≥2. Its parent a and some child b are both in U, since they are outside S and R.
- δ(b)=δ(a)+2, and {d, d+2} mod 4 meets {0,1} in exactly one element.

The counting |D_A|+|D_B|=2|S|+|U|=n+|S|−|H| is exact. The proof is complete. The earlier gap (root in R when s₂=0) is closed: r is by construction a vertex of T⁻.

Counterexample search: `ref_check.py`, part 1, all trees n≤14, all f, s₀ and r. No failure.

### 2.2 Appendix A (lines 437–504)

I read every case. For each case I checked four things: the reduced tree T′ is a tree with n′≥3; the lift is a TDS of size |D′|+k; the change in c₂ is as stated; and, when T′ is exceptional, the stated shape and the value of c₂(T). I found no gap. The points that need care are all handled:

- **Case 1.** deg s≥3 because d≥4. In the exceptional branch, s must be the support vertex x₂ of the path T′, because deg_{T′}s≥2 and s is adjacent to the leaf x′. Then c₂(T)=1 and n=4j+3.
- **Case 2.** The swap v₀→v₂ is valid: N(v₀)={v₁}, v₂ is dominated by v₁, and the size does not grow. If v₂ enters D₂(T′), it is adjacent to v₁∈D₂(T′), so it creates no new component. gain≥3=2k+1 also covers ε(T′)=1.
- **Case 3B.** The children of v₂ are exactly v₁ and w. {v₁} is a component (its neighbours have degrees 1 and 3). In the exceptional branch, c₂(T)=2 and n=4j+4.
- **Case 3A classification.** The re-rooting argument for h=2 is valid because the new longest path ends at v_d, so the rooting is unchanged.
- **3A-i.** The n′=1 and n′=2 cases force P₅ and P₆. The three sub-cases on deg v₄ are right. In the exceptional branch, v₄ is either an end (then T=P_{4j+6}) or interior with degree 3 (then c₂≥2, because both side pieces empty would need i=2=4j+1).
- **3A-ii (α).** The swap v₁→v₃ is valid because N_{T′}(v₁)={v₂}. In the exceptional branch, v₁=x₁, v₂=x₂ and v₃=x₃, deg_T v₃=3 and c₂=2.
- **3A-ii (β, γ).** In the exceptional branches c₂=3 and n=4j+5.
- **Exhaustiveness.** Correct. Case 1 comes first, then "some longest path" for Case 2 and then for 3B, then "no longest path" for 3A.

Machine replay: `ref_check.py`, part 3. Unlike `check_proofB.py`, it constructs the lifted sets, and for **every** minimum TDS D′ of T′. It tries every vertex and leaf in Case 1, every longest path and second pendant P₂ in Case 2, every longest path in 3B, and every longest path and every sibling c in 3A. All trees with 3≤n≤14 pass. Instances checked (`ref_check_n14.log`):

`1: 21281, 1[T′ exc]: 4, 2: 1578, 2[T′ exc]: 4, 3B: 317, 3B[T′ exc]: 2, 3A-i: 222, 3A-i[T′ exc]: 12, α: 162, α[T′ exc]: 3, β: 142, β[T′ exc]: 2, γ: 136, γ[T′ exc]: 3.`

Every exceptional-T′ branch is exercised. For trees n≤14 this verifies the written argument's constructions, not only their numerical consequences.

### 2.3 Other statements

Lemma `lem:basic`(d), Prop. `prop:Atbar`, Cor. `cor:AtbAT`, Corollary C and Prop. `prop:sharp` hold on all trees n≤14 in `ref_check.py`, part 4. Paths were checked to n=200. I found no counterexample to any claim.

## 3. Lean fidelity

Build: `lake build Graffiti343` succeeded (1333 jobs), with linter warnings only (`lean-build.log`). Audits (`lean-audit.log`): every `#print axioms` line in `Audit.lean` (7 lines), `AuditComplement.lean` (5) and `AuditB.lean` (18) reports `[propext, Classical.choice, Quot.sound]`. The `#eval` values are A(P₅)=3, A(P̄₅)=3, A(P̄₆)=3, degreeSeq P̄₅=[2,2,2,3,3], ε(P₆)=ε(P₁₀)=1, ε(P₈)=ε(K₁,₅)=0 and |D₂(K₁,₃)|=0.

Forbidden tokens: `grep -nE "sorry|admit|axiom|native_decide|implemented_by|unsafe|@\[extern|opaque"` over `lean/Graffiti343/*.lean` hits only the `#print axioms` lines and comments. No `axiom` declaration.

Definitions (`Defs.lean`):

- `IsTotalDominating G D := ∀ v, ∃ w ∈ D, G.Adj v w` is Def. 94, with members of D included.
- `totalDominationNumber` is an `sInf`. Its set is nonempty for trees (`univ` is a TDS when there are no isolated vertices), so upper bounds are meaningful and the infimum is attained (`exists_min_tds`).
- `annihilationNumber` is `Nat.findGreatest` over k≤n of `2·sum(take k) ≤ sum` on the sorted degree list. This is Def. 89 literally. Ties in the sort do not matter.
- `degTwo` takes degrees in `G`, which is T. `numCompDegTwo` is the `Nat.card` of the connected components of `T.induce D₂`. V is finite, so this is the true count, and it is 0 when D₂=∅.
- The complement `Tᶜ` is Mathlib's: same vertex type, adjacency `u≠v ∧ ¬T.Adj u v`.
- The ceiling `⌈(c:ℚ)/2⌉₊` is the real ceiling. `natCeil_half` gives (c+1)/2.
- "n>2" is `2 < Fintype.card V`.
- "Path" is `∀ v, T.degree v ≤ 2`, justified by `forall_degree_le_two_iff_iso_pathGraph` (for n≥2).
- `epsilon` is `n%4=2 ∧ path`. With n≥3 this is exactly P_{4k+2} with k≥1.

`graffiti_343` is exactly the catalogue statement under the paper's reading. It assumes D₂ nonempty, with degrees in T. If one read the plural "degree 2 vertices" as at least two such vertices, the hypothesis would only get stronger, and `graffiti_343_general` removes it anyway. No theorem is vacuous: P₃ satisfies the hypotheses of `graffiti_343`, and K₁,₃ satisfies those of `graffiti_343_general` with D₂=∅ (AuditB, `example`).

Row-by-row correspondence:

- `support_bound_sharp` = Thm. `thm:support`, exactly. The proof roots T at a neighbour r≠f(s₀) of s₀, and r∉f(H). This is the paper's argument, as line 407 says.
- `annihilationNumber_compl_tree` = Prop. `prop:Atbar`, exactly: n odd and (n−1)/2 ≤ #leaves.
- `half_le_compl_le_tree` = Cor. `cor:AtbAT`.
- `two_mul_totalDominationNumber_le_path` = the upper bounds of Lemma `lem:path`, for every tree of maximum degree ≤2. The Lean proof is different (support bound plus parity, and a depth-mod-4 set for n≡0). That is allowed, since only the statement is claimed.
- `theorem_B` = Theorem B. `corollary_C` plus `corollary_C_{compl,self}_nat` = Corollary C.
- `card_le_twice_totalDominationNumber`, `path_lower` and `exceptional_path_lower` = Lemma `lem:basic`(d), stated for Mathlib's `pathGraph`.
- `half_card_le_annihilationNumber` = Lemma `lem:fact1`, for every graph.
- `graffiti_343` in `Main.lean` goes through the weaker `support_bound` (the disjunction with n+1 when s₂=0). The arithmetic still closes, because c₂≥1 under D₂≠∅. This is valid and is what line 407 says.

## 4. Findings

Severity scale: error / gap / overclaim / minor.

**F1 (overclaim). Lines 49 and 344.** The abstract says "All statements of the paper except the longest-path induction itself are formalized". Section 7 opens with "every result of this paper except the longest-path induction". Both are false at this snapshot:

- Line 419 itself lists Lemma `lem:basic`(b) as not formalized.
- Prop. `prop:sharp`, the exact value in Lemma `lem:path`, the clause c₂(Pₙ)=1 of Lemma `lem:basic`(c) and Lemma `lem:s2`, and the spider example are not in the built project.
- `lean/Graffiti343/Sharp.lean` exists but the root module does not import it, so `lake build Graffiti343` does not check it.
- The placeholders `%SHARPROWS`, `%NOTFORMAL` and `%LIMSHARP` (lines 389, 420, 429) show this part is unfinished.

*Fix:* either (i) finish Sharp: import it in `lean/Graffiti343.lean`, add its rows to the table, rebuild, audit `AuditSharp.lean`, and get a fresh check of its statements; or (ii) remove the claim. In both cases, replace "all statements" with an exact list, for example: "Theorem 1.1, Theorem B, Theorem 3.1, Corollary C, Propositions 2.3 and [4.1] and Corollary 2.4 are formalized; Lemma 2.1(b), the counts of Section 6 and the induction of Appendix A are not." Make the abstract, the first sentence of §7 and the "Not formalized" list say the same thing.

**F2 (error). Lines 344 and 410.** "The root module `Graffiti343.lean` imports all files" is false, because `Sharp.lean` is not imported. Line 410 says `AuditSharp.lean` prints axioms "for every theorem in the table above", but the table has no Sharp rows. `AuditSharp.lean` appeared at 22:44 local time, during this review, so it is work in progress by another agent. I did not audit it.

*Fix:* make the sentence true (import Sharp, or say "imports every non-audit file except …"), and mention `AuditSharp.lean` only once its rows are in the table and its audit has been run.

**F3 (error, release blocker). Lines 35, 108, 315–344 and 545.** The paper cites "the repository Estereg/math-results" for `lean/Graffiti343/`, `graffiti-343/paper/`, `graffiti-343/computations/check343.py`, `check343_n20.log`, `graffiti-343/review/astra/` and others. None of these is in the public repository: `git status` shows them untracked, and `origin/main` is at 157cb1f. The renames into `computations/`, `notes/` and `review/` are also uncommitted.

*Fix:* commit and push before sending. Then cite an immutable commit hash or tag (and ideally a Zenodo DOI) in [ours] and in §7, so that the reader sees exactly the audited files.

**F4 (gap in the AI-use disclosure). Line 427.** "Three AI referee passes checked the written proofs (one on the original report, two on this paper, the second by a model from a different provider)" does not match `graffiti-343/review/`:

- `referee-1/REFEREE.md` reviewed `REPORT.md`.
- `verification-1/VERIFICATION.md` also reviewed `REPORT.md`, not the paper.
- `opus/LEAN_B.md` is an audit of Appendix A by the *implementation* sub-agent that wrote the Lean files, so it is not an independent referee pass.
- `astra/REVIEW.md` reviewed the paper.

None of these files records which model or provider produced it, so the claim "GPT model (OpenAI) used as an independent referee" (line 426) cannot be checked from the repository. This report adds a further pass, from the same provider as the authors.

*Fix:* list every review pass with its file, model and provider, the object reviewed (REPORT.md or paper, with version), and whether the reviewer also wrote code under review. Record the model in each review file's header. Keep the explicit statement that no human has checked the work.

**F5 (gap in attribution). Line 234.** "The present proof … was supplied by an independent referee." A reader will take "referee" to mean a human. It was the AI referee of `review/astra/REVIEW.md` ("Two repairs", item 2).

*Fix:* "…was supplied by an AI referee (`graffiti-343/review/astra/REVIEW.md`)."

**F6 (error, literature). Line 113.** "The open conjectures listed in [DLPW09, Section 3] are #347, #349, #350, #367, #368, #370 and #379." The open version of DLPW09 (math1um.github.io/Research/r05.pdf) has only two sections. It ends with "a couple of additional open conjectures and one refuted conjecture": Conjectures 1–6 are #379, #349, #350, #370, #347 and #367, and **#368 is refuted there** by an explicit counterexample (Figure 5). The paper also says it read only the zbMATH summary of [Jiang], so this list probably comes from a summary.

*Fix:* "The conjectures left open at the end of [DLPW09] are #347, #349, #350, #367, #370 and #379; #368 is refuted there." Drop "Section 3", or check the section numbering in the published Congr. Numer. version.

**F7 (error, paths). Lines 316, 318 and 340.** `computations/logs/check343_n20.log`, `review/astra/census.log` and `review/referee-1/annih_all_graphs.c` do not exist relative to the repository root. The other paths in the paper are root-relative.

*Fix:* prefix each with `graffiti-343/`.

**F8 (minor, timeline). Line 108.** "The first commit `ca64beb` (04:45:32) contains that file", where "that file" is `graffiti-343/notes/REPORT.md`. At `ca64beb` the file is `graffiti-343/REPORT.md`; it moved later. I checked that it already contains the longest-path induction (Cases 2, 3A and 3B). The `gh api` times all match: ca64beb at 04:45:32, repo creation at 04:45:39, levzzz commit `5fac952e5e` at 14:24:54, repo creation at 14:24:56, and CI success.

*Fix:* "contains it, at the path `graffiti-343/REPORT.md`."

**F9 (minor). Lines 316–318.** "the second referee" is undefined.

*Fix:* name it ("the AI referee of `graffiti-343/review/astra/`"). Also, the docstring and log of `check_proofB.py` say "every proof step verified", which is stronger than the paper's own (correct) description at line 340. Align the script's wording, or point to my `ref_check.py`, which does construct the lifts on all minimum TDSs for n≤14.

**F10 (minor). Line 113.** "Chellali and Haynes proved γt(T)≤(n+s)/2 for every tree with n≥3": the source, DLPW10 §1, says "an n-vertex tree", with no n≥3. The bound is harmless at n=2. *Fix:* match the source wording, or keep n≥3 and say so.

## 5. Nits

- **N1.** Line 139: "suppose |D|=2k+1" → "by the first part |D|≥2k+1; suppose |D|=2k+1".
- **N2.** Line 443 (d=3): add "c₂≥0" so that 4≤n+c₂ is visibly what is needed.
- **N3.** Line 467: "so n′≥3" can be "n′≥4" (T′ ⊇ {w, v₂, v₃, v₄}). It is harmless.
- **N4.** Table row "Lemma `lem:s2`": the Lean theorem has no clause c₂(Pₙ)=1. It is only in the unbuilt `Sharp.lean`, and `Main`/`TheoremB` use only c₂≥1 (`numCompDegTwo_pos`). Say "(without the clause c₂=1)".
- **N5.** Line 515: cite the published version of [GraffitiPC], DIMACS Series in Discrete Math. Theoret. Comput. Sci. 69 (2005), 71–79, as DLPW10's reference [5] does.
- **N6.** Line 521: add "no. 1" and the pages to [DLPW10] (zbMATH 1223.05219 gives AKCE 7(1), 2010).
- **N7.** Line 56: Fajtlowicz's Graffiti is mentioned without a reference.
- **N8.** `scripts/check_lean_hygiene.sh` ignores a forbidden token on any line containing words such as "never" or "without", and it does not check `opaque` or `@[extern]`. Line 344 says the script "checks this". That is true for the current files (my grep agrees), but the script is weaker than the sentence suggests.

## 6. Writing, self-containment, claims of importance

The proofs are self-contained. A reader needs nothing beyond the paper to check Sections 2–5 and Appendix A. The exposition is clear and terse, at the level of a short note.

The paper does not overclaim importance. Line 115 calls the conjecture machine-generated and the arguments elementary. Priority is disclaimed (lines 109–111). The first proof is credited to levzzz5154 in substance (lines 45, 207, 234). The independence of the induction is supported by the timeline: REPORT.md with the induction was committed 9.7 hours before levzzz's commit.

The one overclaim is the formalization scope (F1). AI use is declared prominently (title-page footnote, abstract, §8). Automated review is distinguished from human review ("No human mathematician has checked this work"). The details of the review history are inaccurate (F4, F5) and must be fixed, because the curator will rely on exactly that paragraph.

## 7. Final recommendation

Send after a minor revision. Required before sending: F1, F2, F3, F4, F5, F6 and F7. Recommended: F8–F10 and N1–N8.

I found no mathematical error, no gap in any proof and no counterexample to any claimed statement. The Lean development builds, its audited theorems use only the three standard axioms, and its statements faithfully encode the catalogue's 343 and the paper's results, except for the scope overclaim of F1 and F2.

## Appendix 1. Files and reproduction

Files in this directory:

- `ref_check.py`: independent checks, written for this review. Run with `python3 -I ref_check.py 14`. About 2 minutes. Log: `ref_check_n14.log`.
- `sibling344_check.py`: the 332 ⇒ 342/344 implication for n≤14. Log: `sibling344_n14.log`.
- `lean-build.log`: output of `lake build Graffiti343`, run with the shared-lock prefix.
- `lean-audit.log`: output of `lake env lean` on `Audit.lean`, `AuditComplement.lean` and `AuditB.lean`.

SHA-256 of the Lean files at review time:

```
4fea5b58e88f1838e514912089efc1084852f81e6599de46cea1b32d92c542b4  lean/Graffiti343.lean
4b19934258ce03f27025fdb5055788c487ebcbc9487afe36a0b18cfbfc9a01c0  Annihilation.lean
b1f413272cff1347760f0e06d2a6229f2d07a58ab583d7809b047752a0ed5b1f  AuditB.lean
434e915160831622b9bb9e6751257fc436d18370549a60eeb41fae205f147274  AuditComplement.lean
92d8cf7b758efa8701e3336edad5eeb936f1c2808c296a9bcbd64774257bd5d3  Audit.lean
1e175aa16ee44aba090e8fba74547c1736e8d3740739a5afb0bbcefead617462  Complement.lean
e49e768ce4c6f63d9e526a8c7923486c29e8eeeda872dc98b37fc6199bcec29c  Components.lean
042d7ed530150c717a14f202d6c21c972732c68b88341a64f0f8dd350e32fed5  CorollaryC.lean
7b4c75ab2244419a151b28de8f74e036dbf3414d1261ec6a6875f95213bba604  Defs.lean
13af681dce752d6f8de7e1c8d59c7a892a138459c0c0d193a7a7550b46de56f6  Domination.lean
4ed962960942da9788fdbddb2d6dfdee55dc803b3c13559e720ef0cfa1f3297d  Main.lean
3ebe58de810c084a3778dabd6222c83bfa0cf0730da73e2c778912e920f76498  PathLower.lean
2bb81058f391151591fc3317d5a7e0bfabbe84cb839b6c27e3265b4e90aa59f0  TheoremB.lean
c5f8d3774748fad087fc8053c24f40c0bbd9f5000f8b140742063e0bf6a8e7ba  Tree.lean
(Sharp.lean 2af3d399…, AuditSharp.lean 93e8c8b6…: in progress, not reviewed)
```

Toolchain: `leanprover/lean4:v4.35.0`. Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, which matches `56a00585` at line 344.

External sources consulted: `gh api` for both repositories and vjdad4m/maths; math1um.github.io/Research/r08.pdf (DLPW10) and r05.pdf (DLPW09); AJC 73(2) p. 313 (AHK); the zbMATH API for 1223.05219, 1345.05072 and 1213.05136; and the levzzz5154 files `Graffiti343.lean`, `Graffiti342.lean`, `Graffiti/{PrunedTreeColors,DegreeTwoEnds,AnnihilationDegree}.lean` at `5fac952e5e`. I grepped those five files for forbidden tokens and found none. I did not check the rest of that repository's import closure.
