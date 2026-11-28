# Referee report on `research-k3/REPORT.md` (Theorems A, C and Corollary B)

Date: 2026-11-28. Written by an AI referee (Claude) that took no part in `research-k3`. No human has checked
this report. I changed nothing outside `research-k3/review/` and committed nothing.

**Independence.** Every script in this directory imports nothing from `proof/`, `referee/` or `research-k3/`.
The only inputs are:

* the text table `../tables/KL_piece_chains.txt`;
* the pickles `../out_pure_L{2,3}{,_ore}.pkl` and `../out_roots.pkl`.

The pickles are read with my own restricted unpickler (`safeload.py`), which accepts only `set`, `frozenset`,
`tuple`, `list` and `dict`. I read `proof/verify.py` to learn the certificate format. Then I re-derived the
Lemma-1 case analysis from Lemma 1 itself (`calc.py`), and I did not reuse `verify.cases`.

## Verdicts

| claim | verdict | evidence (this directory) |
|---|---|---|
| **Theorem A**: in every Key-Lemma configuration of any graph, X and X′ are joined by ≤ 4 Hamiltonian paths, consecutive ones differing in ≤ 3 edges | **VERIFIED** | `thmA_check.py`, a vertex-level check from the definitions, on every configuration with n ≤ 15 and on 161 776 random ones with n ≤ 60. All 84 classes and all 88 chains occur, with no failure. A reduction argument (§A.3) covers every n. 4 chains also checked by hand (§A.2). |
| Proposition 2.1: d(X,X′) ≤ 4, so (L4) ⇒ Key Lemma | **VERIFIED** | same enumeration: the maximum of d(X,X′) is 4 |
| **Corollary B**: (L3) ⇒ Key Lemma ⇒ Conj. 7.8 (Dirac) and its Ore form | **VERIFIED** (logically complete) | §B |
| (L1) holds in every graph (hand proof, REPORT §2.3) | **VERIFIED** | §C.1. The replays also turn every (L1) step into backbites and check each move. |
| **Theorem C**: (L1) ⇒ (L2) ⇒ (L3) via 12 + 57 Lemma-1 splits, Dirac and Ore | **VERIFIED**, computer-assisted | `thmC_check.py`: my own split enumeration and leaf rule accept all four certificates. My own coverage check shows that their roots cover every (L2) and (L3) instance. Negative controls behave correctly (§C.4). |
| Replays as explicit backbite walks (task 4) | **no failure** | `replay_check.py`: 136 821 pairs and 202 300 Key-Lemma configurations on random Dirac and Ore graphs with 5 ≤ n ≤ 10. About 1.17 million backbites checked one by one. The control on non-Ore graphs does fail, as it should. |
| §2.3, "E(E_c) ∖ E(E_{c′}) ⊆ {g_c, g_c′}" | **minor ERROR** in a formula (the conclusion stands) | The correct set is {g_c, g′_c, f_{c′}}. Distance 3 occurs (2310 of 4356 cases with j = 2). The stated bound "≤ 3" is right. |
| §6 / §8: 11 remaining block patterns, split counts and depths | **VERIFIED** as a description of the certificates | `patterns.py`, `necessity.py` |
| §8.1 hierarchy conjecture | **open**. The evidence for k = 4 is unchecked, because the L4 run left no certificate. | §D |
| §8.2 "interpolation" idea | **FALSE at k = 3**, even for Dirac graphs | an explicit 4-regular graph on 8 vertices, `interp_witness.py` (§D) |

**Recommendation in brief.** Theorem A and Corollary B can go into the paper as theorems with a proof:
the 88-chain table plus the port-identification argument. State Theorem C as a computer-assisted theorem, with
correct size figures (§E). Do not state the interpolation remark.

---------------------------------------------------------------------------------------------------

## A. Theorem A

### A.1 Machine check from the definitions (`thmA_check.py`)

For every abstract configuration (n, m, j, c₁, c₂), the script does the following.

1. It builds P = (1,…,n), u = m, v = m+1, P′ = (p_{j−1},…,p₁,p_j,…,p_n), and m′. It builds X = E_{c₁}(P) and
   X′ = E_{c₂}(P′) with the roles (ū, v̄) = (p′_{m′}, p′_{m′+1}), exactly as in REVIEW2 §1a.
2. It builds the graph H whose edges are **exactly the hypotheses H0–H3**. Every F that satisfies the
   hypotheses contains H, so a Hamiltonian path of H is one of F. A configuration with a loop or a uv
   hypothesis is skipped: no such configuration exists in any graph.
3. It computes the class (k; e, cw, c₁, c₂) itself from the marked boundaries {m, j−1, c₁, c₂\*}. It then reads
   that class's chain from the text table. For classes 60, 61, 82, 83 it reads the sub-case chosen by
   |K_{cw+1}|. It instantiates the chain with the actual vertex runs of the pieces.
4. It checks four things:
   * every arrangement is a Hamiltonian path of H;
   * the first arrangement is X and the last is X′, up to reversal;
   * every step has edge distance ≤ 3;
   * the chain has ≤ 4 arrangements.

Results:

| run | configurations | failures | other facts |
|---|---|---|---|
| all of n ≤ 15 | 97 552 (40 040 impossible skipped) | 0 | d(X,X′) histogram 0: 820, 1: 5175, 2: 10 443, 3: 41 481, 4: 39 633 |
| random, 16 ≤ n ≤ 60 | 161 776 | 0 | |

* **Classes:** exactly 84 classes occur, and they are exactly the 84 classes of the table.
* **Chains:** all 88 chains are used (80 plain chains, and 4 × 2 refined sub-cases).
* **Shapes:** 6600 distinct (class, min(len,3)-vector) signatures were checked. This is every possible
  combination of piece lengths 1, 2 and ≥ 3 for every class.
* **Step profiles** of the 80 plain chains, recomputed at vertex level: 22 have all steps ≤ 1, 32 have one
  2-step, and 26 have one 3-step. This matches REPORT §3.

`thmA_negctl.py` checks the checker. It flips the orientation of one piece in one arrangement of each plain
chain. Every mutation that broke the chain was rejected. The few mutations that were accepted only produced
a repeated arrangement, which is still a valid chain. Dropping the middle arrangements was accepted in 36 of 56
cases. In those classes d(X,X′) ≤ 3 already, so one step suffices. The agent's search preferred smaller
steps, which is legitimate.

My check is stronger than the agent's `check_piece_table.py`, which works at world level. Mine works on
the configurations themselves, with H as the only assumed edges, so it does not depend on REVIEW2's class
enumeration or on `gen_lemmas.py`.

### A.2 By hand (sample)

I wrote "f(K)/l(K)" for the first/last vertex of piece K. In each case I derived X, X′ and H0–H3 from the
class, then checked every junction and counted the changed junctions.

* **Class 0 (3;1,2,0,0).** Already worked in REPORT §3. Correct: one step of size 2.
* **Class 22 (4;1,2,3,3)**, a single (L3) step.
  * X = (K1,K3ᴿ,K2ᴿ,K4) with junctions l1–l3 (H2), f3–l2 (H0), f2–f4 (H2).
  * X′ = (K2ᴿ,K3ᴿ,K1,K4) with junctions f2–l3 (H3), f3–f1 (H1), l1–f4 (H3).
  * The three junctions are pairwise different, so d = 3. Correct.
* **Class 26 (4;1,3,2,0)**, three 1-steps. X = (K1,K2ᴿ,K3,K4) and X′ = (K2,K3,K1ᴿ,K4). The hypotheses are:
  * H0: l2f3, l3f4;
  * H1: f1f4;
  * H2: l1l2, f2f3;
  * H3: l1l3.

  The intermediate arrangements (K3ᴿ,K2,K1ᴿ,K4) and (K2ᴿ,K3,K1ᴿ,K4) have all their junctions in this list.
  The three changed junctions are l3f4, l1l2 and f2f3, in that order. Correct.
* **Class 60 (5;1,2,3,4), sub-case |K3| ≥ 2.** Here K3 = (w, K3°). X = (K1,K3ᴿ,K2ᴿ,K4,K5) and
  X′ = (K2ᴿ,K4ᴿ,K3ᴿ,K1,K5).
  * The step to (K3°,K1ᴿ,w,K2ᴿ,K4,K5) changes 1 junction: it drops the internal edge w–f(K3°).
  * The step to (K3°,K4,K2,w,K1,K5) changes 3 junctions. Its new junctions are l3f4 (H0), l4f2 (a junction of
    X′), l2w (H0), wf1 (H1) and l1f5 (a junction of X′).
  * The step to X′ changes 1 junction.

  Correct.

### A.3 Why the finite check covers every configuration

* The chain of a class depends only on the class. Whether an arrangement is a Hamiltonian path, and how
  large a step is, depend only on which named ports coincide. These are the two ends of a piece of length 1.
  In a refined sub-case, the ends of K_{cw+1}° also matter, which depends on whether |K_{cw+1}| = 2.
* Internal vertices of a piece occur only in internal edges, and those are common to all arrangements.
* So a configuration with some piece of length ≥ 4 behaves like the one with that piece cut to length 3. Both
  have the same class and the same coincidences, so the shortened one is also possible.
* All piece-length vectors in {1,2,3}^k occur for n ≤ 15. The random runs up to n = 60 confirm this.

The agent's §3 argument, "a one-vertex piece can only lose distance", is this same remark, and it is correct.

**Verdict: Theorem A is verified.** It holds in every graph, with no degree condition and no Lemma 1. "At
most 4 paths" means r ≤ 3 steps.

## B. Corollary B: (L3) ⇒ Key Lemma ⇒ Conjecture 7.8 and the Ore form

I checked each link against PROOF.md §2–§4 and REVIEW2 §1a and §1c.

1. **Key Lemma ⇔ "X ≈_F X′ for every configuration"** (REVIEW2 §1a, by the mirror principle). Theorem A gives
   Hamiltonian paths Z₀ = X, …, Z_r = X′ of F with d(Z_{i−1}, Z_i) ≤ 3. (L3) in F gives each Z_{i−1} ≈_F Z_i,
   and transitivity (F1) gives X ≈_F X′. Theorem A does not use δ(F), so the same argument works for Ore graphs.
2. **(K1)**. A backbite at p₁ with target p_j inside 𝒫_e has j ≠ m+1. Its added edge p₁p_j is not e, so it lies
   in F. A backbite at p_n becomes the case above in the mirror image, for the pair (v,u). The Key Lemma is
   applied to every non-adjacent pair, so this is allowed. **(K2)**: take j = 2, or use the mirror image if
   m = 1. Both are instances of the Key Lemma, with no extra hypothesis.
3. **Lemma 3** (exits exist) uses Lemma 1 for (c,c′) = (v,u) only. These are distinct and non-adjacent, so
   d(u)+d(v) ≥ n is enough. That inequality is part of B's hypothesis.
4. **Proposition 4** uses Lemma 3, (K1), (K2) and the Remark (backbites that remove e give E₀ or E_n). It
   needs the Key Lemma in F only.
5. **Induction on non-edges.** G ∈ 𝒢, so J = G+uv ∈ 𝒢 because 𝒢 is closed under adding edges. R(J) is
   connected by induction. Proposition 4 with F = G then needs (L3) in G only. The base case K_n is Lemma 2.
   For n ≤ 2 the claim is trivial. Dirac graphs, and Ore graphs, form classes that are closed under adding
   edges. Ore graphs with n ≥ 3 are Hamiltonian, so R(G) ≠ ∅.

**Verdict: logically complete.** The step "(L3) ⇒ Key Lemma" uses no Lemma 1. Corollary B uses Lemma 1 only
inside Lemma 3, for the pair (v,u). Note that (L3) for all Dirac graphs is a special case of Conjecture 7.8.
So Corollary B is an equivalence: Conjecture 7.8 ⟺ (L3) for all Dirac graphs, and likewise for Ore graphs.

**Minor error, REPORT §2.3.** The report writes E(E_c) ∖ E(E_{c′}) ⊆ {g_c, g_c′}. This is wrong: the edge
f_{c′}, cut by c′, is in E_c but not in E_{c′}. The correct inclusion is ⊆ {g_c, g′_c, f_{c′}}, which still
gives the claimed bound ≤ 3. The enumeration with j = 2 has distance 3 in 2310 of 4356 configurations, so
the bound 2 that the wrong formula suggests is false. The conclusion "(K2) follows from (L3) directly"
stands.

## C. Theorem C

### C.1 The exact form of (L1), and its proof

**(L1)**: in every graph F, any two Hamiltonian paths X, X′ with |E(X) ∖ E(X′)| ≤ 1 satisfy X ≈_F X′.

*Proof (REPORT §2.3, checked).*
* d = 0: X and X′ have the same edge set, so X = X′ up to reversal.
* d = 1: let f = a_last b_first be the edge of X that X′ lacks, so X = (A,B). X′ contains the two paths A and
  B and one more edge g joining an end of A to an end of B. The four choices give X (excluded, since then
  d = 0), (Aᴿ,B), (A,Bᴿ) or (B,A).
  * (Aᴿ,B) is the backbite at x₁ with target x_{|A|+1}. The target index is ≥ 3 because |A| ≥ 2; if |A| = 1,
    then (Aᴿ,B) = X.
  * (A,Bᴿ) is the mirror image of the previous case.
  * (B,A) needs g = x₁x_n. Then |A| rotations (F2) give it; these need n ≥ 3, and d = 1 forces n ≥ 3.

Correct. `replay_check.py` (`Prover.L1`) builds these moves explicitly, and `check_walk` re-checks every one
against Kazazi's definition: target index ≥ 3, paths up to reversal.

### C.2 What Theorem C needs, and what I checked

* **Soundness of a derivation of a pure (L_k) world in M_{k−1}.**
  * The splits are sound by Lemma 1 (Dirac) or Lemma 1′ (Ore).
  * A leaf is a chain of arrangements whose junctions are known: point pairs in the closure of E, or
    port-level junctions of X or X′. In every model these arrangements are Hamiltonian paths of the model
    graph F. Junction distance bounds edge distance, so each step is an instance of (L_{k−1}) in F.
  * Hence (L_{k−1}) in F ⇒ every model of the root satisfies X ≈_F X′.
* **Coverage (REPORT Lemma 4.1).** Every pair (F, X, X′) with d = k must be a model of a certified root, up
  to the symmetries X ↦ Xᴿ, X′ ↦ X′ᴿ and X ↔ X′.

`thmC_check.py` checks both parts with `calc.py`. It covers the Lemma-1 cases, the Ore variant (c ≠ c′, a
separate case c ~ c′, c ~ c′ not already known), the leaf rule, and well-foundedness (cycle detection on the
object graph).

| certificate | roots | splits | cases | contradictory | leaves | leaf steps | max step | result |
|---|---|---|---|---|---|---|---|---|
| out_pure_L2 (Dirac) | 65 | 12 | 434 | 5 | 477 | 2233 | 1 | **accepted** |
| out_pure_L3 (Dirac) | 1014 | 57 | 2154 | 32 | 3062 | 8010 | 2 | **accepted** |
| out_pure_L2_ore | 65 | 12 | 458 | 78 | 433 | 2078 | 1 | **accepted** |
| out_pure_L3_ore | 1014 | 57 | 2241 | 284 | 2914 | 7748 | 2 | **accepted** |

* **Agreement with `check_macro.py`.** My case counts equal those of `check_macro.py` exactly. My enumeration
  differs from `verify.cases` in one respect: in the γ cases I also record the non-edges c ≁ y₁ and c′ ≁ y_N
  when y₁ or y_N is named only inside that case. This is sound, since γ is used only under ¬α ∧ ¬β.
* **Ore mode** rejects splits with c = c′. The Ore certificates have none.
* **Coverage.** I generated every pair (X, X′) of vertex orderings with d(X,X′) = k, for every block-length
  vector in {1,2,3,4}^{k+1} and every signed block permutation. I built the world of each pair from the
  definition: a vertex is a point if and only if it is an endpoint of an edge of E(X) △ E(X′). Each world
  must be implied by a certified root under one of the 4 symmetry variants. Results:
  * (L2): 1722 of 1722 instances covered;
  * (L3): 52 454 of 52 454 covered, both Dirac and Ore.

  Lengths ≥ 4 give the same worlds as length 4.
* **A pitfall in my own first coverage check.** It reported many instances as uncovered, because a segment
  of length 1 carries no sign. This is the trap that REVIEW2 R3 describes. Every sign has to be allowed for
  such a segment. With that fixed, every instance is covered. The agent's roots were correct throughout.

### C.3 Exact statement that is proved

* **(L1)** holds in every graph.
* For every graph F with δ(F) ≥ n/2: (L1) in F ⇒ (L2) in F ⇒ (L3) in F.
* The same holds for every Ore graph F, with Lemma 1′ only.

Hence (L3) holds for all Dirac and all Ore graphs. With Theorem A and Corollary B this gives a second proof
of Conjecture 7.8 and of its Ore form. It is computer-assisted, and it has the same status as the original:
a finite certificate checked by two independent programs, `check_macro.py` and mine.

### C.4 Negative controls (`thmC_negctl.py`)

* **Dropping a child.** Rejected in 422 of 424 (L2) cases and 2090 of 2105 (L3) cases. In the accepted cases
  another child already implies every case, so those are redundant children.
* **Swapping c and c′.** Rejected in 28 of 28 cases.
* **Dirac certificates checked in Ore mode.** Rejected, as they should be, since they contain c = c′ splits.
* **Removing one arrangement from a leaf chain.** Rejected in 3539 of 3539 cases.
* **Checking the (L3) leaves at level 1.** Rejected.

## D. Task 4: explicit backbite walks on concrete graphs (`replay_check.py`)

**Method.** It uses none of the agent's replay code, `verify.cases`, or `go_children`.

* **The model relation is the only semantics.** An assignment of world items to runs of the concrete X must
  reproduce X and X′. E must consist of edges of G, and NE of non-edges of G.
* **At a split** I do not enumerate cases. I search all children for one that (G, X, X′) models. Lemma 1
  holds in G, so a sound split always has one. "No modelled child" is reported as a failure.
* **At a leaf** the chain is instantiated. Every arrangement must be a Hamiltonian path of G, and every step
  must have edge distance ≤ k−1. Each step is then proved recursively, down to (L1), which is turned into
  backbites.
* **The final walk** is re-checked move by move.
* **Key-Lemma mode** uses a random non-edge uv, a random P ∋ uv in G+uv, up to 2 values of j, and all exit
  pairs. Theorem A's chain is taken from the table and checked in G, and then every (L3) step is replayed.

**Graphs.** For each graph I picked 5 ≤ n ≤ 10 at random. Starting from K_n, I deleted edges in random order,
keeping each deletion only if the condition still held. A random stopping point gives both dense graphs and
minimal ones.

| run | graphs | instances | L3 / L2 / L1 replays | splits replayed | backbites checked | failures |
|---|---|---|---|---|---|---|
| Dirac, pairs at d = 2, 3 | 2100 | 75 093 pairs | 37 293 / 84 081 / 227 233 | 14 097 | 279 820 | **0** |
| Ore, pairs at d = 2, 3 | 1800 | 61 728 pairs | 29 624 / 69 152 / 187 630 | 12 491 | 232 549 | **0** |
| Dirac, Key Lemma | 9000 | 104 760 configurations | 16 041 / 67 948 / 289 636 | 20 143 | 343 593 | **0** |
| Ore, Key Lemma | 9000 | 97 540 configurations | 14 232 / 61 289 / 264 790 | 19 320 | 316 349 | **0** |
| control: Ore graphs that are not Dirac, with the Dirac certificates | 332 | 10 935 pairs | 5051 / 12 298 / 33 338 | 2244 | 41 019 | 0 (failure possible, not forced) |
| control: graphs neither Dirac nor Ore, δ ≥ n/2 − 2, pairs | 326 | 3731 pairs | | 688 | 13 909 | **failures in 101 graphs**, as expected |
| control: same, Key Lemma | 824 | 3088 configurations | | 344 | 7217 | **failures in 41 graphs**, as expected |

(Totals for the four real runs: 136 821 pairs, 202 300 configurations, 66 051 replayed splits and 1 172 311 checked backbites.)

* **Coverage of the Key-Lemma runs** (`replay_coverage.py`, same seeds). They reach all 84 classes and all 88
  chains. 4920 of the 9000 Ore graphs are not Dirac.
* **What the controls show.** The non-Ore control fails at Lemma-1 splits ("split with no modelled child"), so
  the replay can detect an unsound split.
* **Limits.** This is a test, not a proof. The graphs are a random sample of Dirac and Ore graphs with
  n ≤ 10, and they are not exhaustive. The proof is §C.

## E. Task 5: the hierarchy conjecture and the 11 block patterns

### E.1 Block patterns and split structure (`patterns.py`, `necessity.py`)

**Depths and split counts.**
* (L2): 57 roots need no split, 7 have depth 1 and 1 has depth 2, for 12 split nodes.
* (L3): 971 roots need no split, 39 have depth 1 and 4 have depth 2, for 57 split nodes.
* The Dirac and Ore certificates have the same figures.

**The roots that carry a split** fall into these patterns, counted with my own block computation and
symmetry reduction:

* **(L2):**
  * the swap (A,C,B): 3 worlds;
  * the double reversal: 2 worlds;
  * the 2-opt lemma (A,Bᴿ,C): 3 worlds. Its generic shape (SL,FSL,FS) is the only root of depth 2, and it has
    5 split nodes.

  These are 8 worlds in 3 patterns, as claimed.
* **(L3):** 8 patterns, with world counts 9, 7, 6, 6, 6, 4, 3, 2. This matches the REPORT §6 list once I
  identify my symmetry representatives with theirs and merge the one-vertex variants. That is 43 worlds.

**Necessity, checked with my own exhaustive search over all valid arrangements.**
* Each of these 8 + 43 roots has **no** chain in R_{k−1}. Lemma 1 is really needed for them in M_{k−1}.
* The other roots close at level ≤ k−1.
* The Key-Lemma root worlds of `out_roots.pkl` need least levels 0: 41, 1: 2222, 2: 631, 3: 410. This
  matches REPORT §1. So the Key Lemma does not follow from (L2) by rearrangement alone.
* All 3304 root chains of `out_roots.pkl` pass my leaf checker at level 3.

**Caveat.** "11 patterns remain" is a statement about this calculus and this leaf rule. It is not an
intrinsic lower bound. A human proof of those 11 patterns, for all block lengths including one-vertex blocks,
together with the split-free tables (4 + 18 chains for (L2), 38 + 63 for (L3)), would give a computer-free
proof. The report's §6 says this correctly. Its explanation "each composes two (L2)-moves whose intermediate
path uses an edge that is not known" is a heuristic description. I did not check it.

### E.2 Hierarchy conjecture (§8.1): open, and its k = 4 evidence is unchecked

* For k = 2, 3 it is Theorem C (proved).
* For k = 4 the report itself says the 179-world run was "search only, not re-checked". No
  `out_pure_L4*.pkl` exists, so nobody can check it. That evidence should be called unverified.
* **Scope.** The conjecture for all k implies Conjecture 7.8 directly, because any two Hamiltonian paths have
  d ≤ n−1. So it is at least as strong as the theorem itself. The numbers of pure worlds grow super-
  exponentially (65, 1014, 23 051), so no finite computation can establish it. It needs a uniform argument,
  and "bounded split depth" has no structural support yet.
* As a research direction it is reasonable. As a conjecture in the paper it should be stated, if at all, as a
  question with the data for k ≤ 3 (proved) and k = 4 (unverified search).

### E.3 The interpolation idea (§8.2): false at k = 3

REPORT §8.2 suggests that for d(X,X′) = k "large" there is a Hamiltonian path Y with d(X,Y) < k and
d(Y,X′) < k, which "would prove connectivity from (L2) by induction on k". I tested this at vertex level
(`interp_test.py`), sampling pairs in random Dirac and Ore graphs with n = 7, 8, 9:

* **k = 2:** no such Y in 2327 of 8794 sampled Dirac pairs. This is expected, because 2-opt needs Lemma 1.
* **k = 3:** I found a counterexample. Take the 4-regular, hence Dirac, graph on 8 vertices with adjacency
  lists 0:{1,2,3,4}, 1:{0,2,4,6}, 2:{0,1,4,5}, 3:{0,5,6,7}, 4:{0,1,2,7}, 5:{2,3,6,7}, 6:{1,3,5,7},
  7:{3,4,5,6}, and the paths X = (1,2,0,4,7,6,5,3) and X′ = (1,4,0,2,5,6,7,3). Then:
  * d(X,X′) = 3;
  * among the 408 Hamiltonian paths of the graph, none is within distance 2 of both X and X′;
  * the 46 paths within distance 2 of X′ are at distance 3, 4 or 5 from X.

  `interp_witness.py` checks this on its own.
* **k ≥ 4:** no failure in 164 003 sampled pairs with k = 4…8 (Dirac and Ore, `logs/interp_*.log`). In those
  logs k = 3 interpolates in 48 029 of 48 030 sampled pairs.

So the induction "(L2) ⇒ everything by interpolation" fails at its first step (k = 3). Interpolation for
k ≥ 4 remains possible, but it would then need (L3) as its base, which brings back Theorem C. **The remark
should be dropped or corrected.**

## F. Recommendation for the paper

1. **Theorem A**, with Corollary B, **may be stated as a theorem with a proof.** Suggested form:
   > *Theorem A.* Let F be any graph and (F,u,v,P,j,c₁,c₂) a Key-Lemma configuration with exits X, X′. Then
   > there are Hamiltonian paths X = Z₀, …, Z_r = X′ of F with r ≤ 3 and |E(Z_{i−1}) ∖ E(Z_i)| ≤ 3.
   > *Corollary.* Within a class of graphs closed under adding edges and satisfying Ore's condition, (L3)
   > implies that R(G) is connected. In particular, Conjecture 7.8 is equivalent to (L3) for Dirac graphs,
   > and the Ore form to (L3) for Ore graphs.

   The proof is the 88-chain table, in the notation of `KL_piece_chains.txt`, plus the port-identification
   argument of §A.3. The paper should do three things:
   * print the table, writing the 4 refined chains with named pieces (for example K₃ = (w, K₃°)) rather than
     as unit tuples;
   * say that the table was checked by hand on samples and by two independent programs, at world level
     (`check_piece_table.py`) and at vertex level (this review's `thmA_check.py`);
   * keep the dependence on the class enumeration explicit. My vertex-level check removes the need for it,
     but a hand proof still lists the 84 classes.

   Call it "a finite, human-checkable table", not a conceptual proof.
2. **Theorem C may be stated as a computer-assisted theorem.** Use this form: (L1) holds in every graph; for
   Dirac F, and for Ore F with Lemma 1′ only, (L1) ⇒ (L2) ⇒ (L3) in F. The paper should report the size
   correctly. REPORT §4.3 says "the computer part is 69 Lemma-1 splits", which undersells it. The computer
   part is:
   * 1079 root worlds (65 + 1014);
   * 69 split nodes with 2588 cases (Dirac) or 2699 cases (Ore);
   * 3539 leaves (Dirac) or 3347 leaves (Ore), with 10 243 or 9826 leaf steps of size ≤ 2;
   * the original certificate, for comparison, has 3304 roots, 2102 splits, 86 866 leaves and about 600 000
     moves.

   So the reduction is about 25× in nodes and 30× in splits. The leaf steps are (L_{k−1})-steps, not single
   backbites. Cite both checkers (`check_macro.py` and `review/thmC_check.py`) and the replays.
3. **Correct §2.3's formula**, as in §B.
4. **Drop the interpolation remark (§8.2)**, or replace it by the counterexample of §E.3. State the hierarchy
   conjecture (§8.1) only as a question, and say that its k = 4 data is an unchecked search.
5. The existing remark "(L4)" in the paper (rem:L4) can be strengthened to (L3), citing Theorem A.

## Files

| file | purpose |
|---|---|
| `safeload.py` | restricted unpickler |
| `thmA_check.py`, `thmA_negctl.py` | Theorem A, vertex level from the definitions; negative controls |
| `calc.py` | own Lemma-1 / Lemma-1′ case enumeration, "implied", leaf rule |
| `thmC_check.py`, `thmC_negctl.py` | Theorem C certificates and coverage; negative controls |
| `replay_check.py`, `run_replays.sh`, `replay_coverage.py` | task 4 replays; `logs/replay_*.log` |
| `patterns.py`, `necessity.py` | §E.1 |
| `interp_test.py`, `interp_witness.py` | §E.3; `logs/interp_*.log` |

Reproduce, in `research-k3/review/`:
```
python3 -I thmA_check.py 15; python3 -I thmA_negctl.py; python3 -I thmC_check.py; python3 -I thmC_negctl.py
python3 -I patterns.py; python3 -I necessity.py; python3 -I interp_witness.py; ./run_replays.sh
```
The script `thmA_check.py` takes about 20 s and the replays about 10 min on 12 cores.
