# Towards a shorter proof of the Key Lemma (Kazazi, Conjecture 7.8): research report

Date: 2026-11-28. Produced by an AI research agent (Claude). No human has checked this report.
Scope: `../proof/PROOF.md` §2–§6, `../review2/REVIEW.md` (Theorem R, remark (L4)), `../paper/kazazi-backbite.tex`,
`../LEAN_STATUS.md`. Nothing outside `research-k3/` was changed. Nothing was committed. Lean was not used.

> **Status update (2026-11-28).** Theorems A and C of this report are now formalized and kernel-checked in
> Lean (`lean/Kazazi/L3/`, `lean/Kazazi/L3Cert/`; see `../LEAN_STATUS.md` and `../review-lean-l3/REVIEW.md`).
> Statements below that Lean was not run on them (§10) describe the state when this report was written.
> The committed pickles are read only through `proof/verify.py`'s restricted unpickler (`load_pickle`).
>
> **Corrections after review (2026-11-28).** An independent AI referee checked this report in
> [`review/REVIEW.md`](review/REVIEW.md). It verified Theorem A, Corollary B and Theorem C, and it found
> two errors. The original text below is kept unchanged. Each error is marked where it occurs.
>
> 1. **§2.3, second bullet.** The inclusion E(E_c) ∖ E(E_{c′}) ⊆ {g_c, g_c′} is wrong. The edge f_{c′},
>    which c′ cuts, lies in E_c but not in E_{c′}. The correct inclusion is
>    E(E_c) ∖ E(E_{c′}) ⊆ {g_c, g_c′, f_{c′}}. The bound "≤ 3" and the conclusion "(K2) follows from (L3)
>    directly" still hold. Distance 3 does occur (2310 of 4356 enumerated configurations with j = 2).
> 2. **§8.2, the interpolation idea, is false at k = 3**, even for Dirac graphs. Take the 4-regular graph
>    on {0,…,7} with neighbourhoods 0:{1,2,3,4}, 1:{0,2,4,6}, 2:{0,1,4,5}, 3:{0,5,6,7}, 4:{0,1,2,7},
>    5:{2,3,6,7}, 6:{1,3,5,7}, 7:{3,4,5,6}, and the paths X = (1,2,0,4,7,6,5,3) and
>    X′ = (1,4,0,2,5,6,7,3). Then d(X,X′) = 3. Of the 408 Hamiltonian paths of the graph (up to reversal),
>    none is within distance 2 of both X and X′. The 46 paths within distance 2 of X′ are at distance 3,
>    4 or 5 from X. So (L3) does not follow from (L2) by interpolation. Checked by
>    `review/interp_witness.py`. The review found no failure for 4 ≤ k ≤ 8 in 164 003 sampled pairs, so
>    interpolation from (L3) upwards is not ruled out.
>
> Also noted by the review, not an error: "the computer part is 69 Lemma-1 splits" (§4.3) understates the
> size. The computer part is 1079 root worlds, 69 split nodes with 2588 (Dirac) or 2699 (Ore) cases,
> 3539 or 3347 leaves, and 10 243 or 9826 leaf steps. The k = 4 data of §8.1 is an unchecked search: no
> certificate was kept.

## Summary

| question | answer |
|---|---|
| Does a human proof of the Key Lemma follow from this work? | **No.** It is reduced to (L3) below, and (L3) is still computer-assisted. |
| Is (L4) a genuine human route? | (L4) implies the Key Lemma in three lines (§2.1). But (L4) is not easier than the Key Lemma, and **(L3) already suffices** (Theorem A). |
| What is new and proved? | **Theorem A** (§3): in every graph, without any degree condition, the two exits of every Key-Lemma configuration are joined by at most 4 Hamiltonian paths, consecutive ones differing in at most 3 edges. The proof is a table of 88 short chains, one or two per class. A human can check it; it was also checked by machine against all 3304 worlds. |
| Consequence | **Corollary B**: Conjecture 7.8 and its Ore form follow from (L3) for Ore graphs. The step "(L3) ⇒ Key Lemma" uses no Lemma 1 at all. |
| New computer part | **Theorem C** (§4): (L1) ⇒ (L2) ⇒ (L3) by derivations with **12 + 57 = 69 Lemma-1 splits**. The original proof uses 2102 splits, 88 968 nodes and about 600 000 moves. The derivations are checked by `check_macro.py`, which checks splits with the case enumeration of `../proof/verify.py`. |
| Tests | Every derivation was replayed as explicit backbite walks on concrete graphs, for every Dirac and every Ore graph with n ≤ 9 (§5). There were no failures. |
| Remaining obstacle | A human proof of (L3), precisely of the 3 + 8 block patterns listed in §6. The hardest is the 2-opt lemma (A,B,C) → (A,Bᴿ,C). |

Notation: F is a graph on n vertices. A Hamiltonian path is identified with its reversal. X ≈ X′ means that X and X′
are in the same component of R(F). For Hamiltonian paths X, X′ of F, the *edge distance* is d(X,X′) := |E(X) ∖ E(X′)|.
This equals |E(X′) ∖ E(X)|.

> **(L_k)** in F: any two Hamiltonian paths X, X′ of F with d(X,X′) ≤ k satisfy X ≈ X′.

"Dirac" means δ ≥ n/2. "Ore" means d(x)+d(y) ≥ n for all distinct non-adjacent x, y.

---------------------------------------------------------------------------------------------------

## 1. Certificate data (task 2)

Script: `certstats.py` (log `logs/certstats_dirac.log`). It reads the pickles only through `verify.Restricted`.

| quantity | value |
|---|---|
| root worlds | 3304, of which 3282 are distinct |
| orbits of root worlds under reversal of X, reversal of X′, and X ↔ X′ (the claim is invariant under these) | 2840 |
| edge distance d(X,X′) of the root worlds | 0: 41, 1: 150, 2: 429, 3: 1320, 4: 1364 (never more than 4, as the paper's remark says) |
| "block patterns" of the roots: X′ as a signed permutation of the maximal blocks common to X and X′, up to symmetry | 225 (378 without the X ↔ X′ symmetry). By distance: 1, 3, 16, 79, 126 |
| maximal split depth | 3 (2100 / 1014 / 189 / 1 roots of depth 0 / 1 / 2 / 3) |
| split nodes | 2102. Pair (c,c′): both ends of Y 1356; one end of Y and a point 371; c = c′ 229; two inner points 146. Ordering Y: Y = X 1723, Y = X′ 314, other 65 |
| cases per split | 1 to 147 (median 36) |
| leaves | 86 866, with 0 to 15 moves (mode 7). By edge distance of the leaf world: 0: 41, 1: 216, 2: 2974, 3: 25 312, **4: 58 323** |

What the data say:

* **The trees are wide, not deep.** Depth is at most 3, but one split has up to 147 cases. These cases are the
  positions of the crossing pair of Lemma 1 together with the length sub-cases of the segments involved. Most of the
  86 866 leaves are worlds at edge distance 3 or 4, and each is closed by its own explicit chain of up to 15
  backbites.
* **The certificate has no small set of lemma schemas in its own terms**: there are 225 block patterns and 2840
  orbits. The 84 classes collapse to **46 orbits** under the symmetries of the claim (`class_orbits.py`). The mirror
  principle does not act on classes: it maps a backbite at p₁ to a backbite at pₙ, and the Key Lemma only has moves
  at p₁.
* **A few schemas cover everything once one changes the leaf rule.** If a leaf may use any step of edge distance ≤ k
  between Hamiltonian paths built from known edges, the schemas are the statements (L_k) themselves (§2–§4):
  * *no* root world needs a split;
  * every root world closes with steps of size ≤ 3 (`macro_roots.py`, `logs/macro_roots_dirac.log`):
    least k = 0: 41, 1: 2222, 2: 631, 3: 410, 4: 0;
  * every one of the 2102 split nodes of the original certificates is also closed this way, without its split.

## 2. (L4) and the Key Lemma (task 1)

### 2.1 The precise implication

**Proposition 2.1.** Let F be any graph and let 𝔠 = (F,u,v,P,j,c₁,c₂) be a Key-Lemma configuration
(`../review2/REVIEW.md` §1a). Put X = E_{c₁}(P) and X′ = E_{c₂}(P′). Then X and X′ are Hamiltonian paths of F with
d(X,X′) ≤ 4. Hence **(L4) in F implies the Key Lemma in F**. With Proposition 4 and the induction of PROOF.md §4,
**(L4) for all Dirac (resp. Ore) graphs implies Conjecture 7.8 (resp. its Ore form).**

*Proof* (paper, Remark "a local reformulation"; checked again here).
* E(X) ⊆ (E(P) ∖ {e}) ∪ {g₁, g₁′}, where g₁, g₁′ are the new junctions of the exit.
* E(P′) = E(P) − h + p₁p_j with h = p_{j−1}p_j, because j ≠ m+1 gives h ≠ e.
* E(X′) ⊇ E(P′) ∖ {e, f₂}, where f₂ is the edge of P′ cut by c₂.

So E(X) ∖ E(X′) ⊆ {g₁, g₁′, h, f₂}. Both X and X′ avoid e, so they are paths of F. The converse ("the theorem
implies (L4)") is trivial. ∎

### 2.2 Why (L4) is not an easier target

* **(L4) contains every Key-Lemma world** and more. Under the decomposition of §4.1, (L4) consists of 23 051 "pure"
  worlds, against 3304 root worlds. At the block level (blocks of ≥ 2 vertices) it has **368 patterns**, and 26 of
  them are not rearrangements of (L3)-steps (`block_level.py`).
* **Vertex-level tests of (L4) prove nothing for n ≤ 9.** R(F) is connected for every Dirac graph with n ≤ 9, so
  every statement of the form "X ≈ X′" is automatically true there. Only tests of *derivations* (explicit walks)
  carry information. §5 does that.
* What the computation shows instead: **(L3) suffices** (Theorem A), and (L3) is smaller than (L4): 1014 pure worlds
  and 47 block patterns, against 23 051 and 368.

### 2.3 Elementary pieces that are fully human

* **(L1) holds in every graph.** Let d(X,X′) = 1, X = (A,B), with A|B the removed edge. Then X′ is (Aᴿ,B), (A,Bᴿ)
  or (B,A). These are a backbite at first(A) with target first(B), a backbite at last(B) with target last(A), and a
  rotation (F2), which is available because the ends of X are adjacent. Degenerate cases, where a block has one
  vertex, give X′ = X.
* **Two exits of the same P differ in ≤ 3 edges.** Write E(E_c(P)) = E(P) − e − f_c + {g_c, g_c′}. Then
  E(E_c) ∖ E(E_{c′}) ⊆ {g_c, g_c′}. So (K2) follows from (L3) directly, without the Key Lemma.
  *[Correction 2026-11-28: the inclusion is wrong. The correct set is {g_c, g_c′, f_{c′}}, where f_{c′}
  is the edge cut by c′. The bound ≤ 3 and the conclusion stand. See the note at the top.]*
* **An end exit is within distance 3 of every exit of P′.** E₀(P) = P − e + p₁v, so
  E₀(P) ∖ E_{c₂}(P′) ⊆ {p₁v, h, f₂}. The same holds for Eₙ, and symmetrically for P′. This is one human sub-case of
  Theorem A. It does not cover all configurations, because exits need not exist in the convenient positions (§7).

## 3. Theorem A: the Key Lemma follows from (L3), with no degree condition

**Theorem A.** Let F be any graph and 𝔠 a Key-Lemma configuration with exits X = E_{c₁}(P) and X′ = E_{c₂}(P′).
Then there are Hamiltonian paths X = Z₀, Z₁, …, Z_r = X′ of F with r ≤ 3 and d(Z_{i−1}, Z_i) ≤ 3 for all i.

**Corollary B.** Let 𝒢 be a class of graphs closed under adding edges. Suppose every G ∈ 𝒢 satisfies (L3), and
d(x)+d(y) ≥ n for every non-adjacent pair x, y of G. Then R(G) is connected for every G ∈ 𝒢. In particular:

* **Conjecture 7.8 follows from (L3) for Dirac graphs;**
* **the Ore form follows from (L3) for Ore graphs.**

*Proof of B.*
* Theorem A and (L3) give the Key Lemma. (K2) follows from the Key Lemma, or directly as in §2.3.
* Lemma 3 (exits exist) uses Lemma 1′ only for the pair (v,u).
* Proposition 4, Lemma 2 and the induction on non-edges (PROOF.md §4) are unchanged. ∎

*Proof of A.* The proof is a finite table, `tables/KL_piece_chains.txt`, made by `piece_level.py` and
`piece_refine.py`. Every configuration has a class (k; e, cw, c₁, c₂): P is cut into k ≤ 5 pieces K₁,…,K_k at the
marked boundaries. There are 84 classes; REVIEW §1a lists them by hand, and Lean's `classList_complete` checks the
list. Every hypothesis H0–H3 is an adjacency between **end vertices of pieces**. Treat each piece as one unit with
two ports, its first and its last vertex. A *piece-level arrangement* is a signed permutation of the pieces in which
every junction is a known adjacency, meaning a hypothesis or a junction of X or of X′. In every configuration of
the class, such an arrangement is a Hamiltonian path of F.

* **80 classes.** X and X′ are joined by a chain of piece-level arrangements with steps of ≤ 3 changed junctions.
  Profiles:
  * 22 classes: all steps of size ≤ 1;
  * 32 classes: exactly one (L2)-step, the other steps of size ≤ 1;
  * 26 classes: exactly one (L3)-step, the other steps of size ≤ 1.

  A chain has at most 4 arrangements.

  *Example: class 0 = (3; 1, 2, 0, 0)*, the example of PROOF.md §5. P = (K₁,K₂,K₃), u = last(K₁),
  v = first(K₂), w = first(K₃). Then X = E₀(P) = (K₁ᴿ,K₂,K₃) and X′ = E₀(P′) = (K₂,K₁ᴿ,K₃). The table entry is the
  single (L2)-step X → X′. The two junctions of X′ that X lacks are u–last(K₂) and p₁–w. They are the hypotheses
  u ~ last(K₂) (from c₂ = 0) and p₁ ~ w (from the move). So d(X,X′) = 2. The original certificate needs a Lemma-1
  split here, followed by up to 6 backbites per case.
* **4 classes** (60, 61, 82, 83, all with k = 5) have no piece-level chain. Split on the length of the piece
  K_{cw+1}, which starts at the move target w:
  * |K_{cw+1}| = 1: a piece-level chain of 3 arrangements, with the two ports of that piece identified;
  * |K_{cw+1}| ≥ 2: split off its first vertex w as a separate unit. This gives a chain of 4 arrangements.

*Why one chain covers every shape of the class.* If a piece has one vertex, its two ports are the same vertex. Then
every known junction stays a known edge, and an arrangement can only lose distance; it cannot gain any. The internal
edges of the pieces are common to all arrangements, so the junction distance bounds d(·,·) at vertex level. No
degree condition is used anywhere in Theorem A. ∎

Checks of Theorem A:
* `check_piece_table.py` specialises the table to the item level for **every one of the 3304 root worlds**. It then
  checks each resulting chain with the leaf checker of `check_macro.py`: start X, end X′, every junction known,
  every step ≤ 3. All 3304 pass.
* `check_macro.py` independently checks the per-world chains of `out_roots.pkl`: 3304 roots, 10 168 steps, maximum
  step 3. Each root chain has at most one step of size 3, or at most two of size 2 (`logs/roots_chains.log`).
* Up to the symmetries of the claim, the 88 chains reduce to 46 class orbits. A reader can check each chain by hand:
  check that every junction is a hypothesis, and count the changed junctions.

## 4. Theorem C: (L1) ⇒ (L2) ⇒ (L3) with 69 applications of Lemma 1

### 4.1 Pure worlds (human lemma)

**Lemma 4.1 (pure cover).** Let X, X′ be Hamiltonian paths of a graph with d(X,X′) = k.
* Cut X into its maximal runs that X′ traverses contiguously and in one direction. There are exactly k+1 of these
  *blocks*, and X′ is a signed permutation of the blocks that breaks all k junctions of X.
* Name the ends of the blocks that are endpoints of a junction of X or of X′.

Then (F, X, X′) is a model of one of the worlds produced by `pure.pure_worlds(k)`:
* items: the named ends and the unnamed interiors of the blocks;
* facts: the junctions of X′ and nothing else; there are no non-edges.

The model may need the claim's symmetries: reversal of X, reversal of X′, and exchange X ↔ X′.

*Proof.* By maximality the blocks are well defined, and two consecutive blocks are not glued in X′. A block has 1,
2 or ≥ 3 vertices, which gives the shapes X, FL, FSL; with one named end the shapes are F, FS or L, SL; with none,
S. The generator enumerates all signed permutations and all shapes, and the claim is invariant under the three
symmetries. ∎

Counts: (L2) has 65 pure worlds and 17 patterns. (L3) has 1014 pure worlds and 147 patterns. (L4) has 23 051 pure
worlds and 1843 patterns. These patterns distinguish one-vertex blocks. `replay.py` tests the lemma on every pair it
replays: 39.7·10⁶ pairs, §5. It always finds the pure world of the pair in the certified list.

### 4.2 The macro calculus M_k

Worlds, models and Lemma-1 splits are exactly as in PROOF.md §6. The splits are checked with `verify.cases`. Only
the leaf rule changes:

> **leaf of level k**: a chain X = Z₀, …, Z_r = X′ of *valid* arrangements, consecutive ones at junction distance ≤ k.
> An arrangement is valid when each of its junctions is a known point–point edge, or a port-level junction of X or of
> X′.

*Soundness.* In every model a valid arrangement is a Hamiltonian path. Junction distance bounds edge distance, so a
step is an instance of (L_k) in the model graph, which is Dirac (resp. Ore). Splits are sound by REVIEW §1b.

### 4.3 Results

| statement | pure worlds | closed with no split | needing Lemma 1 | split nodes | cases | leaves / leaf steps |
|---|---|---|---|---|---|---|
| (L2) in M₁ (Dirac) | 65 | 57 | 8 (depth 1: 7, depth 2: 1) | **12** | 434 | 477 / 2233 |
| (L3) in M₂ (Dirac) | 1014 | 971 | 43 (depth 1: 39, depth 2: 4) | **57** | 2154 | 3062 / 8010 |
| (L2) in M₁ (Ore, Lemma 1′) | 65 | 57 | 8 | 12 | 458 | 433 / 2078 |
| (L3) in M₂ (Ore, Lemma 1′) | 1014 | 971 | 43 | 57 | 2241 | 2914 / 7748 |

(`run_pure.py`, logs `logs/pure_L{2,3}{,_ore}.log`. Checked by `check_macro.py` and `check_macro.py --ore`, logs
`logs/check_macro_*.log`. Certificates are in `out_pure_L*.pkl`.)

**Theorem C** (computer-assisted). For Dirac graphs and for Ore graphs, (L2) holds and (L3) holds. With Theorem A and
Corollary B this is a **second proof of Conjecture 7.8 and of its Ore form**. Its computer part is 69 Lemma-1 splits.
The original part is 2102 splits and 88 968 nodes.

How large the non-split part is, where blocks of ≥ 2 vertices are units (`block_level.py`, `accounting.py`):

| | block patterns | patterns closed by one shape-independent chain of smaller steps | pure worlds covered by those chains | other pure worlds closed without a split | pure worlds needing Lemma 1 |
|---|---|---|---|---|---|
| (L2) | 8 | 4 | 39 | 18 | 8 |
| (L3) | 47 | 38 | 908 | 63 | 43 |
| (L4) (for comparison) | 368 | 342 | not computed | 22 872 of 23 051 pure worlds close with no split | 179, each closed by one split (§5.3) |

## 5. Tests on concrete graphs (task 3)

### 5.1 What is replayed

`replay.py` turns the derivations into **explicit backbite walks** in a concrete graph G, and re-checks every move as
a legal backbite in Kazazi's sense (k ≥ 3, paths up to reversal):

* **pairs mode.** For a pair at distance 2 or 3, find its pure world (Lemma 4.1) and find a model of the certified
  world by brute force. Then replay:
  * at a split, compute the concrete Y, c, c′, check that Lemma 1 (Ore: Lemma 1′ or c ~ c′) holds in G, and
    continue in a child that has a model;
  * at a leaf, check that every arrangement is a Hamiltonian path of G and that every step has the claimed size.
    Join the steps recursively, down to (L1).
* **kl mode.** For a Key-Lemma configuration (enumerated as in `../proof/exhaustive_small.py`), concretise its root
  chain and replay every (L3), (L2) and (L1) step as above.

### 5.2 Results

All runs ended with "all replayed": no failure, no unmatched case, no illegal move.

| run | graphs | mode, sample | instances replayed | L2/L3 replays | Lemma-1 splits replayed | backbites checked |
|---|---|---|---|---|---|---|
| dirac7pairs | 29 | pairs at distance 2-3, all paths X | 5826606 | 11541722 | 1411228 | 23477780 |
| dirac8pairs | 424 | pairs at distance 2-3, 40 random X per graph | 5777387 | 11421658 | 1757087 | 25951767 |
| dirac9pairs | 1165 | pairs at distance 2-3, 8 random X per graph | 7520788 | 15613790 | 2585736 | 36447820 |
| ore5pairs | 5 | pairs at distance 2-3, all paths X | 4296 | 6252 | 0 | 11856 |
| ore6pairs | 21 | pairs at distance 2-3, all paths X | 184922 | 331376 | 22634 | 655691 |
| ore7pairs | 68 | pairs at distance 2-3, all paths X | 7534422 | 14794728 | 1822746 | 30294249 |
| ore8pairs | 503 | pairs at distance 2-3, 20 random X per graph | 3411648 | 6741673 | 1042758 | 15354061 |
| ore9pairs | 4942 | pairs at distance 2-3, 3 random X per graph | 9461075 | 19498601 | 3230958 | 45791865 |
| dirac7kl | 29 | Key-Lemma configurations, all P | 3070228 | 206408 | 206408 | 9731170 |
| dirac8kl | 424 | Key-Lemma configurations, 3 random P per (u,v) | 1059683 | 167478 | 141505 | 3713987 |
| dirac9kl | 1165 | Key-Lemma configurations, 1 random P per (u,v) | 2155639 | 557963 | 434539 | 8776607 |
| ore7kl | 68 | Key-Lemma configurations, all P | 5024174 | 348382 | 348382 | 15502755 |
| ore8kl | 503 | Key-Lemma configurations, 2 random P per (u,v) | 815956 | 130347 | 109844 | 2857200 |
| ore9kl | 4942 | Key-Lemma configurations, 1 random P per (u,v) | 7813767 | 1984213 | 1575696 | 31036805 |
all chunks finished with "all replayed"

Graph counts: Dirac n = 7, 8, 9: 29, 424, 1165 (all connected graphs with δ ≥ ⌈n/2⌉). Ore n = 5…9: 5, 21, 68, 503, 4942 (39, 79, 3777 of those on n = 7, 8, 9 are not Dirac).

* The configuration counts for Dirac n = 7 (3 070 228) and Ore n = 7 (5 024 174) are equal to those of the
  author's exhaustive tests T4 and `ore_tests.py`. So kl mode enumerates the same configurations.
* In total, **39.7 million pairs** at distance 2–3 and **19.9 million Key-Lemma configurations** were turned into
  explicit, re-checked backbite walks. Every Dirac and every Ore graph with n ≤ 9 occurs. The sampling: exhaustive
  for n ≤ 7; random paths per graph (or per non-edge) for n = 8, 9.

(The logs are in `logs/parts/*.log`. `logs/replay_summary.log` adds them up. Graph lists: `graphs/dirac*.g6` from
`geng -c -d⌈n/2⌉ n`, and `graphs/ore*.g6` filtered from `geng -c n`; the counts are below.)

### 5.3 The pure (L4) worlds (data point only, not used in any proof)

`run_pure_L4_rest.py` (log `logs/pure_L4_rest.log`) took the 179 pure (L4) worlds that do not close with (L3)-chains
alone. **All 179 close with one Lemma-1 split each**, with (L3)-chain leaves: 179 split nodes, depth 1. So (L3) ⇒ (L4)
in M₃ as well. This run was found by search and **not** re-checked by `check_macro.py`. It is not needed for any
result above.

## 6. The remaining obstacle, precisely

**A computer-free proof of Conjecture 7.8 (and of the Ore form) is equivalent, by Theorem A and Corollary B, to a
human proof of (L3) for Dirac (Ore) graphs.** The computation says how much of (L3) is routine:

* **Rearrangement** (no degree condition, finite tables a human can check). For (L2): 4 block chains and 18
  item-level chains. For (L3) from (L2): 38 block chains and 63 item-level chains.
* **Genuinely uses Lemma 1.** These are the obstacle:
  * (L2): 3 block patterns in 8 shape worlds, with 12 splits:
    * the **2-opt lemma** (A,B,C) → (A,Bᴿ,C); its general shape needs depth 2 and 5 splits;
    * the **block swap** (A,B,C) → (A,C,B);
    * the **double reversal** (A,B,C) → (A,Bᴿ,Cᴿ).
  * (L3) from (L2): 8 block patterns in 43 shape worlds, with 57 splits. X′ = (A,Bᴿ,D,C) [9 worlds],
    (B,A,D,C) [7], (A,Bᴿ,Cᴿ,Dᴿ) [6], (Aᴿ,Bᴿ,D,C) [6], (A,Bᴿ,Cᴿ,D) [6], (A,C,Bᴿ,D) [4], (D,C,B,A) [3],
    (A,C,B,D) [2]. Each of these composes two (L2)-moves whose intermediate path uses an edge that is not known.

REVIEW §2 already gives a human proof of the 2-opt lemma except for one case: the crossing pair inside the reversed
block. That case is exactly the depth-2 world above. The transposition lemma (PROOF.md §6) is one of the 8 (L2)
worlds. A human proof of the 11 patterns would complete a computer-free proof. Each split has 16 to 75 machine cases,
which are the positions of the crossing pair and the lengths of the segments. A human write-up would have to group
them into a handful of position classes, as in the transposition lemma.

## 7. What failed, and why

* **A uniform human argument for Theorem A.** The aligned-exit idea of §2.3 settles every configuration in which P
  or P′ has an end exit, or in which some exit of P and some exit of P′ cut the same edge (or cut h, or the new edge
  p₁p_j). It does not settle the rest: an exit may be the only one of its path. The machine chains there pass through
  Hamiltonian paths that are not exits. I found no case-free argument. The table of §3 is the honest replacement.
* **Piece-level chains for all classes.** Classes 60, 61, 82, 83 need the target vertex w split off its piece, plus a
  separate one-vertex case (§3).
* **Only (L2) as the leaf rule.** 410 root worlds need an (L3)-step without splits, so the Key Lemma does not follow
  from (L2) by rearrangement alone.
* **(L2) or (L3) by rearrangement alone.** This is impossible: 8 and 43 pure worlds need Lemma 1.
* **Lemma schemas read off the original certificates.** These are too fragmented: 225 patterns, 2840 orbits, and
  splits with up to 147 cases. The compression comes from changing the leaf rule, not from mining the old trees.
* **The mirror principle as a symmetry of the 84 classes.** It does not act on them (§1). The symmetries of the claim
  give 46 orbits.
* **Vertex-level testing of (L_k) itself.** It is vacuous for n ≤ 9, because R(G) is connected there (§2.2).

## 8. Conjectures, with evidence

1. **Hierarchy conjecture.** For every k ≥ 2, (L_{k−1}) and Lemma 1 imply (L_k) with bounded split depth. That is,
   every pure (L_k) world closes in M_{k−1}.
   *Evidence:* proved for k = 2, 3 (Theorem C). For k = 4, 22 872 of the 23 051 pure worlds close with no split.
   The other 179 close with one split each (§5.3, search only, not re-checked). The split depth so far is 2, 2, 1
   for k = 2, 3, 4.
2. **Most of (L_k) is rearrangement.** The share of block patterns that close by a chain of smaller steps through
   paths made of known edges grows with k: 4/8, 38/47, 342/368 for k = 2, 3, 4.
   *Evidence:* `block_level.py`. If this persisted, it would point to an interpolation argument: for d(X,X′) = k
   large, there is a Hamiltonian path Y with d(X,Y) < k and d(Y,X′) < k. That would prove connectivity from (L2) by
   induction on k, without Proposition 4. **I did not test this at vertex level.**
   *[Correction 2026-11-28: this is false at k = 3, even for Dirac graphs. The review found an
   8-vertex counterexample, given in the note at the top. So the induction fails at its first step.]*

## 9. Files

| file | purpose |
|---|---|
| `common.py` | loading through `verify.Restricted`, block patterns, symmetry canonical forms |
| `certstats.py` | §1 statistics |
| `arr.py`, `macro_roots.py`, `roots_chains.py` | valid arrangements, R_k connectivity, root chains (`out_roots.pkl`) |
| `piece_level.py`, `piece_refine.py`, `check_piece_table.py`, `class_orbits.py` | Theorem A: table, refinement, check against all 3304 roots, orbits |
| `pure.py`, `search.py`, `run_pure.py` | pure (L_k) worlds, macro-calculus search, Theorem C certificates (`out_pure_L*.pkl`) |
| `check_macro.py` | independent checker (leaves by its own code, splits by `verify.cases`) |
| `block_level.py`, `accounting.py`, `split_stats.py`, `pure_L4_depth0.py`, `run_pure_L4_rest.py` | §4.3, §6, §8 data |
| `replay.py`, `run_tests.sh` | §5 concrete replays |
| `dump_tables.py`, `tables/` | readable tables: `KL_piece_chains.txt` (Theorem A), `L2_derivations.txt`, `L3_split_derivations.txt` |
| `logs/` | all outputs |

Reproduce (in `research-k3/`, about 3 min plus the tests):
```
python3 certstats.py; python3 macro_roots.py; python3 roots_chains.py
python3 run_pure.py 2 3; python3 run_pure.py 3 2; python3 run_pure.py 2 3 --ore; python3 run_pure.py 3 2 --ore
python3 check_macro.py; python3 check_macro.py --ore; python3 check_piece_table.py
python3 piece_level.py -v; python3 piece_refine.py; python3 class_orbits.py; python3 block_level.py; python3 accounting.py
sh run_tests.sh          # §5, about 2 h on 10 cores; geng from nauty for graphs/
```

## 10. Caveats

* Theorem C's derivations were found by my search (`search.py`, which uses `prover2.go_children` to make the
  children). They were checked by `check_macro.py`, which uses the author's clean-room `verify.cases` for splits and
  its own leaf checker. The first referee's checker and Lean were **not** run on them. A conceptual error shared by
  `go_children` and `verify.cases` would not be caught by `check_macro.py`. It would have to survive §5, where
  derivations become explicit walks on all Dirac and Ore graphs with n ≤ 9.
* Theorem A rests on REVIEW's class enumeration. Its "one chain per class" argument (port identification) is written
  out above, and `check_piece_table.py` confirms it on all 3304 shape worlds.
* "Human-checkable" in §3 means a finite table that a person can verify by hand, line by line. It does not mean a
  conceptual proof.
