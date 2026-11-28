# Second hostile review of the computer-assisted proof of Kazazi's Conjecture 7.8

Reviewed object: `../proof/PROOF.md` (sections 1–6, plus 9.2), `../proof/certs/` (Dirac certificates),
`certs_ore/` in the author's working directory (Ore certificates; **not** in
this repository when reviewed; since copied to `../proof/certs_ore/`), and the code behind the reduction (`../proof/gen_lemmas.py`, `prover.py`).
I read `../referee/REPORT.md` only after I had done items (a)–(d) below.
Date: 2026-11-27. Produced by an AI reviewer (Claude). No human has checked this review.

## Verdict

| item | subject | verdict |
|---|---|---|
| 1a | Reduction of the Key Lemma to finitely many worlds (PROOF.md §5) | **CORRECT.** A complete proof is given below (Lemmas R1–R4). One step (R4) is a finite computation, done here by new code that does not use `gen_lemmas.py`. No configuration is missed. |
| 1b | Soundness of the calculus (moves, splits, extra non-edges, named ends, "known adjacent") | **CORRECT.** Proof below. A robustness gap in `verify.py` (it would accept a *cyclic* certificate) does not affect the result, because the first referee's checker enforces well-foundedness and accepts every certificate. |
| 1c | Exits, mirror principle, Proposition 4, induction, base case | **CORRECT**, including n ≤ 2 and the case "no Hamiltonian path", which cannot occur under the hypothesis. |
| 1d | Statement fidelity | **CORRECT.** The theorem proved is Conjecture 7.8 as Kazazi states it: backbite with 3 ≤ k ≤ n, paths up to reversal. |
| — | Ore-type strengthening (PROOF.md §9.2) | **CORRECT, with a repository defect.** The Ore certificates pass the author's `verify.py --ore` and also a new Ore-mode version of the first referee's checker. But `certs_ore/` and the Ore scripts are not in this repository, so the claim cannot be reproduced from `math-results`. |

**Overall: I found no mathematical error and no gap.** Conjecture 7.8 is proved, conditional on the
correctness of the certificate checkers, as before. The checkers are two independent Python
implementations that agree on every count. In addition:

* the reduction (§5) now has a full proof. Its finite part is checked by code that does not use the
  author's generator;
* the Ore-type theorem has been checked by a second, independent checker.

What the result still lacks: a human-readable proof of the Key Lemma, a proof-assistant check of
the certificates (`lean/Kazazi/` currently contains `Defs`, `Basic`, `Lemma1`, `Complete`, `Exits` and `Reduction`.
I did not assess them, and there is no `LEAN_STATUS.md` yet), and human refereeing.

The paper written from this review is `../../papers/kazazi/kazazi-backbite.tex` (it builds with
tectonic, 12 pages).

### New computations in this directory

| file | what | result (`logs/`) |
|---|---|---|
| `reduction_check.py` | Independent check of §5, written from the definitions in §2–§3 only. It does not import `gen_lemmas`, `prover*` or any referee code. For every abstract configuration (n, m, j, c_1, c_2) with 3 ≤ n ≤ 17, it builds the world at vertex level and finds a certified root world that it implies. Roots are read from the pickles with a restricted unpickler. | 192 712 configurations (68 000 impossible ones skipped), **all covered**, for both `certs/` and `certs_ore/`. At most 13 items. Coverage is stable from n = 13 on. |
| `checker_ore.py` | The first referee's `checker.py` with one change: the split rule is replaced by Lemma 1′ (Ore). | `certs_ore/`: **all nodes accepted**, 3304 roots, 2051 splits, 91 768 cases, 581 295 moves. These counts match `verify.py --ore` exactly. Negative control: it **rejects** the Dirac certificates, which use c = c′. |
| `../referee/checker.py` re-run | The first referee's checker on the current `certs/`. | All 88 968 nodes accepted, as reported before. `verify.py --roots` also passes: 3304/3304. |
| `transposition_test.py` | Replays, move by move, the human proof of the adjacent-transposition lemma (PROOF.md §6) on random Dirac graphs, 6 ≤ n ≤ 14. | 3 × 4000 trials, all five cases of the proof occur, every move is a legal backbite. |
| sharpness runs (`bb -a`, in the author's working directory, not published) | R(G) for all connected graphs with small minimum degree. | See Part 2. |

---

## 1a. The reduction of §5: statement and complete proof

### Setting

A **configuration** is 𝔠 = (F, u, v, P, j, c₁, c₂) where:

* F is a graph on n vertices with δ(F) ≥ n/2, and u ≁ v in F;
* P = (p₁,…,p_n) is a Hamiltonian path of J = F + uv, with u = p_m and v = p_{m+1} (1 ≤ m ≤ n−1);
* 2 ≤ j ≤ n, j ≠ m+1, and p₁ ~ p_j in F;
* c₁ ∈ [0,n] ∖ {m} is an exit index of P;
* P′ = (p_{j−1},…,p₁,p_j,…,p_n) is written in this orientation, and m′ is the index with
  {p′_{m′}, p′_{m′+1}} = {u, v}. So m′ = m if j ≤ m, and m′ = j−1−m if j > m+1, in which case
  p′_{m′} = v.
* c₂ ∈ [0,n] ∖ {m′} is an exit index of the sequence P′ with respect to the roles
  (ū, v̄) := (p′_{m′}, p′_{m′+1}). That is, with these names, c₂ satisfies the conditions of §2,
  and E′ := E_{c₂}(P′) is given by the formula of §2.

By the mirror principle, when j > m+1 the exits of P′ in its canonical orientation are exactly the
reversals of the paths E_{c₂}(P′). Reversal does not change a vertex of R(F), so the Key Lemma
(every exit of P is ≈_F to every exit of P′) is the statement **X := E_{c₁}(P) ≈_F X′ := E_{c₂}(P′)
for every configuration.**

I checked the case j > m+1 by substitution. Write p̄_i = p′_{n+1−i}. Then E_{n−c}(P̄) with the
canonical roles requires u ~ p̄_{n−c} = p′_{c+1} and (c = 0 or v ~ p̄_{n−c+1} = p′_c). These are
exactly the conditions for c < m′ with (ū, v̄) = (v, u), and the two paths are reversals of each
other. The case c > m′ is the same.

**Hypotheses of 𝔠.** These are the following facts about F:

* H0: the pairs of consecutive vertices of P other than (u,v) are edges;
* H1: p₁ ~ p_j;
* H2: the exit conditions of c₁. For c₁ < m: v ~ p_{c₁+1}, and u ~ p_{c₁} if c₁ ≥ 1. For c₁ > m:
  u ~ p_{c₁}, and v ~ p_{c₁+1} if c₁ ≤ n−1;
* H3: the exit conditions of c₂, the same formulas in P′ with (ū, v̄);
* H4: u ≁ v.

H0–H3 imply that consecutive vertices of X and of X′ are adjacent, because X and X′ are
Hamiltonian paths of F (§2).

**Named vertices and items.** Let N(𝔠) be the set consisting of u and v together with every vertex
that occurs in H1, H2 or H3. The *points* of 𝔠 are the elements of N(𝔠). The *segments* are the
maximal runs of consecutive vertices of P that contain no point. The *world* W(𝔠) consists of:

* the item sequence of X, with every segment oriented as in X;
* the item sequence of X′, with each segment given a sign: + if it is traversed in X′ in the same
  direction as in X, − otherwise;
* E(𝔠): the pairs of points that are adjacent by H0–H3, or consecutive in X or in X′;
* N(𝔠) = {uv}.

A **model** of a world (PROOF.md §5) is a graph F′ with δ(F′) ≥ |F′|/2, a vertex for each point
and a non-empty vertex sequence for each segment, such that:

* the concatenations X, X′ are Hamiltonian paths of F′, where a segment with sign − is reversed in X′;
* the pairs in E are edges, and the pairs in N are non-edges.

If a segment has length 1, its sign is immaterial.

### Lemma R1 (segments are never cut)

Every segment S of 𝔠 is a run of consecutive vertices of X and of X′. In each of them it is
traversed entirely forward or entirely backward (with respect to P).

*Proof.* Call "boundary b" the gap between p_b and p_{b+1} (1 ≤ b ≤ n−1). A run of consecutive
vertices of P *crosses* b if it contains both p_b and p_{b+1}.

* X is obtained from P by reversing the block between the boundaries m and c₁ (§2), so a run that
  crosses neither m nor c₁ is a run of X, traversed in one direction.
* P′ reverses the block before boundary j−1, so a run not crossing j−1 is a run of P′.
* X′ reverses a block of P′ between the P′-boundaries m′ and c₂. P′-boundary m′ is the gap between
  u and v, which is P-boundary m. A P′-boundary t ≠ j−1 is the P-boundary j−1−t if t < j−1, and t
  if t > j−1; call this c₂\*. The P′-boundary t = j−1 is the gap between p₁ and p_j.

So a run of P that crosses none of the boundaries m, c₁, j−1, c₂\* and does not contain both p₁ and
p_j is a run of X and of X′, traversed in one direction in each.

Every one of these boundaries has a point on at least one side:

* boundary m has u and v;
* boundary j−1 has p_j (H1);
* boundary c₁ has p_{c₁+1} if c₁ < m and p_{c₁} if c₁ > m (H2);
* boundary c₂\* has the vertex required by H3 on the corresponding side of P′-boundary c₂, and this
  is a vertex adjacent to the P-boundary c₂\*;
* p₁ and p_j are points.

A segment contains no point, so it crosses none of these boundaries. ∎

### Lemma R2 (every configuration is a model of its world)

𝔠 is a model of W(𝔠).

*Proof.*

* F has δ(F) ≥ n/2.
* Assign each point to itself and each segment to its run. By R1 the concatenations are X and X′,
  which are Hamiltonian paths of F.
* Every pair in E(𝔠) is an edge by H0–H3, or because X and X′ are paths of F.
* uv is a non-edge by H4. ∎

### Lemma R3 (finiteness)

Let 𝔠̂ be obtained from 𝔠 by deleting all but the first vertex of every segment. Relabel the
positions, so that m, j, c₁, c₂ become the corresponding positions in the shorter path. Then W(𝔠̂)
= W(𝔠), and 𝔠̂ has at most 17 vertices.

*Proof.* The hypotheses H1–H3 mention only points, and the points with their consecutive-point
relations are unchanged. The exits and the move are block operations at boundaries that are
adjacent to points, so every segment is carried along as a whole (R1), and the item sequences of
X and X′ are unchanged. The sign of a segment is determined by the block reversals it undergoes,
not by its length. (In code a length-1 segment must therefore carry its orientation explicitly.
`reduction_check.py` does this with signed vertices. My first version did not, and it produced a
spurious "not covered" report, which I traced and fixed.)

For the bound: |N(𝔠)| ≤ 8. The pairs u, v and p₁, p_j give at most 4 points, and the exit
conditions of c₁ and c₂ mention at most 2 vertices each besides u and v. Segments are separated by
points, so there are at most |N|+1 ≤ 9 segments, and 𝔠̂ has at most 17 vertices.

(The finer bound 15 follows from the piece structure of PROOF.md. The computation found at most
13 items.) ∎

Only the *positions* (n, m, j, c₁, c₂) enter W(𝔠). The graph F is irrelevant. So W(𝔠) is a
function of the **abstract configuration** (n, m, j, c₁, c₂) with n ≤ 17. An abstract configuration
is *impossible* if some pair in H1–H3 is a loop or equals {u,v}. No configuration with these
positions exists in any simple graph with u ≁ v, so it can be skipped.

### Lemma R4 (computation; `reduction_check.py`)

For every possible abstract configuration with 3 ≤ n ≤ 17, some certified root world R of
`proof/certs/` (and also of `certs_ore/`) satisfies:

* R has the same item sequence as W;
* R has the same X′ as W, up to reversal and with the signs of points ignored;
* E(R) ⊆ E(W) and N(R) ⊆ N(W).

Hence every model of W is a model of R.

Result: 192 712 possible abstract configurations, all covered (`logs/reduction_check_certs.log`,
`logs/reduction_check_certs_ore.log`).

### Theorem R (the reduction)

Every configuration is a model of a certified root world. Hence, by the soundness of the calculus
(item 1b), the Key Lemma holds.

*Proof.* R2, R3, R4. ∎

### Relation to the 84 classes / 3304 worlds of PROOF.md

The classes and shapes are one way to organise the same finite set. I also checked that they are
exhaustive by hand:

* the marked internal boundaries are {m, j−1} ∪ ({c₁, c₂\*} ∩ [1,n−1]). This set has 2 to 4
  elements (m ≠ j−1 because j ≠ m+1), so there are k ∈ {3,4,5} pieces;
* the 5-tuple (k; e, cw, c₁, c₂) satisfies exactly the constraints coded in `gen_lemmas.classes()`;
* a piece with both end vertices referred to has length 1, 2, or ≥ 3. With one end referred to it
  has length 1 or ≥ 2. With none it has length ≥ 1.

The first referee counted 84 classes. Theorem R above does not depend on this enumeration or on
`gen_lemmas.py`: it connects the definitions directly to the stored certificates. Lemma R1 is the
precise form of PROOF.md's "by construction".

### The corner cases asked about

All of them are among the abstract configurations enumerated in R4, which include every n ≥ 3 and
every value of m, j, c₁, c₂. In detail:

* **c₁ = j−1**: boundary j−1 is then marked twice; class with c1 = cw.
* **c₂ at the new junction** (c₂ = j−1 in P′): its conditions involve p₁ and p_j, which are always
  points.
* **c₁ or c₂ ∈ {0, n}**: the condition "c = 0 or …" drops one adjacency. For c₁ = n the vertex
  p_n becomes a point.
* **pieces of length 1 or 2**: these are the shapes X, F, L, FL; length-1 segments are handled as
  in R3.
* **j = 2**: then P′ = P, the first piece is {p₁}, and p₁ ~ p₂ holds in F because m ≠ 1.
* **j = n**: the last piece is {p_n}.
* **m = 1** (u = p₁ is an end): u = p₁ is a single point, and j = 2 is excluded.
* **m = n−1** (v = p_n is an end).
* **j > m+1**: the orientation of P′ is treated as above.
* **n = 3, 4, 5**: enumerated directly. Two certified worlds occur only at n = 3, where no Dirac
  model exists (K₃ has no non-edge).

---

## 1b. Soundness of the calculus (PROOF.md §6)

I checked the semantics directly and then read both checkers against it: the author's `verify.py`
and the first referee's `checker.py`.

**Worlds.** A world is a statement about all of its models (definition above). Facts are only
pairs of points. A segment has length ≥ 1, and a segment of length 1 is a legitimate model of
every sign.

**"Known adjacent".** This means E together with the pairs of consecutive points of X or X′. In a
model, X and X′ are Hamiltonian paths of F′, so consecutive points are adjacent. Points obtained
by splitting a segment are consecutive in X exactly when they are consecutive in the segment, and
segments are runs of X and X′, so the closure stays valid after splitting.

**Moves.**

* (bb) Let the first item be a point a, let z_t be a point y with t ≥ 3, and let a, y be known
  adjacent. In every model, y has vertex index ≥ 3. The new arrangement (z_{t−1}^R,…,z₁^R,z_t,…)
  is the backbite of Kazazi's definition that deletes the edge between the last vertex of z_{t−1}
  and y. All other junctions are reversed junctions of the old path, and the internal edges of
  segments are unchanged. So the result is again a Hamiltonian path, and it is ≈ the old one.
* (rot) Let the first and last items be known-adjacent points. Then the model path plus that edge
  is a Hamiltonian cycle, and any cyclic shift of the item sequence is a path obtained by
  rotation (F2). F2 needs n ≥ 3, which holds since every world has at least 3 points.
* Equality "up to reversal, signs of points ignored" is equality of vertices of R(F′).

**Splits.** Lemma 1 holds for any ordering Y of V(F′) and any c, c′, because 2·δ ≥ n. So the cases
(α), (β), and (¬α ∧ ¬β ∧ γ) cover all models.

* **Extra non-edges in γ.** Adding c ≁ y₁ and c′ ≁ y_n in the γ children is legitimate, since γ
  is used only under ¬α ∧ ¬β. When y₁ is still inside a segment (unnamed), no non-edge is
  recorded, which is sound because it adds less information.
* **c = y₁.** (α) is impossible (no loops). Lemma 1 still holds, because then every neighbour of c
  is among y₂,…,y_n and |I| = d(c). Both checkers omit (α) in this case and record no loop non-edge.
* **Omitted γ cases.** Cases with c = y_{i+1} or c′ = y_i are impossible and are omitted, which is
  correct.
* **Naming an end** ("the first vertex of Y", or of an item in a γ case). The segment either has
  length 1 (it becomes a point) or splits as (a, S°) *in the direction of Y*. **Inside a segment
  that is reversed in Y**, the first vertex of Y is the last vertex of S in X-direction. Both
  checkers handle this correctly:
  * `verify.py` `end_variants` splits as `[v, r]` reversed when d = −1;
  * `checker.py` `name_end` uses `at_start_of_plus_dir = (which == 'first') == (d == 1)`.

  The new point is placed at the X-end of S that is the Y-end. The rest of S stays a non-empty
  segment, with its X-direction intact, and the X′ sign is inherited.
* **Pair inside a segment.** S = (L, p, q, R) in Y-direction, with L, R each empty or a segment:
  4 cases. These are exhaustive, and the inherited signs are correct.

**Children "implied by" a case.** The child must have the same item sequence and the same X′ (up
to reversal), and its facts must be contained in the case's facts. Then every model of the case is
a model of the child. This depends only on the canonical labelling by position in X, which is a
bijection, so it is sound whatever code produced the child.

**Derivations.** By induction on a *well-founded* derivation, if W is derivable then X ≈ X′ in
every model.

* `verify.py` walks the pickled object graph and returns early on nodes it has already seen. It
  would therefore accept a certificate whose child list (a Python list, which pickle can make
  recursive) contains an ancestor. That is a circular derivation.
* This is a **robustness gap in `verify.py` only.** The first referee's converter writes nodes in
  post-order, and its checker requires every child index to be smaller than the parent's. All
  certificates were converted and accepted (re-run today: `logs/referee_checker_on_certs.log`). So
  the stored certificates are acyclic.

**Ore mode.** The split rule needs c ≠ c′ and c ~ c′ not known. It adds the case "c ~ c′"; in the
other cases c ≁ c′ is recorded and Lemma 1′ applies. Lemma 1′ is the same count with
d(c) + d(c′) ≥ n for distinct non-adjacent c, c′. This is sound under Ore's condition. My
`checker_ore.py` accepts all of `certs_ore/` and rejects `certs/`, as it should.

**Conclusion 1b:** sound. The statements "certificates check" (two independent implementations) and
Theorem R together give the Key Lemma.

---

## 1c. Sections 2–4

* **Lemma 1:** correct, including c = c′ and c ∈ {y₁, y_n}.
* **Lemma 2** (R(K_n) connected, n ≥ 3): correct. The index conditions hold: the target in the case
  k = 0 has index j+1 ≥ 3, and in the case k ≥ 1 the targets have index ≤ n−2 because r ≥ 2.
* **Exits.** E_c(P) is a Hamiltonian path of F, and c = m ± 1 is never an exit index.
* **Lemma 3** (exits exist). Apply Lemma 1 to (p_i) with c = v, c′ = u. Case (γ) at i = m is
  impossible because v ≁ v.
* **Mirror principle:** checked by substitution.
* **Remark** (backbites removing e give exactly E₀ or E_n): correct. A backbite at p₁ with target
  p_k deletes e iff k = m+1, and then needs p₁ ~ v in F (p₁ ≠ u because m ≥ 2).
* **(K1).** The added edge of a J-backbite that keeps e is not e, so it lies in F. The backbite
  keeps e iff j ≠ m+1. A backbite at p_n is a backbite at the first vertex of the mirror image,
  for the pair (v, u). The Key Lemma is stated for every non-adjacent pair, so it applies.
* **(K2).** If m ≥ 2, take j = 2; then p₁p₂ ∈ F because m ≠ 1. If m = 1, use the mirror image,
  where m̄ = n−1 ≥ 2 and p_{n−1}p_n ∈ F.
* **Proposition 4.** The three cases of a J-step are exhaustive, and the inverse of a backbite is a
  backbite.
* **Theorem.** Induction on the number of non-edges. δ ≥ n/2 is preserved when edges are added,
  and the base case is K_n.
* **Small n.**
  * n = 1: δ(K₁) = 0 < 1/2, so the hypothesis is never satisfied (trivially true anyway: R(K₁) is
    one vertex).
  * n = 2: the only graph is K₂, with one path up to reversal.
  * n ≥ 3: G is Hamiltonian by Dirac's theorem, so R(G) ≠ ∅.

  **The case "G has no Hamiltonian path" never arises.** Under Ore's condition the same holds (Ore
  graphs with n ≥ 3 are Hamiltonian; K₁ satisfies Ore's condition vacuously and R(K₁) is a single
  vertex).
* **Small inaccuracies, none of them gaps.**
  * PROOF.md §5 says "exactly the world given by its class and shape". "At least" is what is used
    and true; a configuration can model several worlds.
  * The list of hypotheses in §5 omits the edges between consecutive points of P that
    `gen_lemmas.build` adds (the first referee noted this too). They are true facts.
  * §10 says "all in `agentA/`", which is not this repository; see the file defect below.

## 1d. Statement fidelity

I read Kazazi's text (a text extraction in the author's working directory, not published; arXiv:2610.05068v1, §1 and
Conjecture 7.8). A backbite on w₁⋯w_n "chooses an endpoint, say w₁, and an index k ≥ 3 with
{w₁, w_k} ∈ E(G), adds the edge {w₁, w_k}, and deletes {w_{k−1}, w_k}". Also, "a Hamiltonian path
and its reversal are the same vertex of R(G)". Conjecture 7.8: "minimum degree at least n/2 … R(G)
is connected, that is, any two Hamiltonian paths of G can be reconfigured into one another by a
sequence of backbite moves."

PROOF.md uses the same move (k = n allowed), the same identification of a path with its reversal,
and the same hypothesis (δ ≥ n/2, i.e. δ ≥ ⌈n/2⌉). The rotation fact F2 uses only such moves.
**Fidelity: exact.**

---

## Defects of the repository (not of the mathematics)

1. **Missing Ore files.** `certs_ore/`, `prove_all_ore.py`, `ore_mode.py`, `ore_tests.py`,
   `directed_test.py`, `gen.py` and `oreprop.c` are cited in PROOF.md §7–§10 but exist only in
   the author's working directory (not published; since copied into `../proof/`). The Ore theorem and test T3's `directed_test.py` cannot
   be reproduced from `math-results`. Recommendation: copy `certs_ore/` (and the scripts) into
   `proof/`.
2. **Unsafe certificate format.** Certificates are pickles. `verify.py` unpickles them with the
   full unpickler, so it can execute code from an untrusted file. Use the referee's restricted
   unpickler, or JSON.
3. **Cyclic certificates.** `verify.py` does not reject cyclic certificates (see 1b). Add a check.
4. **Running the verifier.** `python3 -I verify.py --roots` fails, because `-I` removes the script
   directory from `sys.path`. The README should say `python3 verify.py --roots`, run in `proof/`.

---

## Part 2 (summary; details in the paper)

* **Which hypothesis is used.** The Dirac certificates apply Lemma 1 to pairs with c = c′ (229
  splits), which needs 2d(c) ≥ n, i.e. δ ≥ n/2. The Ore certificates use only distinct non-adjacent
  pairs. **Proved, with the same status as the Dirac result** (two independent checkers, Theorem
  R): *if d(x)+d(y) ≥ n for all distinct non-adjacent x, y, then R(G) is connected.*

  **Not proved:** anything under δ ≥ (n−1)/2, Chvátal-type or closure conditions. Lemma 1′ fails
  with degree sum n−1, and so possibly does Lemma 3 (existence of exits). agentB's fixed-end
  statement would imply the (n−1)/2 version, but it is open.
* **A human-readable proof of the Key Lemma: not found.** What I can offer:
  * (i) a complete human proof of the adjacent-transposition lemma, replayed by brute force
    (`transposition_test.py`);
  * (ii) for the 2-opt lemma, a human proof of every case except "the crossing pair lies inside the
    reversed block", which needs a second application of Lemma 1. Its certificate has depth 2 and
    about 50 nodes, which is not human-sized;
  * (iii) a reformulation, proved in the paper: for graphs with δ ≥ n/2, the theorem is
    *equivalent* to the local statement **(L4)**: two Hamiltonian paths X, X′ with
    |E(X) ∖ E(X′)| ≤ 4 are ≈. The Key Lemma is a set of instances of (L4). A direct proof of (L4)
    would give a human proof. (L1) holds in every graph; (L2) contains the 2-opt lemma.
* **Sharpness (computed today with `bb -a`).** R(G) is connected for every connected graph with:
  * n = 7, δ ≥ 3 (150 graphs);
  * n = 8, δ ≥ 3 (2589);
  * n = 9, δ ≥ 3 (84 242);
  * n = 9, δ ≥ 4 (15 471);
  * n = 5, 6, δ ≥ 2.

  The smallest disconnected examples with δ ≥ 2 are FCXf_ and FCXkw on 7 vertices (δ = 2, both
  with a cut vertex) and 40 graphs on 8 vertices. The other group (the-arma-of-owl) reports that
  all graphs with n = 10, δ ≥ 4 are connected, and a Hamiltonian 10-vertex graph with R(G)
  disconnected. Kazazi's family has δ = ⌊n/2⌋ − 3. **Whether δ ≥ ⌊n/2⌋ − 1 or ⌊n/2⌋ − 2 suffices
  is open.** At small n the true threshold is far below n/2.

## Part 3 (prior art, searched 2026-11-27)

No proof of the exact conjecture found.

* **arXiv:2610.05068** is still v1 (4 Oct 2026); the statement is a conjecture there.
* **github.com/the-arma-of-owl/kazazi-backbite-asymptotic** (created 2026-11-26, last push
  2026-11-26). It proves δ ≥ (1/2+γ)n ⇒ R(G) connected for n ≥ n₀(γ), and verifies the
  conjecture for n ≤ 12. It states that "the exact conjecture … remains open". It also proposes
  the fixed-endpoint (Pósa rotation) conjecture, verified for n ≤ 10. This is the same statement
  as agentB's FE.
* **the-omega-institute/trureturing#20137** (opened 2026-10-22) is a preregistration of an attempt.
  It is open, with no comments.
* **github.com/yonezaemon1-hub/no31-exact-backbite-diameter-squared-paths** (2026-10-21) concerns
  the diameter of R(P_n²), not Conjecture 7.8.
* **Older literature.** None of these addresses backbite connectivity in Dirac graphs:
  * Takaoka, *Algorithms* 11 (2018) 140: PSPACE-completeness of 2-switch Hamiltonian cycle
    reconfiguration;
  * Kleer–Patel–Stroh, *EJC* 27(4) (2020) P4.29, arXiv:2011.09726: switches of size ≤ 10 connect
    Hamiltonian cycles when δ ≥ n/2+7, while 2-switches fail for some δ > n/2;
  * Nishat–Srinivasan–Whitesides, *J. Comb. Optim.* 48 (2024) 31, arXiv:2205.08025: grid graphs;
  * Kazazi's thesis, arXiv:2601.06749: grid graphs;
  * Oberdorf–Ferguson–Jacobsen–Kondev, *PRE* 74 (2006) 051801, arXiv:cond-mat/0508094: backbite
    Monte Carlo; they state that ergodicity is unproved;
  * Mansfield, *J. Chem. Phys.* 77 (1982) 1554–1559: origin of the move.
* **Other searches.** Zenodo and MathOverflow searches returned nothing relevant. Unindexed work
  cannot be excluded.
