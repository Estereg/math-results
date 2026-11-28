# Conjecture 7.8 of Kazazi (arXiv:2610.05068v1): a computer-assisted proof

**Statement (Conjecture 7.8).** Let G be a simple graph on n vertices with minimum degree δ(G) ≥ n/2.
Then the backbite reconfiguration graph R(G) of the Hamiltonian paths of G is connected.

**Status: PROVED, computer-assisted** (details and caveats in §8).

* §2–§4: a short, fully human argument reduces the conjecture to a *Key Lemma* about two Hamiltonian
  paths that differ in a bounded way (induction on the number of non-edges, deleting one edge at a time
  from K_n).
* §5–§6: the Key Lemma splits into **84 classes / 3304 concrete statements** ("worlds"). Each of them
  is proved by a small case-analysis tree (depth ≤ 3) in a simple calculus whose only ingredients are
  backbites, rotations of Hamiltonian cycles, and one pigeonhole lemma (Lemma 1). The trees were found
  by computer search (`prover2.py`) and are stored as certificates (`certs/`).
* §7: the certificates are checked by a clean-room verifier (`verify.py`, no shared code with the
  prover), and the whole chain reduction → worlds → certificates is tested end-to-end on concrete
  graphs (exhaustively for all graphs with δ ≥ n/2 on n ≤ 7 vertices, randomly up to n = 22).
* §9.2: the same method proves the statement under **Ore's condition** (d(x)+d(y) ≥ n for non-adjacent
  x, y), with a second, independently verified set of certificates.

No counterexample was found anywhere (structured and random tight graphs up to n = 14, §9).

---------------------------------------------------------------------------------------------------

## 1. Notation and three elementary facts

Graphs are finite and simple, `x ~ y` means adjacency, n = |V|, n ≥ 3 throughout (n ≤ 2 is trivial).
A Hamiltonian path is a sequence (w_1,…,w_n) of all vertices with w_i ~ w_{i+1}; a path and its
reversal are the same path. A *backbite* at the end w_1 with target w_k (k ≥ 3, w_1 ~ w_k) replaces the
path by (w_{k−1},…,w_1,w_k,…,w_n) (symmetrically at w_n). R(G) is the graph of all Hamiltonian paths
with backbites as edges; `P ≈_G Q` means that P and Q lie in the same component of R(G).

* (F1) Backbites are invertible, so ≈_G is an equivalence relation.
* (F2) *Rotation.* If P = (w_1,…,w_n) and w_1 ~ w_n, then for every j the path
  (w_{j+1},…,w_n,w_1,…,w_j) is ≈_G P. (The backbite at w_n with target w_1 gives (w_2,…,w_n,w_1);
  iterate.)
* (F3) If a backbite turns P into P′, then P′ = P − f + g for an edge f of P and an edge g of G not in P.

### Lemma 1 (generalised crossing lemma, "(GO)")
Let F be a graph on n vertices with δ(F) ≥ n/2, let y_1,…,y_n be **any ordering** of V(F) and let
c, c′ be **any** two vertices (c = c′ is allowed). Then at least one of the following holds:

* (α) c ~ y_1;
* (β) c′ ~ y_n;
* (γ) there is an index i ∈ {1,…,n−1} with c ~ y_{i+1} and c′ ~ y_i.

*Proof.* Suppose (α) and (β) fail. I = { i ∈ [1,n−1] : c ~ y_{i+1} } has exactly d(c) elements
(every neighbour of c except possibly y_1 is some y_{i+1}, and y_1 is not a neighbour), and
I′ = { i ∈ [1,n−1] : c′ ~ y_i } has exactly d(c′) elements. Since d(c)+d(c′) ≥ n > n−1, I ∩ I′ ≠ ∅. ∎

(For c = y_1, c′ = y_n and a Hamiltonian path this is the classical Ore/Pósa crossing. The point is
that it holds for *all* pairs of vertices and all orderings; e.g. for c = c′: every vertex is adjacent
to an end of any Hamiltonian path or has two consecutive vertices of the path as neighbours. The proof
only uses d(c)+d(c′) ≥ n; see §9.2 for the version under Ore's condition.)

**Credit (added 2026-11-28).** Lemma 1 is not new: it follows directly from the path-insertion count of
É. Flandrin, H. Li and J. Shu, *A sufficient condition for cyclability in directed graphs*, LRI Research
Report 1341 (2002), Lemma 3.2 (journal version: Discrete Math. 307 (2007) 1291–1297,
doi:10.1016/j.disc.2005.11.066). The reduction is in `review-lit/REVIEW.md` and in the paper (Remark 2.2).

### Lemma 2
R(K_n) is connected.

*Proof.* (It also follows from Kazazi's Theorem 1.1 because K_n contains P_n².) Fix a target
T = (t_1,…,t_n) and let P be a Hamiltonian path. Among all paths ≈ P (in both orientations) take one
with the longest common prefix with T, P = (t_1,…,t_k,y_1,…,y_r), r = n−k, and suppose r ≥ 1.
Then r ≥ 2 (if r = 1 the last vertex is t_n) and t_{k+1} = y_j with j ≥ 2 (j = 1 would give a longer
common prefix).
If k = 0: for j < r the backbite at y_1 with target y_{j+1} gives a path starting with y_j = t_1, and
for j = r the reversed path starts with t_1; contradiction. If k ≥ 1 and j = r: the backbite at y_r with
target t_k gives (t_1,…,t_k,y_r,…,y_1), contradiction. If k ≥ 1 and 2 ≤ j < r: the backbite at y_r with
target y_{j−1} gives (t_1,…,t_k,y_1,…,y_{j−1},y_r,…,y_j), whose last vertex is y_j, and we are in the
previous case. Hence r = 0 and P ≈ T. ∎

---------------------------------------------------------------------------------------------------

## 2. Exits

Fix for the whole of §2–§5: a graph F on n ≥ 3 vertices with **δ(F) ≥ n/2**, two **non-adjacent**
vertices u, v of F, e = uv and J = F + e. Let 𝒫_e be the set of Hamiltonian paths of J that use e.

Every P ∈ 𝒫_e is written *in canonical orientation* P = (p_1,…,p_n) with u = p_m, v = p_{m+1}
(1 ≤ m ≤ n−1).

**Definition (exit).** Let c ∈ {0,1,…,n} \ {m}. We call c an *exit index* of P, and E_c(P) the
corresponding *exit*, if

* c < m, v ~ p_{c+1}, and (c = 0 or u ~ p_c); then
  E_c(P) := (p_1,…,p_c, p_m,p_{m−1},…,p_{c+1}, p_{m+1},…,p_n);
* c > m, u ~ p_c, and (c = n or v ~ p_{c+1}); then
  E_c(P) := (p_1,…,p_m, p_c,p_{c−1},…,p_{m+1}, p_{c+1},…,p_n).

(All adjacencies are in F. Since u ≁ v, c = m−1 and c = m+1 are never exit indices.)
E_c(P) is a **Hamiltonian path of F**: its consecutive pairs are consecutive pairs of P other than
(u,v), together with the pairs required to be adjacent. Exits(P) denotes the set of exits of P.

**Lemma 3 (exits exist).** Exits(P) ≠ ∅ for every P ∈ 𝒫_e.

*Proof.* Apply Lemma 1 in F to the ordering p_1,…,p_n with c := v and c′ := u.
(α) v ~ p_1: then p_1 ≠ u, so m ≥ 2 and c = 0 is an exit index. (β) u ~ p_n: then p_n ≠ v and c = n is
an exit index. (γ) v ~ p_{i+1} and u ~ p_i: i ≠ m because v ≁ v; so i is an exit index. ∎

**Mirror principle.** Let P̄ = (p_n,…,p_1), ū = v, v̄ = u. Then P̄ is in canonical orientation for
(ū,v̄) (with m̄ = n−m), c is an exit index of P iff n−c is an exit index of P̄, and E_{n−c}(P̄) is the
reversal of E_c(P). (Direct substitution in the definition.) So the set Exits(P) does not change if
we reverse the path and exchange the names u and v; all statements below are invariant under this
"mirror".

**Remark (which exits are backbites).** If P ∈ 𝒫_e and a backbite of P (in J) removes e, the result
is E_0(P) (backbite at p_1 with target v = p_{m+1}) or E_n(P) (backbite at p_n with target u).
Conversely these two exits, when they exist, are obtained from P by such a backbite.

---------------------------------------------------------------------------------------------------

## 3. The Key Lemma

**Key Lemma.** Let P = (p_1,…,p_n) ∈ 𝒫_e be in canonical orientation, and let 2 ≤ j ≤ n with
j ≠ m+1 and p_1 ~ p_j (in F). Put

  P′ := (p_{j−1},…,p_1, p_j,…,p_n).

(For j ≥ 3 this is the result of the backbite at p_1 with target p_j, which keeps e; for j = 2, P′ = P.)
Then **every exit of P is ≈_F to every exit of P′**.

The proof (computer-assisted) is in §5–§6. Consequences, using the mirror principle:

* (K1) Every backbite P → P′ inside 𝒫_e (at either end): all exits of P are ≈_F to all exits of P′.
  (A backbite at p_n is a backbite at the first vertex of the mirror image.)
* (K2) Any two exits of the same P are ≈_F. (If m ≥ 2 take j = 2, which is allowed since
  p_1 ~ p_2 in F and 2 ≠ m+1. If m = 1 then m̄ = n−1 ≥ 2 and we use the mirror image.)

---------------------------------------------------------------------------------------------------

## 4. From the Key Lemma to the conjecture

**Proposition 4 (edge deletion).** Let F have δ(F) ≥ n/2, u ≁ v, J = F + uv. If two Hamiltonian
paths Q, Q′ of F lie in the same component of R(J), they lie in the same component of R(F).

*Proof.* Take a walk Q = P_0, P_1, …, P_t = Q′ in R(J). Put S_i = {P_i} if P_i is a path of F, and
S_i = Exits(P_i) if P_i ∈ 𝒫_e; all S_i are non-empty sets of Hamiltonian paths of F (Lemma 3).
Claim: every element of S_i is ≈_F to every element of S_{i+1}. Then choosing x_i ∈ S_i arbitrarily
gives Q = x_0 ≈_F x_1 ≈_F … ≈_F x_t = Q′.

* P_i, P_{i+1} both paths of F: by (F3) the backbite adds an edge of the path P_{i+1} ⊆ F, so it is
  a backbite of F.
* Exactly one of them, say P ∈ 𝒫_e, uses e, the other one, Q*, does not. Then the backbite P → Q*
  removes e (F3), so Q* ∈ {E_0(P), E_n(P)} ⊆ Exits(P) by the Remark in §2, and the claim is (K2).
* Both in 𝒫_e: this is (K1). ∎

**Theorem.** If δ(G) ≥ n/2 then R(G) is connected.

*Proof.* Induction on the number of non-edges of G. If G = K_n use Lemma 2. Otherwise pick
non-adjacent u, v; J = G + uv has δ(J) ≥ n/2 and fewer non-edges, so R(J) is connected. Any two
Hamiltonian paths of G are Hamiltonian paths of J, hence in the same component of R(J), hence in the
same component of R(G) by Proposition 4 (with F = G). ∎

So everything rests on the Key Lemma. Note that Proposition 4 is *false* if only u and v satisfy a
degree condition (examples F?zew, GCRUVK from the main thread): Lemma 1 is applied below to
many different pairs c, c′ of vertices of F.

---------------------------------------------------------------------------------------------------

## 5. Proof of the Key Lemma, part 1: reduction to finitely many "worlds"

Fix F, u, v, P, j as in the Key Lemma, an exit index c_1 of P and an exit E′ of P′.

*Orientation of P′.* We keep P′ = (p′_1,…,p′_n) in the orientation written above. If j ≤ m, P′ is in
canonical orientation with the same m. If j > m+1 then v precedes u in P′, i.e.
(p′_{m′},p′_{m′+1}) = (v,u) with m′ = j−1−m; by the mirror principle the exits of P′ are exactly the
paths given by the formulas of §2 applied to the sequence P′ *with the roles of u and v exchanged*.
So in both cases E′ = E_{c_2}(P′) for an index c_2 ≠ m′ of the sequence P′, where the conditions and
the formula are those of §2 with (ū,v̄) := (p′_{m′},p′_{m′+1}).

*Boundaries and pieces.* Call "boundary b" (0 ≤ b ≤ n) the gap after p_b. Four boundaries matter:
m (the edge e), j−1 (the cut made by the move), c_1, and the boundary c_2* of P that corresponds to
c_2 (the boundaries of P′ are boundaries of P: boundary t of P′ is boundary j−1−t of P for
t < j−1, and boundary t of P for t > j−1; t = j−1 is the new junction (p_1,p_j), t = 0 corresponds to
boundary j−1 of P). The *marked* boundaries among 1,…,n−1 cut P into k ≤ 5 non-empty **pieces**
K_1,…,K_k (k ≥ 3 because m ≠ j−1). The combinatorial type of the configuration is the **class**

  (k; e, cw, c1, c2) = (number of pieces; index of the boundary m; of j−1; of c_1; index of c_2 as a
  boundary of P′ = (K_cw^R,…,K_1^R,K_{cw+1},…,K_k)),

subject to: every internal piece boundary is marked. There are exactly **84 classes**
(18 with k = 3, 42 with k = 4, 24 with k = 5); `gen_lemmas.classes()` lists them.

*What the configuration says.* In terms of the pieces, all hypotheses are adjacencies between first
/ last vertices of pieces:

* the pieces are paths of F and consecutive pieces are joined by an edge of F, except K_e → K_{e+1}
  (that is the pair (u,v), a non-edge);
* p_1 ~ p_j: first(K_1) ~ first(K_{cw+1});
* the (one or two) adjacencies making c_1 an exit index of P, and those making c_2 an exit index of P′;
* u ≁ v.

and the conclusion is E_{c_1}(P) ≈_F E_{c_2}(P′), where both exits are explicit rearrangements of the
pieces (some reversed).

*Shapes.* Only the first and/or last vertices of some pieces are mentioned in the hypotheses. A piece
with both ends mentioned is either one vertex, or two vertices, or (first, a non-empty run, last);
a piece with one end mentioned is that vertex alone or the vertex plus a non-empty run; a piece with
no end mentioned is a non-empty run. Choosing one of these possibilities for every piece gives a
**shape**. Shapes whose hypotheses are contradictory (they would require u ~ v) are discarded. For each
class and shape we get one statement of the following form, called a **world**:

> *World.* X = (I_1,…,I_k) is a Hamiltonian path of F written as a sequence of **items**; each item
> is a single named vertex ("point") or a non-empty run of consecutive vertices of unknown length
> ("segment"). X′ is another Hamiltonian path of F, given as a rearrangement of the same items in
> which some segments are reversed. E is a set of pairs of points known to be adjacent, N a set of
> pairs of points known to be non-adjacent. **Claim: X ≈_F X′.**

(Here X = E_{c_1}(P), X′ = E_{c_2}(P′), N = {uv}.) `gen_lemmas.build` constructs the world of a class
and shape; there are **3304 worlds** in total. By construction every configuration (F,u,v,P,j,c_1,c_2)
is an instance ("model") of exactly the world given by its class and shape, so:

> **The Key Lemma holds if, for each of the 3304 worlds, X ≈_F X′ in every model.**

(A *model* of a world: a graph F with δ(F) ≥ |V(F)|/2, a vertex for every point and a non-empty
sequence of vertices for every segment, such that the concatenations X and X′ are Hamiltonian paths
of F, the pairs in E are edges and the pairs in N are non-edges.)

*Example.* Class (3; 1, 2, 0, 0): P = (K_1, K_2, K_3), u = last(K_1), v = first(K_2), the move has target
w = first(K_3), so P′ = (K_2^R, K_1^R, K_3) (v precedes u). c_1 = 0 means v ~ p_1 and
E_0(P) = (K_1^R, K_2, K_3); c_2 = 0 means u ~ last(K_2) and E_0(P′) = (K_2, K_1^R, K_3). For the shape
K_1 = (a, u), K_2 = (v, x), K_3 = (w, S) with a run S, the world is

  X = (u, a, v, x, w, S), X′ = (v, x, u, a, w, S), E = {ua, av, vx, xw, aw, ux}, N = {uv},

and its derivation (`show_cert.py 0 FL.FL.FS`) consists of one application of Lemma 1 (to the ordering X
with c = u, c′ = last vertex) followed, in each case, by at most 6 moves.

This reduction is also tested mechanically, see §7 (T3, T4).

---------------------------------------------------------------------------------------------------

## 6. Proof of the Key Lemma, part 2: the calculus and the certificates

Fix a world W. An **arrangement** is a sequence containing every item exactly once, segments with a
direction ±; in a model it denotes an ordering of V(F).

**Moves** (on arrangements; "known adjacent" means: in E, or consecutive points of X or of X′).

* (bb) If the first item of Z = (z_1,…,z_r) is a point a, z_t (t ≥ 3) is a point y and a, y are known
  adjacent, then Z → (z_{t−1}^R,…,z_1^R, z_t,…,z_r); and the mirror image at the last item.
* (rot) If the first and the last item of Z are points and known adjacent, then
  Z → (z_t,…,z_r,z_1,…,z_{t−1}) for any t.

*Soundness of moves.* If in a model the arrangement Z is a Hamiltonian path of F, then so is the
result Z′, and Z ≈_F Z′: (bb) is literally a backbite (the deleted edge is the one between the last
vertex of z_{t−1} and y), (rot) is (F2).

**Splits.** Let Y be any arrangement, and let each of c, c′ be a point, or c = "the first vertex of
Y", c′ = "the last vertex of Y". Lemma 1 applied (in a model) to the ordering Y and the vertices c,
c′ gives a case distinction; we turn every case into a *child world* (same X and X′, more
information):

0. (naming an end) if c is the first vertex of Y and the first item is a segment S: either S is a
   single vertex (S becomes a point), or S = (a, S°) in the direction of Y with a new point a and a
   new segment S°. Same for c′ and the last item.
1. (α) c ~ y_1, where y_1 is named as in step 0 (omitted if c = y_1); (β) c′ ~ y_n likewise.
2. (γ) the pair (y_i, y_{i+1}):
   * it is the junction of two consecutive items of Y: y_i (resp. y_{i+1}) is a point, or its
     segment is a single vertex, or it is split off its segment as in step 0;
   * or it lies inside a segment S: then S = (L, p, q, R) in the direction of Y with new points p, q
     and where each of L, R is either empty or a new segment (4 sub-cases).

   In all (γ) cases the edges c ~ y_{i+1}, c′ ~ y_i are added to E, and the non-edges c ≁ y_1,
   c′ ≁ y_n are added to N whenever y_1, y_n are points (legitimate: (γ) is only needed when (α), (β)
   fail). Cases with c = y_{i+1} or c′ = y_i are impossible and are omitted.
3. Children with E ∩ N ≠ ∅ are impossible and are dropped.

*Soundness of splits.* Every model of W is a model of at least one child (after naming the vertices
involved): this is Lemma 1 plus the trivial remark that a vertex of a segment is its only vertex, its
first/last vertex, or an inner vertex.

**Derivations.** W is *derivable* if either X and X′ can be brought by moves to a common arrangement
(up to reversal), or there is a split all of whose children are derivable. By induction on the
derivation, using the two soundness statements: **if W is derivable then X ≈_F X′ in every model of
W.**

**Result of the search.** All 3304 worlds are derivable. `prover2.py` searches for derivations
(breadth-first search over arrangements for the moves; iterative deepening over splits, trying for
Y the arrangements reachable from X or X′ and for (c,c′) all pairs of points and ends).
The derivation trees are stored in `certs/class_XX.pkl.gz` and can be printed with `show_cert.py`.

**Statistics of the derivations** (`summarize.py`):

| quantity | value |
|---|---|
| lemma classes / worlds | 84 / 3304 |
| worlds derivable without any split (X, X′ connected by moves alone) | 2100 |
| worlds needing nested splits of depth 1 / 2 / 3 | 1014 / 189 / 1 |
| nodes of all derivation trees | 88 968 (2102 split nodes, 86 866 leaves) |
| largest tree / largest world | 1635 nodes / 22 items |
| moves used at a leaf (both chains together) | at most 15 |
| splits with (c,c′) = the two ends of Y (classical Ore crossing) | 1356 |
| splits with c = c′ | 229 |
| splits with another pair (c,c′) | 517 |

So Lemma 1 is used for pairs other than the two ends of a path in about a third of the splits. With
the classical end-pair crossing alone the search fails already for the 2-opt lemma below (no
derivation up to depth 3). The splits with c = c′ are convenient but not necessary: §9.2 gives a second
complete set of derivations using only pairs of distinct, non-adjacent vertices.

Together with §5 this proves the Key Lemma, hence the Theorem.

### A worked example (not needed for the proof)
**Adjacent transposition.** Let δ(G) ≥ n/2 and let X = (A, a, v, w, b, B) be a Hamiltonian path
(A, B arbitrary, possibly empty runs) with a ~ w and v ~ b. Then X ≈ X′ := (A, a, w, v, b, B).

*Proof.* Let s, t be the first and last vertex of X = (y_1,…,y_n). First handle the case s ~ t (below).
Otherwise apply Lemma 1 to the ordering X with c = s = y_1 and c′ = t = y_n (the classical crossing).
Here (α) and (β) would be the loops s ~ s and t ~ t, so they fail, and (γ) gives an index i with
s ~ y_{i+1} and t ~ y_i. The end indices cannot witness it: i = 1 or i = n−1 would give s ~ t. So
2 ≤ i ≤ n−2, and (x, x′) = (y_i, y_{i+1}) is a consecutive pair of X.

* s ~ t. Then X + st and X′ + st are Hamiltonian cycles C, C′ with C′ = C − av − wb + aw + vb (a cycle
  2-opt; compare Fact B of Çam, `the-arma-of-owl/kazazi-backbite-asymptotic`, v1.1). By (F2),
  X ≈ C − av = (v, w, b, B, A, a); the backbite at a with target w gives (v, w, a, A^R, B^R, b) = C′ − vb,
  and X′ ≈ C′ − vb by (F2).
* s ~ x′, t ~ x for consecutive x, x′ inside A or inside B (or x′ = a, or x = b). The backbite at s with
  target x′ turns X and X′ into two paths with adjacent ends in which (a, v, w, b), resp. (a, w, v, b),
  are still consecutive; conclude as in the first case.
* s ~ v, t ~ a (pair (a, v)): (A,a,v,w,b,B) → (a,A^R,v,w,b,B) [s→v]; its ends a, t are adjacent, rotate to
  (b,B,a,A^R,v,w); → (A,a,B^R,b,v,w) [b→v]; → (A,a,w,v,b,B) [w→a]. The pair (w, b) is symmetric.
* s ~ w, t ~ v (pair (v, w)): (A,a,v,w,b,B) → (v,a,A^R,w,b,B) [s→w]; its ends v, t are adjacent, rotate to
  (a,A^R,w,b,B,v); → (A,a,w,b,B,v) [a→w]; → (A,a,w,v,B^R,b) [v→w]; → (A,a,w,v,b,B) [b→v].

The cases are exhaustive: s ~ t is treated first, and otherwise the crossing pair (x, x′) is one of
the consecutive pairs of X, all of which are covered. ∎

This is the pattern of every derivation: one application of Lemma 1, then in each case a short
explicit sequence of block moves. For longer blocks the classical crossing is not enough: for the
general **2-opt move on a path**, (U, M, W) → (U, M^R, W), the prover needs a second split in the case
where the crossing pair lies inside M, and the split that works is Lemma 1 with c = c′ = s
("s is adjacent to t or has two consecutive neighbours on X").

---------------------------------------------------------------------------------------------------

## 7. What was verified, and how

"Replay" below means: a derivation tree is *executed on a concrete graph*. At a split the concrete
instance must satisfy Lemma 1 and be a model of at least one child world (found by brute-force
matching, no symbolic reasoning); at a leaf every symbolic move is checked to be a genuine backbite of
the concrete graph (or a rotation along a concrete Hamiltonian cycle), so the replay exhibits an
explicit chain of Hamiltonian paths of F from E_{c1}(P) to E_{c2}(P′).

| # | what | script | result |
|---|---|---|---|
| T1 | every world has a derivation | `prove_all.py` (uses `gen_lemmas.py`, `prover2.py`) | 3304 / 3304, none open |
| T2 | **clean-room verification of all certificates**: every leaf chain is re-checked move by move; at every split the verifier enumerates the cases of Lemma 1 by its own code and checks that each non-contradictory case implies one of the children; the root worlds are exactly the 3304 worlds of §5 | `verify.py --roots` (imports nothing from the prover) | passes: 3304 certificates, 2102 splits, 88 066 cases (1533 contradictory), 86 866 leaves, 601 436 moves; 22 s |
| T3 | **random end-to-end test of the reduction of §5**: random F with δ ≥ n/2 (5 ≤ n ≤ 22), non-edge uv, P ∈ 𝒫_e, every backbite at p_1 keeping e, every pair (exit of P, exit of P′): exits exist; exits computed in the given orientation equal those of the canonical definition (mirror principle); the class and shape computed from the positions are in the list and the instance is a model of that world with X = E1, X′ = E2; the certificate is replayed | `coverage_test.py`, `coverage_all.py` | 2 900 random graphs: 1 500 + 600 with 5 ≤ n ≤ 13, 500 with 12 ≤ n ≤ 18, 300 with 16 ≤ n ≤ 22; **469 493 configurations**, all 84 classes occur, every check passes and every replay succeeds. `directed_test.py` in addition builds, for each class and each of the 4884 shapes, instances directly from the definitions of §2–§3: the 1580 shapes whose hypotheses force u ~ v are exactly those discarded by `gen_lemmas.build`; 2 shapes force n = 3 and have no model; for each of the remaining 3302 shapes 3 random instances (9 906 in total) are models of their world and the certificates replay. (The 3304 statements comprise 3282 distinct worlds.) |
| T4 | **exhaustive end-to-end test on small graphs**: the same as T3 for *all* graphs with δ ≥ n/2, all ordered non-edges (u,v), all P, all moves, all pairs of exits | `exhaustive_small.py` | n = 5: 3 graphs, 2 304 configurations; n = 6: 19 graphs, 130 440; n = 7: 29 graphs, 53 824 paths P, **3 070 228 configurations**; n = 8: the 17 edge-minimal graphs, 25 random P per (graph, uv), 261 235 configurations. All replays succeed. |
| T5 | sampled semantic check of the splits (minimal concrete graphs, all possible witnesses of Lemma 1, segment lengths 1…6) and replay on random models | `cert.py` (`split_check`, `replay_random`), run inside `prove_all.py` | 440 splits / 64 009 (skeleton, witness) pairs; 7 320 random models; no failure |
| T6 | mutation tests of the checkers: delete a case of a split, delete a step of a chain, exchange c and c′ | `t8.py` (for `verify.py`), `t7b.py` (for `split_check`) | `verify.py` rejects 219/219 deleted cases, 83/83 deleted steps, 6/7 exchanges; `split_check` rejects 65/75 deleted cases, the other 10 being duplicates of the case "ends adjacent" |
| T7 | negative control: the two graphs of the main thread for which the one-edge statement is false (F?zew, GCRUVK; min degree 1) | `negative_control.py` | Key Lemma fails for 68 resp. 216 configurations (exits in different components); in each of them – and in no configuration with "replay ok" – the replay stops at a split where Lemma 1 fails in the concrete graph. So the harness does detect false instances. |
| T8 | consistency with brute force | main thread (`bb.c`), `gen.py` | R(G) connected for all graphs with δ ≥ n/2, n ≤ 9 (main thread); additionally here: 39 structured tight graphs and 170 random tight graphs with 10 ≤ n ≤ 14 (K_{m,m}, two cliques sharing two vertices, prisms, circulants, random n/2-regular, random edge-minimal), up to 2.5·10⁷ Hamiltonian paths each: all connected |

What the checks do **not** cover is listed in §8.

---------------------------------------------------------------------------------------------------

## 8. Honest assessment / caveats

* **Status of the human part.** §1–§4 and the soundness statements of §6 are short and elementary; I have
  re-derived them several times and they are additionally tested by T3/T4/T7, but they have not been
  refereed. The step most worth a second pair of eyes is §5 (that the 84 classes × shapes cover every
  configuration and that each world states exactly the hypotheses available); it is implemented in
  ~150 lines (`gen_lemmas.py`) and is exercised by T3/T4: every one of ≈3.9·10⁶ concrete configurations was
  found to be a model of the world assigned to it.
* **Status of the computer part.** The 3304 derivations (89 000 nodes) were found by search and have
  not been read by a human; `show_cert.py` prints any of them. They are verified by `verify.py`, which
  shares no code with the prover, but which was written by the same author in the same session and
  implements the same calculus. A conceptual error common to both (in the meaning of a "world" or
  of a split) would not be caught by T2; it would have to survive T3/T4/T5, which work on concrete
  graphs. I consider this unlikely but it is the main residual risk. **An independent
  re-implementation of the verifier (≈250 lines), or a formalisation, should be done before the
  result is announced.**
* `verify.py --roots` takes the list of root worlds from `gen_lemmas.py`; it certifies "all listed
  worlds are derivable", not §5 itself.
* The sampled checks T3, T5 are tests, not proofs; T4 is exhaustive only for n ≤ 7.
* Certificates are Python pickles (9.6 MB); everything is regenerated deterministically by
  `prove_all.py` in about 25 minutes of single-core time.
* **Scope.** δ(G) ≥ n/2 (and Ore's condition, §9.2). Nothing is proved for weaker hypotheses
  (property (O) of §9.1, complete closure). The proof gives no useful bound on the number of backbites
  (each deleted edge multiplies the length of a walk by a constant).
* A cosmetic quirk: the canonical form of a world keeps a meaningless sign on some points of X′, so the
  search occasionally fails to recognise that two arrangements coincide. This only makes some derivations
  longer than necessary (soundness is not affected, and the verifier ignores these signs).
* The Ore-type strengthening (§9.2) has the same status: derivations verified by `verify.py --ore`,
  end-to-end tests on all Ore graphs with n ≤ 7.

---------------------------------------------------------------------------------------------------

## 9. Other findings

### 9.1 A cleaner (still open) strengthening: the "one step from a cycle" property
Say that G has property **(O)** if every Hamiltonian path of G has adjacent ends or admits a backbite
to a path with adjacent ends (equivalently: the classical Ore crossing exists for the two ends of
every Hamiltonian path). δ ≥ n/2 implies (O). Exhaustive computation (`oreprop.c`):

| n | connected graphs | with (O) and ≥ 1 Hamiltonian path | of these with R(G) disconnected |
|---|---|---|---|
| 5 | 21 | 7 | 0 |
| 6 | 112 | 32 | 0 |
| 7 | 853 | 113 | 0 |
| 8 | 11 117 | 730 | 0 |
| 9 | 261 080 | 6 274 | 0 |
| 10 (2-connected, δ ≥ 2; parts 0–36 of 64 of `geng -C -d2 10`) | 5 136 274 | 81 993 | 0 |

**Conjecture (O).** If G has property (O) then R(G) is connected. This would contain Conjecture 7.8
and is not proved here: my derivations use Lemma 1 for pairs other than the two ends in about a third of the
splits, and with the end-pair rule alone the prover fails (up to depth 3) already on the 2-opt lemma.

### 9.2 Ore-type degree condition
**Theorem′ (Ore-type condition; also computer-assisted).** *If d(x) + d(y) ≥ n for every two distinct
non-adjacent vertices x, y of G, then R(G) is connected.* (This contains Conjecture 7.8.)

The proof is the same with the following changes.

* Lemma 1′: the statement of Lemma 1 for *distinct, non-adjacent* c, c′ (same proof: only
  d(c)+d(c′) ≥ n is used).
* Lemma 3 applies Lemma 1′ to the non-adjacent pair (v, u). Ore's condition is preserved when an edge
  is added, so the induction of §4 goes through (with Proposition 4 for F satisfying Ore's condition).
* In the calculus, a split for two distinct points c, c′ has one more case, "c ~ c′" (child = the
  world plus this edge); in the other cases c ≁ c′ is recorded and Lemma 1′ applies. The split is not
  used when c ~ c′ is already known.

With this weaker rule **all 3304 worlds are still derivable** (2112 without split, 995 / 196 / 1 with
depth 1 / 2 / 3; `prove_all_ore.py`, certificates in `certs_ore/`). Checks:

* `verify.py --ore --roots` (the clean-room verifier with the Ore split rule): 3304 certificates,
  2051 splits, 91 768 cases (11 151 contradictory), 81 870 leaves, 581 295 moves – all pass.
* `ore_tests.py small`: **all** non-complete graphs with Ore's property on n = 4, 5, 6, 7 vertices
  (2, 4, 20, 67 graphs; 2, 2, 39 of those on 5, 6, 7 vertices have a vertex of degree < n/2), all ordered
  non-edges, all P, all moves, all pairs of exits: 128 + 3 548 + 140 904 + 5 024 174 configurations, every
  certificate replays on the concrete graph.
* `ore_tests.py random`: 400 random Ore graphs with 6 ≤ n ≤ 14 (143 with a vertex of degree < n/2),
  34 069 configurations, all replay.

Remarks. (i) This gives a second, independent set of derivations for Conjecture 7.8 itself.
(ii) The first 59 classes of `certs_ore/` were produced before a harmless incompleteness of the search
was fixed (flag `prover.NORMALIZE`, used only for the Ore run; the Dirac certificates in `certs/` are
produced with the flag off and regenerate identically); all Ore certificates were verified after the
fact, so this only affects byte-for-byte reproducibility of `certs_ore/`.
(iii) A closure-type statement ("R(G) is connected if the Bondy–Chvátal closure of G is complete",
true for n ≤ 8 by the main thread) does **not** follow: Proposition 4 needs the degree-sum condition
for all non-adjacent pairs of F, not only for u, v.

### 9.3 Lemmas of independent interest (found by the prover, δ ≥ n/2)
* *2-opt on paths.* If (U, M, W) is a Hamiltonian path (U, W non-empty), the last vertex of U is adjacent
  to the last vertex of M and the first vertex of M to the first vertex of W, then
  (U, M, W) ≈ (U, M^R, W). (Depth-2 derivation, `dump2.py`.) Up to n = 10 this needs up to 6 backbites
  (main thread), so it is not a bounded-length statement at the level of vertices, but it is at the
  level of blocks.
* Adjacent transposition (§6).

### 9.4 Attempts to refute
`gen.py` + `../bb`: all tested graphs with min degree exactly ⌈n/2⌉ have connected R(G):
structured families (K_{m,m}; two cliques sharing two vertices; prisms; K_{m,m} minus a matching or a
2-factor plus the same inside the parts; circulants; for odd n two cliques sharing three vertices and
K_{m,m+1} plus a cycle/matching) for n = 10,…,14, and random edge-minimal / random regular graphs
(40+40+40 for n = 10, 11, 12; 40 regular for n = 12; 6 for n = 13; 4 regular for n = 14;
up to 2.5·10⁷ Hamiltonian paths per graph).

### 9.5 What did not work (for the record)
* A prover restricted to the classical crossing for the two ends of a path: fails on the 2-opt lemma.
* Monotone potentials (number of edges shared with a target cycle): the main thread found that up to
  4 consecutive moves are needed at n = 10; I did not find a uniform argument.
* Induction on n by deleting a vertex works only from odd to even n (parity of the threshold), and
  the "up" step needs the same local lemmas anyway.
* The one-edge statement (Proposition 4) is false for general graphs (main thread); it becomes true –
  and provable – as soon as Lemma 1 is available for all pairs of vertices.

---------------------------------------------------------------------------------------------------

## 10. Files (all in `agentA/`)

| file | purpose |
|---|---|
| `REPORT.md` | this report |
| `prover.py` | worlds, canonical form, moves, search over arrangements; first prover (classical crossing only) |
| `prover2.py` | prover with the general rule (Lemma 1), iterative deepening over splits; `ore=True` variant |
| `gen_lemmas.py` | §5: the 84 classes, shapes, construction of the 3304 worlds |
| `prove_all.py` | proves all worlds, writes `certs/class_XX.pkl.gz`, sampled checks T5 (logs: `prove_all_*.log`) |
| `cert.py` | export of derivation trees; concrete replay; sampled semantic check of splits |
| `verify.py` | **clean-room verifier of the certificates** (T2); `--roots`, `--ore` |
| `coverage_test.py`, `coverage_all.py` | random end-to-end test T3 (logs `coverage_*.log`) |
| `exhaustive_small.py` | exhaustive end-to-end test T4 (logs `exhaustive7.log`, `exhaustive8min.log`) |
| `directed_test.py` | every class and shape instantiated directly from the definitions (part of T3) |
| `negative_control.py` | T7 |
| `t6.py`, `t7.py`, `t7b.py`, `t8.py` | mutation tests T6 |
| `summarize.py`, `show_cert.py`, `dump2.py` | statistics; printing certificates |
| `certs/` | the 3304 certificates (84 files, 9.6 MB) |
| `prove_all_ore.py`, `ore_mode.py`, `certs_ore/` | Ore-type variant (§9.2) |
| `oreprop.c`, `orebatch.sh`, `ore10.log` | property (O) (§9.1) |
| `gen.py`, `big1314.log` | tight graphs for refutation attempts (§9.4) |
| `minimal_filter.py`, `dirac*.g6` | small graph lists for T4 |
| `lemmas_d2.log`, `retry.log`, `retry.py`, `t1.py`…`t5.py` | logs / scratch of the first runs |

Reproduce: `python3 prove_all.py 1 0 0 1` (≈25 min; delete `certs/` first), then
`python3 verify.py --roots` (22 s), `python3 exhaustive_small.py < dirac7.g6` (≈10 min),
`python3 coverage_all.py`.
