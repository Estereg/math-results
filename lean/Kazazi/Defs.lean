import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Logic.Relation

/-!
# Conjecture 7.8 of A. Kazazi (arXiv:2610.05068): definitions and statement

Paper, §1: "A backbite move on a Hamiltonian path `w₁ ⋯ wₙ` of a graph `G` chooses an endpoint,
say `w₁`, and an index `k ≥ 3` with `{w₁, w_k} ∈ E(G)`, adds the edge `{w₁, w_k}`, and deletes
`{w_{k-1}, w_k}`; the result is again a Hamiltonian path. The reconfiguration graph `R(G)` has the
Hamiltonian paths of `G` as its vertices, with two joined when a single backbite carries one to the
other […]. A Hamiltonian path and its reversal are the same vertex of `R(G)`."

Paper, Conjecture 7.8: "Let `G` be a graph on `n` vertices with minimum degree at least `n/2`. Then
the backbite reconfiguration graph `R(G)` is connected, that is, any two Hamiltonian paths of `G`
can be reconfigured into one another by a sequence of backbite moves."

Formal reading.
* A Hamiltonian path is a `List V` (the sequence `w₁ ⋯ wₙ`) that is duplicate-free, contains every
  vertex, and whose consecutive entries are adjacent (`IsHamPath`).
* `BBStep G P Q`: `Q` arises from `P` by one backbite at `w₁` (`front`), one backbite at `wₙ`
  (`back`), or `Q` is the reversal of `P` (`reverse`). The `reverse` constructor implements "a path
  and its reversal are the same vertex of `R(G)`": `Reach G P Q` holds iff the vertices `[P]`, `[Q]`
  of `R(G)` (paths up to reversal) lie in the same component.
* `Reach G` is the reflexive-transitive closure of `BBStep G`. Steps are defined on all lists; a step
  from a Hamiltonian path always produces a Hamiltonian path (`Kazazi.Reach.isHamPath` in
  `Kazazi/Basic.lean`), so the component of a Hamiltonian path in this relation consists of
  Hamiltonian paths, exactly as in `R(G)`.
* "minimum degree at least `n/2`" is `∀ v, Fintype.card V ≤ 2 * G.degree v`.

The statement `Conjecture78` quantifies over all finite vertex types, including `n ≤ 2`
(`n = 1`: the hypothesis fails; `n = 0, 2`: trivial).
-/

namespace Kazazi

universe u

variable {V : Type u}

/-- A Hamiltonian path of `G`: a duplicate-free sequence of all vertices, consecutive vertices
adjacent. -/
def IsHamPath [Fintype V] (G : SimpleGraph V) (P : List V) : Prop :=
  P.Nodup ∧ (∀ x, x ∈ P) ∧ P.IsChain G.Adj

/-- Backbite at the first vertex: for `P = (w₁,…,wₙ)` and an index `k`,
`(w_{k-1},…,w₁, w_k,…,wₙ)`. (Used with `3 ≤ k ≤ n` and `w₁ ~ w_k`.) -/
def backbiteFront (P : List V) (k : ℕ) : List V :=
  (P.take (k - 1)).reverse ++ P.drop (k - 1)

/-- Backbite at the last vertex `wₙ` with target `w_i` (`1 ≤ i ≤ n-2`, `wₙ ~ w_i`): adds `{w_i, wₙ}`,
deletes `{w_i, w_{i+1}}`, result `(w₁,…,w_i, wₙ, w_{n-1},…,w_{i+1})`. -/
def backbiteBack (P : List V) (i : ℕ) : List V :=
  P.take i ++ (P.drop i).reverse

/-- One edge of the reconfiguration graph `R(G)`, on paths written as lists, plus the
identification of a path with its reversal. -/
inductive BBStep (G : SimpleGraph V) : List V → List V → Prop
  /-- backbite at `w₁` with target `w_k`, `3 ≤ k ≤ n`, `w₁ ~ w_k` (indices are 1-based in the
  paper, `P[k-1] = w_k` here). -/
  | front (P : List V) (k : ℕ) (hk : 3 ≤ k) (hkn : k ≤ P.length)
      (hadj : G.Adj (P[0]'(by omega)) (P[k - 1]'(by omega))) : BBStep G P (backbiteFront P k)
  /-- backbite at `wₙ` with target `w_i`, `1 ≤ i ≤ n - 2`, `wₙ ~ w_i`. -/
  | back (P : List V) (i : ℕ) (hi : 1 ≤ i) (hin : i + 2 ≤ P.length)
      (hadj : G.Adj (P[P.length - 1]'(by omega)) (P[i - 1]'(by omega))) :
      BBStep G P (backbiteBack P i)
  /-- a path and its reversal are the same vertex of `R(G)`. -/
  | reverse (P : List V) : BBStep G P P.reverse

/-- `P` and `Q` lie in the same component of `R(G)`. -/
def Reach (G : SimpleGraph V) : List V → List V → Prop :=
  Relation.ReflTransGen (BBStep G)

/-- **Conjecture 7.8** (Kazazi): if `δ(G) ≥ n/2` then any two Hamiltonian paths of `G` are
connected by backbite moves. -/
def Conjecture78 : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, Fintype.card V ≤ 2 * G.degree v) →
    ∀ P Q : List V, IsHamPath G P → IsHamPath G Q → Reach G P Q

end Kazazi
