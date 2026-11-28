import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Multiset.Sort

/-!
# WOWII Conjecture 343: definitions

Each definition follows the Written on the Wall II catalogue (`definitions.json`, fetched
2026-11-27); the catalogue number is given in each docstring.
-/

namespace Graffiti343

open Finset SimpleGraph

variable {V : Type*} [Fintype V]

/-- Def. 94: `D` is a *total dominating set* of `G` if every vertex of `G` is adjacent to a
vertex of `D`. -/
def IsTotalDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- Def. 94: the *total domination number* `γt(G)` is the size of a smallest total dominating
set. (For a graph with an isolated vertex there is no total dominating set and this `sInf` is
`0`; that case never arises below, because trees on at least two vertices have none.) -/
noncomputable def totalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, IsTotalDominating G D ∧ D.card = k}

/-- The degree sequence `d₁ ≤ d₂ ≤ … ≤ dₙ` of `G`, in non-decreasing order. -/
def degreeSeq (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v => G.degree v).sort (· ≤ ·)

/-- Def. 89: the *annihilation number* `A(G)` is the largest integer `k` such that the sum of
the first `k` terms of the non-decreasing degree sequence is at most half the sum of the entire
sequence. (`k` ranges over `0, …, n`; `k = 0` always qualifies.) -/
def annihilationNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Nat.findGreatest (fun k => 2 * ((degreeSeq G).take k).sum ≤ (degreeSeq G).sum)
    (Fintype.card V)

/-- `D₂ = {v | deg(v) = 2}`, degrees taken in `G`. -/
def degTwo (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter fun v => G.degree v = 2

/-- Def. 117 applied to Def. 100: `c(<D₂>)`, the number of connected components of the subgraph
of `G` induced by `D₂`. -/
noncomputable def numCompDegTwo (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Nat.card (G.induce (degTwo G : Set V)).ConnectedComponent

/-- A *leaf* is a vertex of degree one; a *support vertex* is a vertex adjacent to a leaf. -/
def supports (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter fun s => ∃ l, G.degree l = 1 ∧ G.Adj s l

end Graffiti343
