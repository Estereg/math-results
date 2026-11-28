import Kazazi.Lemma1

/-!
# The derivation calculus of PROOF.md §6: worlds and their meaning

A **world** has items `0,…,r-1`, each a *point* (one vertex) or a *segment* (a non-empty run of
consecutive vertices of unknown length). `X` is the sequence of all items in order, every segment
forward; `X'` (`xp`) is another arrangement (each entry `(i, d)`, `d = true` meaning item `i`
reversed). Facts are about **atoms** `(i, s)`: the first (`s = false`) or last (`s = true`) vertex of
item `i` in its forward direction (for a point both denote the point). `E` lists atom pairs known to
be adjacent, `NE` atom pairs known to be non-adjacent.

A **model** in a graph `F` with `δ(F) ≥ n/2` assigns a vertex `pt i` to every point and a non-empty
list `sg i` to every segment so that `X` and `X'` evaluate to Hamiltonian paths of `F` and the facts
hold. `Valid W`: in every model, `X ≈_F X'`.

Compared with PROOF.md §6, facts may mention ends of segments (not only points); this lets the root
worlds of the reduction have one segment per piece, the "shapes" being produced by the naming rule.
-/

namespace Kazazi.Calc

universe u

/-- `(index, reversed?)` -/
abbrev Item := Nat × Bool
/-- `(index, last end?)` -/
abbrev Atom := Nat × Bool

structure World where
  kinds : List Bool
  xp : List Item
  E : List (Atom × Atom)
  NE : List (Atom × Atom)
  deriving Repr, DecidableEq

namespace World

variable (W : World)

def size : Nat := W.kinds.length

/-- `true` iff item `i` is a segment. -/
def isSeg (i : Nat) : Bool := W.kinds.getD i false

/-- the arrangement `X = (0,+),…,(r-1,+)` -/
def xArr : List Item := (List.range W.size).map (fun i => (i, false))

/-- normal form of an atom (the side of a point is irrelevant and set to `false`) -/
def normA (a : Atom) : Atom := (a.1, W.isSeg a.1 && a.2)

/-- first vertex of an item in the direction of the arrangement -/
def firstAtom (p : Item) : Atom := W.normA (p.1, p.2)
/-- last vertex of an item in the direction of the arrangement -/
def lastAtom (p : Item) : Atom := W.normA (p.1, !p.2)

end World

/-- An assignment of vertices to the items. -/
structure Asg (V : Type u) where
  pt : Nat → V
  sg : Nat → List V

namespace Asg

variable {V : Type u} (σ : Asg V) (W : World)

/-- the vertices of item `i`, forward -/
def item (i : Nat) : List V := if W.isSeg i then σ.sg i else [σ.pt i]

def evalItem (p : Item) : List V := if p.2 then (σ.item W p.1).reverse else σ.item W p.1

def eval (s : List Item) : List V := s.flatMap (σ.evalItem W)

def atom (a : Atom) : V :=
  if a.2 then (σ.item W a.1).getLastD (σ.pt a.1) else (σ.item W a.1).headD (σ.pt a.1)

end Asg

/-- `σ` is a model of `W` in `F`. -/
structure Model {V : Type u} [Fintype V] (F : SimpleGraph V) (W : World) (σ : Asg V) : Prop where
  seg_ne : ∀ i, W.isSeg i = true → σ.sg i ≠ []
  hX : IsHamPath F (σ.eval W W.xArr)
  hXp : IsHamPath F (σ.eval W W.xp)
  hE : ∀ p ∈ W.E, F.Adj (σ.atom W p.1) (σ.atom W p.2)
  hNE : ∀ p ∈ W.NE, ¬ F.Adj (σ.atom W p.1) (σ.atom W p.2)

/-- The claim of a world: `X ≈_F X'` in every model. -/
def Valid (W : World) : Prop :=
  ∀ (V : Type u) [Fintype V] (F : SimpleGraph V), Dirac F → ∀ σ : Asg V, Model F W σ →
    Reach F (σ.eval W W.xArr) (σ.eval W W.xp)

end Kazazi.Calc
