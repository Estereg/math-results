import Kazazi.KL.Pieces
import Kazazi.Calc.Sem

/-!
# The class worlds of PROOF.md §5

A configuration of the Key Lemma cuts `P` at the boundaries `m` (the edge `e`), `j-1` (the move),
`c₁` (exit of `P`) and `c₂*` (exit of `P'`) into `k ≤ 5` pieces. Its **class** `CD` records
`k`, the piece-boundary indices `e` of `m`, `w` of `j-1`, `c1` of `c₁`, and `c2` = the index of the
exit of `P'` as a boundary of the word `P' = (K_w)ᴿ…(K_1)ᴿ K_{w+1}…K_k` (PROOF.md's
`(k; e, cw, c1, c2)`).

`gworld d` is the world with one segment per piece: `X = E_{c₁}(P)`, `X' = E_{c₂}(P')`, and as
hypotheses exactly those of §5: consecutive pieces of `P` are joined by an edge except at `e`;
`p₁ ~ p_j`; the exit conditions of `c₁` and of `c₂`; `u ≁ v`. `toWorld` renumbers the pieces along
`X` (so that `X` is the identity arrangement, as in the calculus).
-/

namespace Kazazi.KL

open Kazazi.Calc

universe u

structure CD where
  k : Nat
  e : Nat
  w : Nat
  c1 : Nat
  c2 : Nat
  deriving DecidableEq, Repr

namespace CD
variable (d : CD)
/-- the item boundary of `e` in the word of `P'` -/
def e' : Nat := if d.e < d.w then d.w - d.e else d.e
def uA : Atom := (d.e - 1, true)
def vA : Atom := (d.e, false)
/-- in `P'` the pair `(u, v)` appears as `(x', y')` -/
def x' : Atom := if d.e < d.w then d.vA else d.uA
def y' : Atom := if d.e < d.w then d.uA else d.vA
/-- the boundary of `P` corresponding to the boundary `c2` of `P'` -/
def c2s : Nat := if d.c2 ≤ d.w then d.w - d.c2 else d.c2

/-- the class conditions (PROOF.md §5: every internal piece boundary is marked) -/
def wf : Bool :=
  Nat.ble 1 d.e && Nat.blt d.e d.k && Nat.ble 1 d.w && Nat.blt d.w d.k && !(d.e == d.w) &&
  Nat.ble d.c1 d.k && !(d.c1 == d.e) && Nat.ble d.c2 d.k && !(d.c2 == d.e') &&
  (List.range (d.k + 1)).all (fun t => t == 0 || t == d.k || t == d.e || t == d.w || t == d.c1 ||
    t == d.c2s)
end CD

def joins (k e : Nat) : List (Atom × Atom) :=
  ((List.range (k - 1)).filter (fun t => !(t + 1 == e))).map (fun t => ((t, true), (t + 1, false)))

structure GWorld where
  x : List Item
  xp : List Item
  E : List (Atom × Atom)
  NE : List (Atom × Atom)

def gworld (d : CD) : GWorld where
  x := exitWord (zP d.k) d.c1 d.e
  xp := exitWord (zP' d.k d.w) d.c2 d.e'
  E := joins d.k d.e ++ [((0, false), (d.w, false))] ++ exitFacts (zP d.k) d.c1 d.e d.uA d.vA ++
    exitFacts (zP' d.k d.w) d.c2 d.e' d.x' d.y'
  NE := [(d.uA, d.vA)]

/-! ### renumbering along `X` -/

def posOf (x : List Item) (p : Nat) : Nat := x.findIdx (fun q => q.1 == p)
def dirOf (x : List Item) (p : Nat) : Bool :=
  match x[posOf x p]? with
  | some q => q.2
  | none => false
def renI (x : List Item) (q : Item) : Item := (posOf x q.1, q.2 != dirOf x q.1)

def toWorld (g : GWorld) : World where
  kinds := g.x.map (fun _ => true)
  xp := g.xp.map (renI g.x)
  E := g.E.map (fun pr => (renI g.x pr.1, renI g.x pr.2))
  NE := g.NE.map (fun pr => (renI g.x pr.1, renI g.x pr.2))

def occurs (x : List Item) (p : Nat) : Bool := x.any (fun r => r.1 == p)

/-- every piece mentioned in `X'` and in the facts occurs in `X` -/
def covers (g : GWorld) : Bool :=
  g.xp.all (fun q => occurs g.x q.1) &&
    (g.E ++ g.NE).all (fun pr => occurs g.x pr.1.1 && occurs g.x pr.2.1)

variable {V : Type u}

def renAsg (x : List Item) (τ : Nat → List V) (d0 : V) : Asg V where
  pt := fun _ => d0
  sg := fun r => pe τ (x.getD r (0, false))

theorem posOf_spec {x : List Item} {p : Nat} (h : occurs x p = true) :
    ∃ hlt : posOf x p < x.length, x[posOf x p].1 = p := by
  unfold occurs at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hrp⟩ := h
  unfold posOf
  have hlt : x.findIdx (fun q => q.1 == p) < x.length :=
    List.findIdx_lt_length_of_exists ⟨r, hr, hrp⟩
  exact ⟨hlt, by simpa using List.findIdx_getElem (w := hlt)⟩

theorem flatMap_range_getD (f : Item → List V) :
    ∀ l : List Item, (List.range l.length).flatMap (fun r => f (l.getD r (0, false))) = l.flatMap f
  | [] => rfl
  | q :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getD_cons_zero, List.flatMap_cons, Function.comp, Nat.succ_eq_add_one,
      List.getD_cons_succ]
    rw [flatMap_range_getD f l]

section
variable (g : GWorld) (τ : Nat → List V) (d0 : V)

theorem isSeg_toWorld (r : Nat) : (toWorld g).isSeg r = decide (r < g.x.length) := by
  unfold World.isSeg toWorld
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < g.x.length
  · simp [h]
  · simp [h, List.getElem?_eq_none (by omega : g.x.length ≤ r)]

theorem item_toWorld {r : Nat} (hr : r < g.x.length) :
    (renAsg g.x τ d0).item (toWorld g) r = pe τ g.x[r] := by
  unfold Asg.item
  rw [isSeg_toWorld]
  simp [hr, renAsg, List.getD_eq_getElem?_getD]

theorem pe_dir (p : Nat) (b dir : Bool) : (if (b != dir) then (pe τ (p, dir)).reverse else pe τ (p, dir)) = pe τ (p, b) := by
  cases b <;> cases dir <;> simp [pe]

theorem evalItem_renI {q : Item} (hq : occurs g.x q.1 = true) :
    (renAsg g.x τ d0).evalItem (toWorld g) (renI g.x q) = pe τ q := by
  obtain ⟨hlt, hp⟩ := posOf_spec hq
  unfold Asg.evalItem renI
  simp only
  rw [item_toWorld g τ d0 hlt]
  have hx : g.x[posOf g.x q.1] = (q.1, dirOf g.x q.1) := by
    unfold dirOf
    rw [List.getElem?_eq_getElem hlt]
    simp only
    ext
    · exact hp
    · rfl
  rw [hx]
  exact pe_dir τ q.1 q.2 _

theorem atom_renI {a : Atom} (ha : occurs g.x a.1 = true) :
    (renAsg g.x τ d0).atom (toWorld g) (renI g.x a) = patom τ d0 a := by
  obtain ⟨hlt, hp⟩ := posOf_spec ha
  unfold Asg.atom renI patom
  simp only
  rw [item_toWorld g τ d0 hlt]
  have hx : g.x[posOf g.x a.1] = (a.1, dirOf g.x a.1) := by
    unfold dirOf
    rw [List.getElem?_eq_getElem hlt]
    simp only
    ext
    · exact hp
    · rfl
  rw [hx]
  simp only [renAsg]
  obtain ⟨p, s⟩ := a
  cases s <;> cases dirOf g.x p <;>
    simp [pe, List.headD_eq_head?_getD, List.getLastD_eq_getLast?, List.head?_reverse,
      List.getLast?_reverse]

theorem eval_xArr_toWorld :
    (renAsg g.x τ d0).eval (toWorld g) (toWorld g).xArr = peval τ g.x := by
  have hs : (toWorld g).size = g.x.length := by simp [World.size, toWorld]
  unfold World.xArr Asg.eval peval
  rw [hs, List.flatMap_map, ← flatMap_range_getD (pe τ) g.x]
  apply List.flatMap_congr
  intro r hr
  rw [List.mem_range] at hr
  show (renAsg g.x τ d0).evalItem (toWorld g) (r, false) = _
  unfold Asg.evalItem
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [item_toWorld g τ d0 hr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl

theorem eval_xp_toWorld (hc : covers g = true) :
    (renAsg g.x τ d0).eval (toWorld g) (toWorld g).xp = peval τ g.xp := by
  unfold covers at hc
  rw [Bool.and_eq_true, List.all_eq_true] at hc
  have hxp : (toWorld g).xp = g.xp.map (renI g.x) := rfl
  unfold Asg.eval peval
  rw [hxp, List.flatMap_map]
  apply List.flatMap_congr
  intro q hq
  exact evalItem_renI g τ d0 (hc.1 q hq)

/-- a model at the level of pieces gives a model of the renumbered world -/
theorem model_toWorld [Fintype V] {F : SimpleGraph V} (hc : covers g = true)
    (hne : ∀ q ∈ g.x, τ q.1 ≠ []) (hX : IsHamPath F (peval τ g.x))
    (hXp : IsHamPath F (peval τ g.xp))
    (hE : ∀ pr ∈ g.E, F.Adj (patom τ d0 pr.1) (patom τ d0 pr.2))
    (hNE : ∀ pr ∈ g.NE, ¬ F.Adj (patom τ d0 pr.1) (patom τ d0 pr.2)) :
    Model F (toWorld g) (renAsg g.x τ d0) := by
  have hc' := hc
  unfold covers at hc'
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hc'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [isSeg_toWorld, decide_eq_true_eq] at hr
    simp only [renAsg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    have := hne g.x[r] (List.getElem_mem hr)
    unfold pe; split <;> simpa using this
  · rw [eval_xArr_toWorld]; exact hX
  · rw [eval_xp_toWorld g τ d0 hc]; exact hXp
  · intro pr hpr
    have hE' : (toWorld g).E = g.E.map (fun pr => (renI g.x pr.1, renI g.x pr.2)) := rfl
    rw [hE', List.mem_map] at hpr
    obtain ⟨q, hq, rfl⟩ := hpr
    have h2 := hc'.2 q (List.mem_append_left _ hq)
    rw [Bool.and_eq_true] at h2
    rw [atom_renI g τ d0 h2.1, atom_renI g τ d0 h2.2]
    exact hE q hq
  · intro pr hpr
    have hNE' : (toWorld g).NE = g.NE.map (fun pr => (renI g.x pr.1, renI g.x pr.2)) := rfl
    rw [hNE', List.mem_map] at hpr
    obtain ⟨q, hq, rfl⟩ := hpr
    have h2 := hc'.2 q (List.mem_append_right _ hq)
    rw [Bool.and_eq_true] at h2
    rw [atom_renI g τ d0 h2.1, atom_renI g τ d0 h2.2]
    exact hNE q hq

end

end Kazazi.KL
