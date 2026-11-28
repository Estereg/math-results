import Kazazi.Calc.Defs

/-!
# Semantic lemmas for the calculus: evaluation, reversal, known adjacencies
-/

namespace Kazazi.Calc

universe u

set_option linter.unusedSectionVars false

variable {V : Type u}

/-! ### Boolean helpers (used by the checker; evaluated by the kernel) -/

def atomEq (a b : Atom) : Bool := Nat.beq a.1 b.1 && (a.2 == b.2)

theorem atomEq_iff {a b : Atom} : atomEq a b = true ↔ a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp [atomEq, Nat.beq_eq_true_eq, Prod.mk.injEq]

/-- `{a, b}` occurs in the list (in either order). -/
def pairIn (a b : Atom) : List (Atom × Atom) → Bool
  | [] => false
  | p :: l => (atomEq p.1 a && atomEq p.2 b) || (atomEq p.1 b && atomEq p.2 a) || pairIn a b l

theorem pairIn_sound {a b : Atom} {l : List (Atom × Atom)} (h : pairIn a b l = true) :
    (a, b) ∈ l ∨ (b, a) ∈ l := by
  induction l with
  | nil => simp [pairIn] at h
  | cons p l ih =>
    simp only [pairIn, Bool.or_eq_true, Bool.and_eq_true, atomEq_iff] at h
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h
    · left; subst h1 h2; simp
    · right; subst h1 h2; simp
    · rcases ih h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- consecutive atoms of an arrangement -/
def consec (W : World) : List Item → List (Atom × Atom)
  | p :: q :: rest => (W.lastAtom p, W.firstAtom q) :: consec W (q :: rest)
  | _ => []

/-- known adjacencies: `E`, consecutive atoms of `X` and of `X'`. -/
def known (W : World) : List (Atom × Atom) := W.E ++ consec W W.xArr ++ consec W W.xp

/-- reversal of an arrangement -/
def revArr (W : World) (s : List Item) : List Item :=
  (s.map (fun p => (p.1, if W.isSeg p.1 then !p.2 else p.2))).reverse

/-! ### Evaluation -/

namespace Asg

variable (σ : Asg V) (W : World)

@[simp] theorem eval_nil : σ.eval W [] = [] := rfl
@[simp] theorem eval_cons (p : Item) (s : List Item) :
    σ.eval W (p :: s) = σ.evalItem W p ++ σ.eval W s := by simp [eval]
@[simp] theorem eval_append (s t : List Item) : σ.eval W (s ++ t) = σ.eval W s ++ σ.eval W t := by
  simp [eval]

theorem atom_normA (a : Atom) : σ.atom W (W.normA a) = σ.atom W a := by
  obtain ⟨i, s⟩ := a
  unfold atom World.normA item
  cases h : W.isSeg i <;> simp [h]

theorem item_ne [Fintype V] {σ : Asg V} {W : World} {F : SimpleGraph V} (hM : Model F W σ) (i : Nat) :
    σ.item W i ≠ [] := by
  unfold item
  split
  · exact hM.seg_ne i (by assumption)
  · simp

theorem evalItem_ne [Fintype V] {σ : Asg V} {W : World} {F : SimpleGraph V} (hM : Model F W σ) (p : Item) :
    σ.evalItem W p ≠ [] := by
  unfold evalItem; split <;> simp [item_ne hM]

theorem head?_some {l : List V} (hl : l ≠ []) (d : V) : l.head? = some (l.headD d) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => rfl

theorem getLast?_some {l : List V} (hl : l ≠ []) (d : V) : l.getLast? = some (l.getLastD d) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl]; rfl

theorem evalItem_head [Fintype V] {σ : Asg V} {W : World} {F : SimpleGraph V} (hM : Model F W σ) (p : Item) :
    (σ.evalItem W p).head? = some (σ.atom W (W.firstAtom p)) := by
  unfold World.firstAtom
  rw [atom_normA]
  have hne := item_ne hM p.1
  unfold evalItem atom
  cases p.2
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact head?_some hne _
  · simp only [↓reduceIte, List.head?_reverse]; exact getLast?_some hne _

theorem evalItem_last [Fintype V] {σ : Asg V} {W : World} {F : SimpleGraph V} (hM : Model F W σ) (p : Item) :
    (σ.evalItem W p).getLast? = some (σ.atom W (W.lastAtom p)) := by
  unfold World.lastAtom
  rw [atom_normA]
  have hne := item_ne hM p.1
  unfold evalItem atom
  cases p.2
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; exact getLast?_some hne _
  · simp only [↓reduceIte, List.getLast?_reverse, Bool.not_true, Bool.false_eq_true]
    exact head?_some hne _

theorem evalItem_flip (p : Item) :
    σ.evalItem W (p.1, if W.isSeg p.1 then !p.2 else p.2) = (σ.evalItem W p).reverse := by
  obtain ⟨i, d⟩ := p
  unfold evalItem item
  cases h : W.isSeg i <;> cases d <;> simp [h]

theorem eval_revArr (s : List Item) : σ.eval W (revArr W s) = (σ.eval W s).reverse := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp only [revArr, List.map_cons, List.reverse_cons, eval_append, eval_cons, eval_nil,
      List.append_nil, List.reverse_append] at ih ⊢
    rw [ih, evalItem_flip]

theorem eval_perm_index (s : List Item) :
    (σ.eval W s).Perm ((s.map Prod.fst).flatMap (σ.item W)) := by
  induction s with
  | nil => exact List.Perm.refl _
  | cons p s ih =>
    simp only [eval_cons, List.map_cons, List.flatMap_cons]
    refine List.Perm.append ?_ ih
    unfold evalItem
    split
    · exact List.reverse_perm _
    · exact List.Perm.refl _

theorem eval_perm {s t : List Item} (h : (s.map Prod.fst).Perm (t.map Prod.fst)) :
    (σ.eval W s).Perm (σ.eval W t) :=
  (eval_perm_index σ W s).trans ((h.flatMap_right _).trans (eval_perm_index σ W t).symm)

end Asg

theorem consec_sound [Fintype V] {F : SimpleGraph V} {W : World} {σ : Asg V} (hM : Model F W σ) :
    ∀ s : List Item, (σ.eval W s).IsChain F.Adj →
      ∀ pr ∈ consec W s, F.Adj (σ.atom W pr.1) (σ.atom W pr.2)
  | [], _ => by simp [consec]
  | [_], _ => by simp [consec]
  | p :: q :: rest, hch => by
    intro pr hpr
    simp only [consec, List.mem_cons] at hpr
    simp only [Asg.eval_cons] at hch
    rcases hpr with rfl | hpr
    · have := (List.isChain_append.1 hch).2.2 _ (Asg.evalItem_last hM p) _
        (by rw [List.head?_append, Asg.evalItem_head hM q]; rfl)
      exact this
    · exact consec_sound hM (q :: rest) (by simpa using (List.isChain_append.1 hch).2.1) pr hpr

theorem known_sound [Fintype V] {F : SimpleGraph V} {W : World} {σ : Asg V} (hM : Model F W σ) :
    ∀ pr ∈ known W, F.Adj (σ.atom W pr.1) (σ.atom W pr.2) := by
  intro pr hpr
  simp only [known, List.mem_append] at hpr
  rcases hpr with (h | h) | h
  · exact hM.hE pr h
  · exact consec_sound hM _ hM.hX.2.2 pr h
  · exact consec_sound hM _ hM.hXp.2.2 pr h

theorem pairIn_known [Fintype V] {F : SimpleGraph V} {W : World} {σ : Asg V} (hM : Model F W σ) {a b : Atom}
    (h : pairIn a b (known W) = true) : F.Adj (σ.atom W a) (σ.atom W b) := by
  rcases pairIn_sound h with h | h
  · exact known_sound hM _ h
  · exact (known_sound hM _ h).symm

end Kazazi.Calc
