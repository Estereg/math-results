import Kazazi.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card

/-!
# Lemma 1 of PROOF.md (generalised crossing lemma, "(GO)")

Let `F` have `δ(F) ≥ n/2`, let `y₁,…,yₙ` be any ordering of `V(F)` and `c, c'` any two vertices
(`c = c'` allowed). Then `c ~ y₁`, or `c' ~ yₙ`, or `c ~ y_{i+1}` and `c' ~ y_i` for some `i`.

`Dirac F` is the degree condition stated with `Set.ncard` (independent of decidability instances);
`dirac_iff` relates it to `SimpleGraph.degree`.
-/

namespace Kazazi

universe u

variable {V : Type u} [Fintype V]

/-- `δ(F) ≥ n/2`, i.e. `n ≤ 2 d(v)` for every vertex. -/
def Dirac (F : SimpleGraph V) : Prop := ∀ v, Fintype.card V ≤ 2 * (F.neighborSet v).ncard

theorem ncard_neighborSet (F : SimpleGraph V) [DecidableRel F.Adj] (v : V) :
    (F.neighborSet v).ncard = F.degree v := by
  rw [Set.ncard_eq_toFinset_card']; rfl

theorem dirac_iff (F : SimpleGraph V) [DecidableRel F.Adj] :
    Dirac F ↔ ∀ v, Fintype.card V ≤ 2 * F.degree v := by
  simp only [Dirac, ncard_neighborSet]

theorem Dirac.mono {F H : SimpleGraph V} (h : F ≤ H) (hF : Dirac F) : Dirac H := fun v =>
  (hF v).trans (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard (fun _ hx => h hx)))

omit [Fintype V] in
open Classical in
theorem countP_eq_ncard (l : List V) (hnd : l.Nodup) (hall : ∀ x, x ∈ l) (p : V → Prop) :
    l.countP (fun x => decide (p x)) = {x | p x}.ncard := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
    ← Set.ncard_coe_finset]
  congr 1
  ext x; simp [hall x]

theorem length_eq_card [DecidableEq V] (l : List V) (hnd : l.Nodup) (hall : ∀ x, x ∈ l) :
    l.length = Fintype.card V := by
  rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
  congr 1; ext x; simp [hall x]

open Classical in
/-- The pigeonhole step: if no consecutive pair `(a, b)` has `q a ∧ p b`, then
`#{i < n-1 : q yᵢ} + #{i ≥ 1 : p yᵢ} ≤ n - 1`. -/
theorem count_pairs {α : Type*} (p q : α → Prop) :
    ∀ l : List α, (∀ L1 a b L2, l = L1 ++ a :: b :: L2 → ¬ (q a ∧ p b)) →
      l.dropLast.countP (fun x => decide (q x)) + l.tail.countP (fun x => decide (p x)) ≤
        l.length - 1
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: t, h => by
    have ih := count_pairs p q (b :: t) (fun L1 x y L2 hl => h (a :: L1) x y L2 (by simp [hl]))
    have hab : ¬ (q a ∧ p b) := h [] a b t rfl
    have e1 : (a :: b :: t).dropLast = a :: (b :: t).dropLast := rfl
    rw [e1, List.tail_cons, List.countP_cons, List.countP_cons]
    simp only [List.tail_cons, List.length_cons] at ih ⊢
    by_cases hq : q a <;> by_cases hp : p b <;> simp_all <;> omega

/-- **Lemma 1** (generalised crossing lemma). For a non-empty ordering `Y` of `V(F)`. -/
theorem lemma1 [DecidableEq V] (F : SimpleGraph V) (hF : Dirac F) (Y : List V) (hnd : Y.Nodup)
    (hall : ∀ x, x ∈ Y) (hne : Y ≠ []) (c c' : V) :
    (∃ y, Y.head? = some y ∧ F.Adj c y) ∨ (∃ y, Y.getLast? = some y ∧ F.Adj c' y) ∨
      ∃ L1 a b L2, Y = L1 ++ a :: b :: L2 ∧ F.Adj c' a ∧ F.Adj c b := by
  classical
  by_contra hcon
  simp only [not_or, not_exists, not_and] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hcount := count_pairs (F.Adj c) (F.Adj c') Y (fun L1 a b L2 hY ⟨ha, hb⟩ =>
    h3 L1 a b L2 hY ha hb)
  -- `#N(c) = #{i ≥ 1 : c ~ yᵢ}` since `c ≁ y₁`
  obtain ⟨y0, Yt, rfl⟩ : ∃ y0 Yt, Y = y0 :: Yt := by
    cases Y with
    | nil => exact absurd rfl hne
    | cons a l => exact ⟨a, l, rfl⟩
  have hc : (y0 :: Yt).countP (fun x => decide (F.Adj c x)) =
      Yt.countP (fun x => decide (F.Adj c x)) := by
    rw [List.countP_cons]; simp [h1 y0 rfl]
  -- `#N(c') = #{i < n : c' ~ yᵢ}` since `c' ≁ yₙ`
  have hlast := List.dropLast_append_getLast hne
  have hc' : (y0 :: Yt).countP (fun x => decide (F.Adj c' x)) =
      (y0 :: Yt).dropLast.countP (fun x => decide (F.Adj c' x)) := by
    conv_lhs => rw [← hlast]
    rw [List.countP_append]
    simp [h2 _ (List.getLast?_eq_some_getLast hne)]
  have ec := countP_eq_ncard _ hnd hall (F.Adj c)
  have ec' := countP_eq_ncard _ hnd hall (F.Adj c')
  have hn := length_eq_card _ hnd hall
  have d1 := hF c
  have d2 := hF c'
  change Fintype.card V ≤ 2 * {x | F.Adj c x}.ncard at d1
  change Fintype.card V ≤ 2 * {x | F.Adj c' x}.ncard at d2
  simp only [List.tail_cons, List.length_cons] at hcount hn
  omega

end Kazazi
