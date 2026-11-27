/-
The hereditary form HW implies the monotone-weighted form MWF (the easy half of the LP duality),
hence HW implies Frankl's conjecture.  The converse MWF → HW (minimax / LP duality) is not
formalized.
-/
import FranklD

open Finset

namespace FranklA

/-- The hereditary weighted form: one probability vector `w` on the ground set such that every
up-set of the family has nonnegative total `w`-imbalance. -/
def HW : Prop :=
  ∀ (β : Type) [DecidableEq β] (F : Finset (Finset β)),
    UnionClosed F → (∃ A ∈ F, A.Nonempty) →
      ∃ w : β → ℚ, (∀ x, 0 ≤ w x) ∧ (∑ x ∈ F.biUnion id, w x = 1) ∧
        ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) →
          0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1)

variable {β : Type} [DecidableEq β]

/-- Layer-cake: a function that is nonnegative in total on every up-set is nonnegative against
every monotone natural-number weight. -/
theorem layer_cake (F : Finset (Finset β)) (ω : Finset β → ℕ)
    (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) (c : Finset β → ℚ)
    (hc : ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, c A) :
    0 ≤ ∑ A ∈ F, (ω A : ℚ) * c A := by
  classical
  have key : ∑ A ∈ F, (ω A : ℚ) * c A =
      ∑ t ∈ range (F.sup ω), ∑ A ∈ F.filter (fun A => t < ω A), c A := by
    have h1 : ∀ A ∈ F, (ω A : ℚ) * c A =
        ∑ t ∈ range (F.sup ω), (if t < ω A then c A else 0) := by
      intro A hA
      have hle : ω A ≤ F.sup ω := Finset.le_sup hA
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 2
      have : (range (F.sup ω)).filter (fun t => t < ω A) = range (ω A) := by
        ext t
        simp only [mem_filter, mem_range]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨lt_of_lt_of_le h hle, h⟩
      rw [this, card_range]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_filter]
  rw [key]
  refine sum_nonneg fun t _ => ?_
  refine hc _ (filter_subset _ _) ?_
  intro A hA B hB hAB
  rw [mem_filter] at hA ⊢
  exact ⟨hB, lt_of_lt_of_le hA.2 (hmono A hA.1 B hB hAB)⟩

/-- **HW implies MWF.** -/
theorem hw_imp_mwf : HW → MWF := by
  intro h β _ F ω hUC hmono hpos
  classical
  obtain ⟨A₁, hA₁, hA₁ne, _⟩ := hpos
  obtain ⟨w, hw0, hw1, hV⟩ := h β F hUC ⟨A₁, hA₁, hA₁ne⟩
  have hL := layer_cake F ω hmono (fun A => 2 * ∑ x ∈ A, w x - 1) hV
  by_contra hcon
  push Not at hcon
  -- swap the double sum
  have hswap : ∑ A ∈ F, (ω A : ℚ) * ∑ x ∈ A, w x =
      ∑ x ∈ F.biUnion id, w x * ((∑ A ∈ F.filter (fun A => x ∈ A), ω A : ℕ) : ℚ) := by
    have h1 : ∀ A ∈ F, (ω A : ℚ) * ∑ x ∈ A, w x =
        ∑ x ∈ F.biUnion id, (if x ∈ A then w x * (ω A : ℚ) else 0) := by
      intro A hA
      have hsub : A ⊆ F.biUnion id := fun x hx => mem_biUnion.2 ⟨A, hA, hx⟩
      rw [← sum_filter, mul_sum]
      have : (F.biUnion id).filter (fun x => x ∈ A) = A := by
        ext x
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [this]
      exact sum_congr rfl fun x _ => mul_comm _ _
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter]
    push_cast
    rw [mul_sum]
  have hexp : ∑ A ∈ F, (ω A : ℚ) * (2 * ∑ x ∈ A, w x - 1) =
      2 * ∑ x ∈ F.biUnion id, w x * ((∑ A ∈ F.filter (fun A => x ∈ A), ω A : ℕ) : ℚ) -
        ((∑ A ∈ F, ω A : ℕ) : ℚ) := by
    rw [← hswap]
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun A _ => by ring
  rw [hexp] at hL
  -- every element is deficient by at least one
  have hdef : ∀ x ∈ F.biUnion id,
      w x * (2 * ((∑ A ∈ F.filter (fun A => x ∈ A), ω A : ℕ) : ℚ)) ≤
        w x * (((∑ A ∈ F, ω A : ℕ) : ℚ) - 1) := by
    intro x _
    refine mul_le_mul_of_nonneg_left ?_ (hw0 x)
    have := hcon x
    have h' : ((2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A + 1 : ℕ) : ℚ) ≤
        ((∑ A ∈ F, ω A : ℕ) : ℚ) := by exact_mod_cast this
    push_cast at h' ⊢
    linarith
  have hsum := sum_le_sum hdef
  rw [← sum_mul, hw1, one_mul] at hsum
  have e : ∑ x ∈ F.biUnion id,
      w x * (2 * ((∑ A ∈ F.filter (fun A => x ∈ A), ω A : ℕ) : ℚ)) =
      2 * ∑ x ∈ F.biUnion id, w x * ((∑ A ∈ F.filter (fun A => x ∈ A), ω A : ℕ) : ℚ) := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [e] at hsum
  linarith

/-- **HW implies Frankl's conjecture.** -/
theorem hw_imp_frankl : HW → Frankl := fun h => frankl_iff_mwf.2 (hw_imp_mwf h)

end FranklA
