/-
The constant 8/25, from an elementary inequality.

Every union-closed family with monotone nonnegative weights has an element carrying at least
8/25 of the total weight; with constant weights, an element in at least 8/25 of the members.

Chain: `EntIneq.two_var` (elementary two-variable entropy inequality with `K = 25/34`) →
`FranklH.weighted_of_twoVar` (independent coupling, induction on the ground set, transfer).
The numerical condition is `2 · (25/34) · (1 − 8/25) = 1`.

This file is an independent check with a weaker constant; `FranklK` does not use it.
-/
import FranklH
import EntIneq

open Finset

namespace FranklI

variable (α : Type) [Fintype α] [DecidableEq α]

/-- The two-variable inequality holds with constant `25/34`. -/
theorem twoVar : FranklH.TwoVar (25 / 34) := EntIneq.two_var

/-- The monotone-weighted statement of `FranklG` holds with constant `8/25`. -/
theorem W_8_25 : FranklG.W α (8 / 25) := by
  refine FranklH.weighted_of_twoVar (K := 25 / 34) ?_ twoVar ?_ ?_ <;> norm_num

/-- **Weighted union-closed theorem with constant 8/25**, stated without auxiliary definitions. -/
theorem union_closed_weighted (F : Finset (Finset α)) (hUC : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (ω : Finset α → ℝ) (hω : ∀ A ∈ F, 0 ≤ ω A) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B)
    (hpos : ∃ A ∈ F, A.Nonempty ∧ 0 < ω A) :
    ∃ x : α, 8 / 25 * ∑ A ∈ F, ω A ≤ ∑ A ∈ F.filter (fun A => x ∈ A), ω A :=
  W_8_25 α F hUC ω hω hmono hpos

/-- Unweighted corollary: some element lies in at least 8/25 of the members. -/
theorem union_closed_freq (F : Finset (Finset α)) (hUC : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (8 / 25 : ℝ) * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ) :=
  FranklG.W_imp_freq α (8 / 25) (W_8_25 α) F hUC hne

end FranklI
