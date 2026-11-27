/-
The constant (3 − √5)/2, unconditionally.

Every union-closed family with monotone nonnegative weights has an element carrying at least
(3 − √5)/2 of the total weight; with constant weights, an element in at least (3 − √5)/2 of the
members.

Chain: `Sharp1.one_var_sharp` (Boppana's one-variable inequality, constant `φ = (1 + √5)/2`) →
`FranklJ` (two-variable inequality and parametric assembly, conditional on `OneVar φ`) →
`FranklH` (entropy induction) → `FranklG.transfer`.  This file only discharges the hypothesis
`OneVar φ` of `FranklJ`.

The constant (3 − √5)/2 ≈ 0.38197 is the best this method gives (the one-variable inequality is
sharp at `φ`).  It is NOT claimed to be optimal for union-closed families, and this is not
Frankl's conjecture, which asks for 1/2.  The unweighted statement is the 2022 theorem of
Alweiss–Huang–Sellke, Chase–Lovett, Pebody and Sawin, following Gilmer.
-/
import FranklJ
import Sharp1

open Finset

namespace FranklK

variable (α : Type) [Fintype α] [DecidableEq α]

/-- Boppana's inequality is the one-variable hypothesis of `FranklJ` at the golden ratio. -/
theorem oneVar_golden : FranklJ.OneVar ((1 + Real.sqrt 5) / 2) := Sharp1.one_var_sharp

/-- **Weighted union-closed theorem with constant (3 - √5)/2.** -/
theorem union_closed_weighted (F : Finset (Finset α)) (hUC : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (ω : Finset α → ℝ) (hω : ∀ A ∈ F, 0 ≤ ω A) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B)
    (hpos : ∃ A ∈ F, A.Nonempty ∧ 0 < ω A) :
    ∃ x : α, (3 - Real.sqrt 5) / 2 * ∑ A ∈ F, ω A ≤ ∑ A ∈ F.filter (fun A => x ∈ A), ω A :=
  FranklJ.W_golden α oneVar_golden F hUC ω hω hmono hpos

/-- Unweighted corollary (Gilmer; Alweiss–Huang–Sellke, Chase–Lovett, Pebody, Sawin). -/
theorem union_closed_freq (F : Finset (Finset α)) (hUC : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (3 - Real.sqrt 5) / 2 * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ) :=
  FranklG.W_imp_freq α _ (FranklJ.W_golden α oneVar_golden) F hUC hne

end FranklK
