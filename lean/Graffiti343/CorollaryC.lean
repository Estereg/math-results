import Graffiti343.TheoremB
import Graffiti343.Main

/-!
# Corollary C and Conjecture 343 without the hypothesis `D₂ ≠ ∅`

For every tree `T` on `n ≥ 3` vertices,
`γt(T) ≤ ⌊n/2⌋ + ⌈c(<D₂>)/2⌉ ≤ min(A(T̄), A(T)) + ⌈c(<D₂>)/2⌉`.

From Theorem B: if `T` is not exceptional, `γt ≤ ⌊(n + c₂)/2⌋ ≤ ⌊n/2⌋ + ⌈c₂/2⌉`; if `T` is
exceptional, `n` is even and `γt ≤ ⌊(n + c₂ + 1)/2⌋ = n/2 + ⌈c₂/2⌉`. Then Fact 1
(`half_card_le_annihilationNumber`) applied to `T̄` and to `T`.
-/

namespace Graffiti343

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Corollary C**, first inequality: `γt(T) ≤ ⌊n/2⌋ + ⌈c(<D₂>)/2⌉` for every tree with
`n ≥ 3` (natural-number form of the ceiling). -/
theorem corollary_C (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    totalDominationNumber T ≤ Fintype.card V / 2 + (numCompDegTwo T + 1) / 2 := by
  have hB := theorem_B hT hn
  unfold epsilon at hB
  split_ifs at hB with h
  · have := h.1
    omega
  · omega

/-- **Corollary C** with `A(T̄)` (natural-number form of the ceiling). -/
theorem corollary_C_compl_nat (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    totalDominationNumber T ≤ annihilationNumber Tᶜ + (numCompDegTwo T + 1) / 2 :=
  (corollary_C T hT hn).trans (Nat.add_le_add_right (half_card_le_annihilationNumber Tᶜ) _)

/-- **Corollary C** with `A(T)` (natural-number form of the ceiling). -/
theorem corollary_C_self_nat (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    totalDominationNumber T ≤ annihilationNumber T + (numCompDegTwo T + 1) / 2 :=
  (corollary_C T hT hn).trans (Nat.add_le_add_right (half_card_le_annihilationNumber T) _)

/-- **Corollary C** with the ceiling `⌈c/2⌉₊` over `ℚ`. -/
theorem corollary_C_ceil (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    totalDominationNumber T ≤ Fintype.card V / 2 + ⌈((numCompDegTwo T : ℕ) : ℚ) / 2⌉₊ := by
  rw [natCeil_half]
  exact corollary_C T hT hn

/-- **WOWII Conjecture 343 without the hypothesis `D₂ ≠ ∅`.** For every tree `T` on `n > 2`
vertices, `γt(T) ≤ A(T̄) + ⌈c(<D₂>)/2⌉`. Same form as `graffiti_343`, without `hD2`. -/
theorem graffiti_343_general (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    totalDominationNumber T ≤ annihilationNumber Tᶜ + ⌈((numCompDegTwo T : ℕ) : ℚ) / 2⌉₊ := by
  rw [natCeil_half]
  exact corollary_C_compl_nat T hT hn

/-- The variant with `A(T)` in place of `A(T̄)`: for every tree `T` on `n > 2` vertices,
`γt(T) ≤ A(T) + ⌈c(<D₂>)/2⌉`. -/
theorem graffiti_343_general_self (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    totalDominationNumber T ≤ annihilationNumber T + ⌈((numCompDegTwo T : ℕ) : ℚ) / 2⌉₊ := by
  rw [natCeil_half]
  exact corollary_C_self_nat T hT hn

end Graffiti343
