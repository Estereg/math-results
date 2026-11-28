import Graffiti343.Annihilation
import Graffiti343.Domination
import Graffiti343.Components
import Mathlib.Data.Rat.Floor

/-!
# WOWII Conjecture 343

> If T is a tree on n > 2 vertices with degree 2 vertices, then
> γt ≤ A(T̄) + ⌈half of number of components of <D₂>⌉, where D₂ = {v | deg(v) = 2}.

Translation choices:
* tree: `T.IsTree` for a `SimpleGraph` on a `Fintype` (so `n = Fintype.card V`), `n > 2`;
* "with degree 2 vertices": `(degTwo T).Nonempty`, degrees taken in `T`;
* `γt`: `totalDominationNumber T` (Def. 94), `A(T̄)`: `annihilationNumber Tᶜ` (Def. 89 applied
  to the complement, Def. 31);
* number of components of `<D₂>`: `numCompDegTwo T`, i.e. `Nat.card` of the connected components
  of `T.induce D₂` (Defs. 100, 117);
* `⌈c/2⌉`: `⌈(c : ℚ) / 2⌉₊` in `graffiti_343`, and `(c + 1) / 2` in `graffiti_343_nat`; the two
  agree by `natCeil_half`.
-/

namespace Graffiti343

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `γt(T) ≤ ⌊n/2⌋ + ⌈c(<D₂>)/2⌉` for trees with `n ≥ 3` and `D₂ ≠ ∅`. -/
theorem totalDominationNumber_le_half_add (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 < Fintype.card V) (hD2 : (degTwo T).Nonempty) :
    totalDominationNumber T ≤ Fintype.card V / 2 + (numCompDegTwo T + 1) / 2 := by
  have hc := numCompDegTwo_pos hD2
  rcases support_bound hT hn with h | ⟨-, h⟩ <;>
    rcases card_supports_degTwo_le hT with h' | h' <;> omega

/-- **WOWII Conjecture 343**, natural-number form of the ceiling. -/
theorem graffiti_343_nat (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 < Fintype.card V) (hD2 : (degTwo T).Nonempty) :
    totalDominationNumber T ≤ annihilationNumber Tᶜ + (numCompDegTwo T + 1) / 2 :=
  (totalDominationNumber_le_half_add T hT hn hD2).trans
    (Nat.add_le_add_right (half_card_le_annihilationNumber Tᶜ) _)

/-- `⌈c/2⌉ = (c + 1) / 2` for natural `c`. -/
theorem natCeil_half (c : ℕ) : ⌈(c : ℚ) / 2⌉₊ = (c + 1) / 2 := by
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℚ) < 2)]
    exact_mod_cast (by omega : c ≤ (c + 1) / 2 * 2)
  · rcases Nat.eq_zero_or_pos ((c + 1) / 2) with h | h
    · rw [h]; exact Nat.zero_le _
    · obtain ⟨m, hm⟩ : ∃ m, (c + 1) / 2 = m + 1 := ⟨(c + 1) / 2 - 1, by omega⟩
      rw [hm, Nat.add_one_le_iff, Nat.lt_ceil, lt_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
      exact_mod_cast (by omega : m * 2 < c)

/-- **WOWII Conjecture 343.** If `T` is a tree on `n > 2` vertices with degree-2 vertices, then
`γt(T) ≤ A(T̄) + ⌈c(<D₂>)/2⌉`. -/
theorem graffiti_343 (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 < Fintype.card V) (hD2 : (degTwo T).Nonempty) :
    totalDominationNumber T ≤ annihilationNumber Tᶜ + ⌈((numCompDegTwo T : ℕ) : ℚ) / 2⌉₊ := by
  rw [natCeil_half]
  exact graffiti_343_nat T hT hn hD2

end Graffiti343
