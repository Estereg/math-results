/-
Corollary C1 of notes/ADDENDA.md, and the `(3 - √5)/2` theorem in the shape of formal-conjectures.

* `hereditary_golden`    : the LP-dual form of `FranklK.union_closed_weighted`: every union-closed
                           family with a nonempty member has a probability vector `w` on its ground
                           set with `∑_{A ∈ V} w(A) ≥ ((3 - √5)/2) |V|` for every up-set `V`.
* `union_closed_freq_any` : `FranklK.union_closed_freq` for a ground type in any universe, with no
                           `Fintype` assumption, stated as `UnionClosed.union_closed` of
                           formal-conjectures with `1/2` replaced by `(3 - √5)/2`.

The constant `(3 - √5)/2 ≈ 0.382` is below `1/2`; this is not Frankl's conjecture.
-/
import FranklK
import FranklDual
import FranklStatement

open Finset

namespace FranklC1

universe u

/-- **Corollary C1, dual form.** -/
theorem hereditary_golden (α : Type) [Fintype α] [DecidableEq α] (F : Finset (Finset α))
    (hUC : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ w : α → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x ∈ F.biUnion id, w x = 1) ∧
      ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) →
        (3 - Real.sqrt 5) / 2 * V.card ≤ ∑ A ∈ V, ∑ x ∈ A, w x :=
  (FranklA.weighted_iff_hereditary _ F hUC hne).1
    (fun ω hω hmono hpos => FranklK.union_closed_weighted α F hUC ω hω hmono hpos)

/-- **The `(3 - √5)/2` theorem for an arbitrary ground type**, in the form of
`UnionClosed.union_closed` of formal-conjectures. -/
theorem union_closed_freq_any (n : Type u) [DecidableEq n] [Nonempty n] (A : Finset (Finset n))
    (hA : A ≠ {∅}) (hUC : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) :
    ∃ i : n, (3 - Real.sqrt 5) / 2 * (A.card : ℝ) ≤ ((A.filter (fun x => i ∈ x)).card : ℝ) := by
  classical
  rcases FranklA.eq_empty_or_exists_nonempty A hA with h0 | ⟨X₀, hX₀, hX₀ne⟩
  · subst h0
    obtain ⟨i⟩ := ‹Nonempty n›
    exact ⟨i, by simp⟩
  · set U := A.biUnion id
    have hU : ∀ X ∈ A, X ⊆ U := fun X hX x hx => mem_biUnion.2 ⟨X, hX, hx⟩
    have hinj := FranklA.encode_injOn U
    obtain ⟨y, hy⟩ := FranklK.union_closed_freq (Option (Fin U.card))
      (A.image (image (FranklA.encode U))) (FranklA.transport_unionClosed _ A hUC)
      (FranklA.transport_nonempty _ A hX₀ hX₀ne)
    rw [FranklA.transport_card _ A U hU hinj] at hy
    by_cases hyU : ∃ x ∈ U, FranklA.encode U x = y
    · obtain ⟨x, hxU, rfl⟩ := hyU
      rw [FranklA.transport_count _ A U hU hinj hxU] at hy
      exact ⟨x, hy⟩
    · exfalso
      push Not at hyU
      rw [FranklA.transport_count_zero _ A U hU hyU] at hy
      have hpos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 ⟨X₀, hX₀⟩
      have h5 : Real.sqrt 5 < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      push_cast at hy
      nlinarith

end FranklC1
