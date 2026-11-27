import FranklE
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Defs

open Finset
namespace FranklA

/-- all subsets of `Fin 2` -/
abbrev P2 : Finset (Finset (Fin 2)) := Finset.univ
abbrev P1 : Finset (Finset (Fin 1)) := Finset.univ

-- (a) concrete union-closed family satisfies Frankl's conclusion with explicit witness
example : UnionClosed P2 := by unfold UnionClosed; decide
example : ∃ A ∈ P2, A.Nonempty := ⟨{0}, by decide, by decide⟩
example : P2.card ≤ 2 * (P2.filter (fun A => (0 : Fin 2) ∈ A)).card := by decide
-- {∅, {0}} on Fin 1
example : UnionClosed P1 := by unfold UnionClosed; decide
example : P1.card ≤ 2 * (P1.filter (fun A => (0 : Fin 1) ∈ A)).card := by decide
-- a hand-written family, not the full power set: {∅,{0},{0,1}} on Fin 2
def F3 : Finset (Finset (Fin 2)) := {∅, {0}, {0,1}}
example : UnionClosed F3 := by unfold UnionClosed F3; decide
example : F3.card ≤ 2 * (F3.filter (fun A => (0 : Fin 2) ∈ A)).card := by unfold F3; decide
-- and element 1 is NOT enough there (so the witness is meaningful)
example : ¬ F3.card ≤ 2 * (F3.filter (fun A => (1 : Fin 2) ∈ A)).card := by unfold F3; decide

-- (b) {∅} and ∅ are excluded by the hypothesis, and the conclusion would be false for them
example : ¬ ∃ A ∈ ({∅} : Finset (Finset (Fin 2))), A.Nonempty := by decide
example : ¬ ∃ A ∈ (∅ : Finset (Finset (Fin 2))), A.Nonempty := by decide
example : UnionClosed ({∅} : Finset (Finset (Fin 2))) := by unfold UnionClosed; decide
example : ∀ x : Fin 2, ¬ ({∅} : Finset (Finset (Fin 2))).card ≤
    2 * (({∅} : Finset (Finset (Fin 2))).filter (fun A => x ∈ A)).card := by decide
-- the empty family satisfies the conclusion's inequality trivially (0 ≤ 0) but is excluded anyway
example : ∃ x : Fin 2, (∅ : Finset (Finset (Fin 2))).card ≤
    2 * ((∅ : Finset (Finset (Fin 2))).filter (fun A => x ∈ A)).card := ⟨0, by decide⟩

-- (c) MWF → Frankl, and MWF applied directly with the constant weight 1
example (h : MWF) : Frankl := frankl_iff_mwf.2 h
example (h : MWF) : ∃ x : Fin 2, ∑ A ∈ P2, (fun _ => 1) A ≤ 2 * ∑ A ∈ P2.filter (fun A => x ∈ A), (fun _ : Finset (Fin 2) => 1) A :=
  h (Fin 2) P2 (fun _ => 1) (by unfold UnionClosed; decide) (fun _ _ _ _ _ => le_rfl)
    ⟨{0}, by decide, by decide, by decide⟩
-- Frankl → MWF specialisation
example (h : Frankl) : ∃ x : Fin 2, P2.card ≤ 2 * (P2.filter (fun A => x ∈ A)).card :=
  h (Fin 2) P2 (by unfold UnionClosed; decide) ⟨{0}, by decide, by decide⟩

-- (d) monotone weight on {∅,{0}} : ω ∅ = 0, ω {0} = 1, witness 0
def ωm : Finset (Fin 1) → ℕ := fun A => if A = ∅ then 0 else 1
example : ∀ A ∈ P1, ∀ B ∈ P1, A ⊆ B → ωm A ≤ ωm B := by unfold ωm; decide
example : ∑ A ∈ P1, ωm A ≤ 2 * ∑ A ∈ P1.filter (fun A => (0 : Fin 1) ∈ A), ωm A := by
  unfold ωm; decide
-- non-monotone weight 5 on ∅, 1 on {0}: everything else holds, conclusion FAILS for every x
def ωn : Finset (Fin 1) → ℕ := fun A => if A = ∅ then 5 else 1
example : UnionClosed P1 := by unfold UnionClosed; decide
example : ∃ A ∈ P1, A.Nonempty ∧ 0 < ωn A := ⟨{0}, by decide, by decide, by unfold ωn; decide⟩
example : ¬ ∀ A ∈ P1, ∀ B ∈ P1, A ⊆ B → ωn A ≤ ωn B := by unfold ωn; decide
example : ∀ x : Fin 1, ¬ (∑ A ∈ P1, ωn A ≤ 2 * ∑ A ∈ P1.filter (fun A => x ∈ A), ωn A) := by
  unfold ωn; decide
-- hence monotonicity is not vacuous: dropping it makes the statement false
example : ¬ (∀ (F : Finset (Finset (Fin 1))) (ω : Finset (Fin 1) → ℕ), UnionClosed F →
    (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) → ∃ x : Fin 1, ∑ A ∈ F, ω A ≤ 2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A) :=
  fun h => by
    obtain ⟨x, hx⟩ := h P1 ωn (by unfold UnionClosed; decide) ⟨{0}, by decide, by decide, by unfold ωn; decide⟩
    revert hx; revert x; unfold ωn; decide
-- weight positive only on ∅ (no nonempty member): conclusion false, so the "nonempty" clause matters
example : ¬ ∃ x : Fin 1, ∑ A ∈ P1, (fun A : Finset (Fin 1) => if A = ∅ then 1 else 0) A ≤
    2 * ∑ A ∈ P1.filter (fun A => x ∈ A), (fun A : Finset (Fin 1) => if A = ∅ then 1 else 0) A := by
  decide
-- but that weight is monotone? no: ω∅=1 > ω{0}=0.  Monotone, positive only at ∅ is impossible when
-- the family has a nonempty member above ∅ (monotone forces positivity upward).

-- (e) HW conclusion for power sets, explicit w
theorem hw_fin2_witness : ∃ w : Fin 1 → ℚ, (∀ x, 0 ≤ w x) ∧ (∑ x ∈ P1.biUnion id, w x = 1) ∧
    ∀ V ⊆ P1, (∀ A ∈ V, ∀ B ∈ P1, A ⊆ B → B ∈ V) →
      0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1) := by
  refine ⟨fun _ => 1, fun _ => by norm_num, by decide +kernel, ?_⟩
  decide +kernel
example : ∃ w : Fin 2 → ℚ, (∀ x, 0 ≤ w x) ∧ (∑ x ∈ P2.biUnion id, w x = 1) ∧
    ∀ V ⊆ P2, (∀ A ∈ V, ∀ B ∈ P2, A ⊆ B → B ∈ V) →
      0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1) := by
  refine ⟨fun _ => 1/2, fun _ => by norm_num, by decide +kernel, ?_⟩
  decide +kernel
theorem hw_fin2_check : True := trivial
-- the up-set condition matters: V = {∅} is not an up-set and has negative sum
example : (∑ A ∈ ({∅} : Finset (Finset (Fin 1))), (2 * ∑ x ∈ A, (fun _ : Fin 1 => (1:ℚ)) x - 1)) < 0 := by
  decide +kernel
-- HW → Frankl instance
example (h : HW) : Frankl := hw_imp_frankl h

end FranklA
#print axioms FranklA.hw_fin2_witness

