/-
Faithfulness of `FranklA.Frankl`.

`FranklA.Frankl` quantifies over ground types in `Type` (universe 0) and assumes a nonempty
member.  The statement `UnionClosed.union_closed` of google-deepmind/formal-conjectures
(`FormalConjectures/Wikipedia/UnionClosed.lean`) quantifies over `n : Type*`, assumes
`[Nonempty n]` and `A ≠ {∅}`, and writes the conclusion over `ℚ`.  `frankl_iff_formalConjectures`
shows that the two are equivalent, at every universe level.

The transport lemmas (`transport_*`) move a family along a map that is injective on its ground
set; they are also used to state the `(3 - √5)/2` theorem for arbitrary ground types
(`FranklC1.lean`).

Nothing here proves Frankl's conjecture.
-/
import FranklA
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

open Finset

namespace FranklA

universe u v

section Transport

variable {β : Type u} {γ : Type v} [DecidableEq γ]

/-- `image f` is injective on subsets of a set on which `f` is injective. -/
theorem image_injOn_of_subset {f : β → γ} {U : Finset β} (hf : Set.InjOn f U)
    {A B : Finset β} (hA : A ⊆ U) (hB : B ⊆ U) (h : A.image f = B.image f) : A = B := by
  ext x
  constructor
  · intro hx
    have : f x ∈ B.image f := h ▸ mem_image_of_mem f hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 this
    rwa [← hf (hB hy) (hA hx) hyx]
  · intro hx
    have : f x ∈ A.image f := h.symm ▸ mem_image_of_mem f hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 this
    rwa [← hf (hA hy) (hB hx) hyx]

theorem mem_image_iff_of_injOn {f : β → γ} {U : Finset β} (hf : Set.InjOn f U)
    {A : Finset β} (hA : A ⊆ U) {x : β} (hx : x ∈ U) : f x ∈ A.image f ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := mem_image.1 h
    rwa [← hf (hA hy) hx hyx]
  · exact mem_image_of_mem f

variable (f : β → γ) (F : Finset (Finset β)) (U : Finset β)

theorem transport_card (hU : ∀ A ∈ F, A ⊆ U) (hf : Set.InjOn f U) :
    (F.image (image f)).card = F.card :=
  card_image_of_injOn fun A hA B hB h => image_injOn_of_subset hf (hU A hA) (hU B hB) h

theorem transport_count [DecidableEq β] (hU : ∀ A ∈ F, A ⊆ U) (hf : Set.InjOn f U) {x : β} (hx : x ∈ U) :
    ((F.image (image f)).filter (fun A => f x ∈ A)).card = (F.filter (fun A => x ∈ A)).card := by
  rw [filter_image]
  have e : F.filter (fun A => f x ∈ A.image f) = F.filter (fun A => x ∈ A) :=
    filter_congr fun A hA => mem_image_iff_of_injOn hf (hU A hA) hx
  rw [e]
  exact card_image_of_injOn fun A hA B hB h =>
    image_injOn_of_subset hf (hU A (mem_filter.1 hA).1) (hU B (mem_filter.1 hB).1) h

theorem transport_count_zero (hU : ∀ A ∈ F, A ⊆ U) {y : γ} (hy : ∀ x ∈ U, f x ≠ y) :
    ((F.image (image f)).filter (fun A => y ∈ A)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro A' hA' hyA'
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hyA'
  exact hy x (hU A hA hx) rfl

theorem transport_unionClosed [DecidableEq β] (hUC : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∀ A ∈ F.image (image f), ∀ B ∈ F.image (image f), A ∪ B ∈ F.image (image f) := by
  intro A' hA' B' hB'
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
  rw [← image_union]
  exact mem_image_of_mem _ (hUC A hA B hB)

theorem transport_nonempty {A : Finset β} (hA : A ∈ F) (hne : A.Nonempty) :
    ∃ A' ∈ F.image (image f), A'.Nonempty :=
  ⟨A.image f, mem_image_of_mem _ hA, hne.image f⟩

end Transport

section Encode

variable {β : Type u} [DecidableEq β]

/-- An encoding of `β` into a finite type of universe `0` that is injective on `U`. -/
noncomputable def encode (U : Finset β) (x : β) : Option (Fin U.card) :=
  if h : x ∈ U then some (U.equivFin ⟨x, h⟩) else none

theorem encode_injOn (U : Finset β) : Set.InjOn (encode U) U := by
  intro x hx y hy h
  simp only [mem_coe] at hx hy
  simp only [encode, hx, hy, dite_true, Option.some.injEq] at h
  exact congrArg Subtype.val (U.equivFin.injective h)

end Encode

/-- `UnionClosed.union_closed` of google-deepmind/formal-conjectures
(`FormalConjectures/Wikipedia/UnionClosed.lean`), with the ground type in universe `u`. -/
def FormalConjecturesFrankl : Prop :=
  ∀ (n : Type u) [DecidableEq n] [Nonempty n] (A : Finset (Finset n)),
    A ≠ {∅} → (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
      ∃ i : n, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun x => i ∈ x)).card

/-- A family other than `{∅}` either is empty or has a nonempty member. -/
theorem eq_empty_or_exists_nonempty {β : Type u} [DecidableEq β] (A : Finset (Finset β))
    (h : A ≠ {∅}) : A = ∅ ∨ ∃ X ∈ A, X.Nonempty := by
  by_cases hX : ∃ X ∈ A, X.Nonempty
  · exact Or.inr hX
  · left
    push Not at hX
    have hsub : A ⊆ {∅} := fun X hXA => by
      rw [mem_singleton]; exact hX X hXA
    rcases subset_singleton_iff.1 hsub with h0 | h1
    · exact h0
    · exact absurd h1 h

/-- **`FranklA.Frankl` is the union-closed sets conjecture as stated in formal-conjectures**,
at every universe level of the ground type. -/
theorem frankl_iff_formalConjectures : Frankl ↔ FormalConjecturesFrankl.{u} := by
  constructor
  · intro hF n _ _ A hA hUC
    classical
    rcases eq_empty_or_exists_nonempty A hA with h0 | ⟨X₀, hX₀, hX₀ne⟩
    · subst h0
      obtain ⟨i⟩ := ‹Nonempty n›
      exact ⟨i, by simp⟩
    · set U := A.biUnion id
      have hU : ∀ X ∈ A, X ⊆ U := fun X hX x hx => mem_biUnion.2 ⟨X, hX, hx⟩
      have hinj := encode_injOn U
      obtain ⟨y, hy⟩ := hF _ (A.image (image (encode U)))
        (transport_unionClosed _ A hUC) (transport_nonempty _ A hX₀ hX₀ne)
      rw [transport_card _ A U hU hinj] at hy
      by_cases hyU : ∃ x ∈ U, encode U x = y
      · obtain ⟨x, hxU, rfl⟩ := hyU
        rw [transport_count _ A U hU hinj hxU] at hy
        refine ⟨x, ?_⟩
        have : (A.card : ℚ) ≤ 2 * ((A.filter (fun X => x ∈ X)).card : ℚ) := by exact_mod_cast hy
        linarith
      · push Not at hyU
        rw [transport_count_zero _ A U hU hyU] at hy
        have : 0 < A.card := card_pos.2 ⟨X₀, hX₀⟩
        omega
  · intro hC β _ F hUC ⟨X₀, hX₀, hX₀ne⟩
    classical
    obtain ⟨b, hb⟩ := id hX₀ne
    have : Nonempty (ULift.{u} β) := ⟨ULift.up b⟩
    have hinj : Set.InjOn (ULift.up.{u} : β → ULift.{u} β) ↑(F.biUnion id) :=
      fun x _ y _ h => ULift.up_injective h
    have hU : ∀ X ∈ F, X ⊆ F.biUnion id := fun X hX x hx => mem_biUnion.2 ⟨X, hX, hx⟩
    have hne1 : F.image (image ULift.up.{u}) ≠ {∅} := by
      intro h
      have hm : X₀.image ULift.up.{u} ∈ F.image (image ULift.up.{u}) := mem_image_of_mem _ hX₀
      rw [h, mem_singleton, image_eq_empty] at hm
      exact hX₀ne.ne_empty hm
    obtain ⟨⟨x⟩, hx⟩ := hC (ULift.{u} β) (F.image (image ULift.up.{u})) hne1
      (transport_unionClosed _ F hUC)
    by_cases hxU : x ∈ F.biUnion id
    · rw [transport_card _ F _ hU hinj,
        transport_count (f := ULift.up.{u}) F _ hU hinj hxU] at hx
      refine ⟨x, ?_⟩
      have : (F.card : ℚ) ≤ 2 * ((F.filter (fun X => x ∈ X)).card : ℚ) := by linarith
      exact_mod_cast this
    · exfalso
      have hz := transport_count_zero (ULift.up.{u} : β → ULift.{u} β) F _ hU
        (y := ULift.up x) (fun z hz h => hxU (ULift.up_injective h ▸ hz))
      rw [hz, transport_card _ F _ hU hinj] at hx
      have : 0 < F.card := card_pos.2 ⟨X₀, hX₀⟩
      have : (0 : ℚ) < F.card := by exact_mod_cast this
      push_cast at hx
      linarith

end FranklA
