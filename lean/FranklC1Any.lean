/-
Corollary C1 (weighted `(3 - √5)/2` bound) for an arbitrary ground type.

`FranklK.union_closed_weighted` and `FranklC1.hereditary_golden` assume a `Fintype` ground type in
`Type`.  Here both are proved for a ground type `α : Type u` in any universe, with only
`DecidableEq α`, by transporting the family, the weight and the probability vector along
`FranklA.encode`, which is injective on the finite ground set `⋃ F`.

* `union_closed_weighted_any` : every union-closed `F` and every monotone `ω ≥ 0` on `F`, positive
                                on a nonempty member, have an element `x ∈ ⋃ F` with
                                `((3 - √5)/2) ∑_A ω(A) ≤ ∑_{A ∋ x} ω(A)`.
* `hereditary_golden_any`     : the LP-dual form: a probability vector `w` on `⋃ F` with
                                `∑_{A ∈ V} w(A) ≥ ((3 - √5)/2) |V|` for every up-set `V` of `F`.

The constant `(3 - √5)/2 ≈ 0.382` is below `1/2`; this is not Frankl's conjecture.
-/
import FranklC1

open Finset

namespace FranklC1

universe u

variable {α : Type u} [DecidableEq α]

/-- Pushforward of a weight along `image e`: the total weight of the preimages in `F`. -/
noncomputable def pushWeight {γ : Type} [DecidableEq γ] (e : α → γ) (F : Finset (Finset α)) (ω : Finset α → ℝ)
    (A' : Finset γ) : ℝ :=
  ∑ A ∈ F.filter (fun A => A.image e = A'), ω A

omit [DecidableEq α] in
theorem pushWeight_image {γ : Type} [DecidableEq γ] {e : α → γ} {F : Finset (Finset α)}
    {U : Finset α} (hU : ∀ A ∈ F, A ⊆ U) (he : Set.InjOn e U) (ω : Finset α → ℝ)
    {A : Finset α} (hA : A ∈ F) : pushWeight e F ω (A.image e) = ω A := by
  unfold pushWeight
  have : F.filter (fun B => B.image e = A.image e) = {A} := by
    ext B
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hB, h⟩
      exact FranklA.image_injOn_of_subset he (hU B hB) (hU A hA) h
    · rintro rfl
      exact ⟨hA, rfl⟩
  rw [this, sum_singleton]

/-- **Corollary C1 for an arbitrary ground type** (any universe, no `Fintype`). -/
theorem union_closed_weighted_any (F : Finset (Finset α)) (hUC : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (ω : Finset α → ℝ) (hω : ∀ A ∈ F, 0 ≤ ω A) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B)
    (hpos : ∃ A ∈ F, A.Nonempty ∧ 0 < ω A) :
    ∃ x ∈ F.biUnion id,
      (3 - Real.sqrt 5) / 2 * ∑ A ∈ F, ω A ≤ ∑ A ∈ F.filter (fun A => x ∈ A), ω A := by
  classical
  set U := F.biUnion id
  have hU : ∀ A ∈ F, A ⊆ U := fun A hA x hx => mem_biUnion.2 ⟨A, hA, hx⟩
  set e := FranklA.encode U
  have hinj : Set.InjOn e U := FranklA.encode_injOn U
  set F' := F.image (image e)
  set ω' := pushWeight e F ω
  have hω'F : ∀ A ∈ F, ω' (A.image e) = ω A := fun A hA => pushWeight_image hU hinj ω hA
  have himg : Set.InjOn (image e) (F : Set (Finset α)) := fun A hA B hB h =>
    FranklA.image_injOn_of_subset hinj (hU A hA) (hU B hB) h
  have hsum : ∀ G ⊆ F, ∑ A' ∈ G.image (image e), ω' A' = ∑ A ∈ G, ω A := by
    intro G hG
    rw [sum_image fun A hA B hB h => himg (hG hA) (hG hB) h]
    exact sum_congr rfl fun A hA => hω'F A (hG hA)
  obtain ⟨A₁, hA₁, hA₁ne, hA₁pos⟩ := hpos
  obtain ⟨y, hy⟩ := FranklK.union_closed_weighted (Option (Fin U.card)) F'
    (FranklA.transport_unionClosed _ F hUC) ω'
    (fun A' hA' => by obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'; rw [hω'F A hA]; exact hω A hA)
    (fun A' hA' B' hB' hAB => by
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
      rw [hω'F A hA, hω'F B hB]
      refine hmono A hA B hB fun x hx => ?_
      exact (FranklA.mem_image_iff_of_injOn hinj (hU B hB) (hU A hA hx)).1
        (hAB (mem_image_of_mem e hx)))
    ⟨A₁.image e, mem_image_of_mem _ hA₁, hA₁ne.image e, by rw [hω'F A₁ hA₁]; exact hA₁pos⟩
  rw [hsum F Subset.rfl] at hy
  have htot : 0 < ∑ A ∈ F, ω A :=
    lt_of_lt_of_le hA₁pos (single_le_sum (fun A hA => hω A hA) hA₁)
  have h5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  by_cases hyU : ∃ x ∈ U, e x = y
  · obtain ⟨x, hxU, rfl⟩ := hyU
    have hf : F'.filter (fun A' => e x ∈ A') = (F.filter (fun A => x ∈ A)).image (image e) := by
      rw [filter_image]
      congr 1
      exact filter_congr fun A hA => FranklA.mem_image_iff_of_injOn hinj (hU A hA) hxU
    rw [hf, hsum _ (filter_subset _ _)] at hy
    exact ⟨x, hxU, hy⟩
  · exfalso
    push Not at hyU
    have hf : F'.filter (fun A' => y ∈ A') = ∅ := by
      rw [filter_eq_empty_iff]
      intro A' hA' hyA'
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hyA'
      exact hyU x (hU A hA hx) rfl
    rw [hf, sum_empty] at hy
    nlinarith

/-- **Corollary C1, dual form, for an arbitrary ground type** (any universe, no `Fintype`). -/
theorem hereditary_golden_any (F : Finset (Finset α)) (hUC : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ w : α → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x ∈ F.biUnion id, w x = 1) ∧
      ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) →
        (3 - Real.sqrt 5) / 2 * V.card ≤ ∑ A ∈ V, ∑ x ∈ A, w x := by
  classical
  set U := F.biUnion id
  have hU : ∀ A ∈ F, A ⊆ U := fun A hA x hx => mem_biUnion.2 ⟨A, hA, hx⟩
  set e := FranklA.encode U
  have hinj : Set.InjOn e U := FranklA.encode_injOn U
  set F' := F.image (image e)
  have himg : Set.InjOn (image e) (F : Set (Finset α)) := fun A hA B hB h =>
    FranklA.image_injOn_of_subset hinj (hU A hA) (hU B hB) h
  obtain ⟨A₀, hA₀, hA₀ne⟩ := hne
  obtain ⟨w', hw'0, hw'1, hw'V⟩ := hereditary_golden (Option (Fin U.card)) F'
    (FranklA.transport_unionClosed _ F hUC) (FranklA.transport_nonempty _ F hA₀ hA₀ne)
  have hsumA : ∀ A ⊆ U, ∑ y ∈ A.image e, w' y = ∑ x ∈ A, w' (e x) := fun A hA =>
    sum_image fun x hx y hy h => hinj (hA hx) (hA hy) h
  refine ⟨fun x => w' (e x), fun x => hw'0 _, ?_, ?_⟩
  · have hU' : F'.biUnion id = U.image e := by
      ext y
      simp only [mem_biUnion, mem_image, id, F', U]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, hy⟩
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        exact ⟨x, ⟨A, hA, hx⟩, rfl⟩
      · rintro ⟨x, ⟨A, hA, hx⟩, rfl⟩
        exact ⟨A.image e, ⟨A, hA, rfl⟩, mem_image_of_mem e hx⟩
    rw [← hsumA U Subset.rfl, ← hU']
    exact hw'1
  · intro V hVF hup
    have hV' := hw'V (V.image (image e)) (image_subset_image hVF) (by
      intro A' hA' B' hB' hAB
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
      obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
      refine mem_image_of_mem _ (hup A hA B hB fun x hx => ?_)
      exact (FranklA.mem_image_iff_of_injOn hinj (hU B hB) (hU A (hVF hA) hx)).1
        (hAB (mem_image_of_mem e hx)))
    have hcard : (V.image (image e)).card = V.card :=
      card_image_of_injOn fun A hA B hB h => himg (hVF hA) (hVF hB) h
    rw [hcard, sum_image fun A hA B hB h => himg (hVF hA) (hVF hB) h] at hV'
    rw [sum_congr rfl fun A hA => hsumA A (hU A (hVF hA))] at hV'
    exact hV'

end FranklC1
