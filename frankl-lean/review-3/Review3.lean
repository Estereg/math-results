/-
Review-3 scratch file (not part of the library).  Run from `lean/`:
  lake env lean ../frankl-lean/review-3/Review3.lean

1. `bs16`: Bruhn–Schaudt, "The journey of the union-closed sets conjecture" (arXiv:1309.3297v2),
   Theorem 16, restated in the reviewer's own words with universe `[k] = range k`, plus the
   hypothesis `∅ ∈ ℒ`, and derived from `FranklPoonen.poonen_theorem`.
2. `bs16_literal_false`: without `∅ ∈ ℒ` the literal Theorem 16 is false for `ℒ = {{0,1,2}}`.
   The failure of (i) is shown by an explicit 19-member family checked by `decide`, so it does
   not depend on `FranklPoonen.poonen`.
3. `not_fc_direct`: the agent's `not_fcFamily_triangle`, re-derived from the explicit family.
-/
import FranklPoonen

open Finset

namespace Review3

/-- B–S Thm 16 (i): every union-closed family `𝒜` (on any ground type, `ℒ` embedded along `e`)
containing `ℒ` has an abundant element in `[k]`. -/
def BSi (k : ℕ) (ℒ : Finset (Finset ℕ)) : Prop :=
  ∀ (γ : Type) [DecidableEq γ] (e : ℕ ↪ γ) (𝒜 : Finset (Finset γ)),
    (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∪ B ∈ 𝒜) → (∀ L ∈ ℒ, L.map e ∈ 𝒜) →
      ∃ i ∈ range k, (𝒜.card : ℝ) / 2 ≤ (𝒜.filter (fun A => e i ∈ A)).card

/-- B–S Thm 16 (ii): `c₁,…,c_k ≥ 0`, `∑ cᵢ = 1`, and `∑ cᵢ |𝒦ᵢ| ≥ |𝒦|/2` for every union-closed
`𝒦 ⊆ 2^[k]` with `𝒦 = ℒ ⊎ 𝒦`, where `ℒ ⊎ 𝒦 = {L ∪ K : L ∈ ℒ, K ∈ 𝒦}`. -/
def BSii (k : ℕ) (ℒ : Finset (Finset ℕ)) : Prop :=
  ∃ c : ℕ → ℝ, (∀ i ∈ range k, 0 ≤ c i) ∧ ∑ i ∈ range k, c i = 1 ∧
    ∀ 𝒦 ⊆ (range k).powerset, (∀ A ∈ 𝒦, ∀ B ∈ 𝒦, A ∪ B ∈ 𝒦) →
      𝒦 = (ℒ ×ˢ 𝒦).image (fun p => p.1 ∪ p.2) →
        (𝒦.card : ℝ) / 2 ≤ ∑ i ∈ range k, c i * (𝒦.filter (fun K => i ∈ K)).card

theorem bsi_iff (k : ℕ) (ℒ : Finset (Finset ℕ)) (hU : ℒ.biUnion id = range k) :
    BSi k ℒ ↔ FranklPoonen.FCFamily (ℒ.biUnion id) ℒ := by
  rw [hU]
  constructor
  · intro h γ _ e he F hF hL
    obtain ⟨i, hi, h⟩ := h γ ⟨e, he⟩ F hF (fun L hL' => by rw [map_eq_image]; exact hL L hL')
    refine ⟨i, hi, ?_⟩
    have : (F.card : ℝ) ≤ 2 * ((F.filter (fun A => e i ∈ A)).card : ℝ) := by
      simp only [Function.Embedding.coeFn_mk] at h; linarith
    exact_mod_cast this
  · intro h γ _ e 𝒜 h𝒜 hL
    obtain ⟨i, hi, h⟩ := h γ e e.injective 𝒜 h𝒜 (fun L hL' => by rw [← map_eq_image]; exact hL L hL')
    refine ⟨i, hi, ?_⟩
    have : (𝒜.card : ℝ) ≤ 2 * ((𝒜.filter (fun A => e i ∈ A)).card : ℝ) := by exact_mod_cast h
    linarith

theorem bsii_iff (k : ℕ) (ℒ : Finset (Finset ℕ)) (hU : ℒ.biUnion id = range k) :
    BSii k ℒ ↔ ∃ c, FranklPoonen.PoonenWeights ℒ c := by
  unfold BSii FranklPoonen.PoonenWeights FranklPoonen.uplus
  rw [hU]
  constructor
  · rintro ⟨c, h0, h1, h⟩
    exact ⟨c, h0, h1, fun 𝒦 h𝒦 hUC heq => by have := h 𝒦 h𝒦 hUC heq; linarith⟩
  · rintro ⟨c, h0, h1, h⟩
    exact ⟨c, h0, h1, fun 𝒦 h𝒦 hUC heq => by have := h 𝒦 h𝒦 hUC heq; linarith⟩

/-- **Bruhn–Schaudt Theorem 16, with the added hypothesis `∅ ∈ ℒ`.**  (B–S also assume `ℒ`
union-closed; that hypothesis is not needed.) -/
theorem bs16 (k : ℕ) (ℒ : Finset (Finset ℕ)) (hU : ℒ.biUnion id = range k) (h0 : ∅ ∈ ℒ) :
    BSi k ℒ ↔ BSii k ℒ :=
  (bsi_iff k ℒ hU).trans ((FranklPoonen.poonen_theorem ℒ h0).trans (bsii_iff k ℒ hU).symm)

/-! ### The literal Theorem 16 without `∅ ∈ ℒ` is false -/

/-- Poonen's construction for `ℒ = {[3]}` with tag points `3,4,5`, one per Farkas family
`{∅,{i},[3]}`: 19 members, each of `0,1,2` lies in 9 of them. -/
def P19 : Finset (Finset ℕ) :=
  {∅, {0, 1, 2},
   {4, 5}, {0, 4, 5}, {0, 1, 2, 4, 5},
   {3, 5}, {1, 3, 5}, {0, 1, 2, 3, 5},
   {3, 4}, {2, 3, 4}, {0, 1, 2, 3, 4},
   {3, 4, 5}, {0, 3, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}, {0, 1, 3, 4, 5}, {0, 2, 3, 4, 5},
   {1, 2, 3, 4, 5}, {0, 1, 2, 3, 4, 5}}

theorem P19_card : P19.card = 19 := by decide

theorem P19_uc : ∀ A ∈ P19, ∀ B ∈ P19, A ∪ B ∈ P19 := by decide

theorem P19_freq : ∀ i ∈ ({0, 1, 2} : Finset ℕ), (P19.filter (fun A => i ∈ A)).card = 9 := by
  decide

theorem P19_mem : ({0, 1, 2} : Finset ℕ) ∈ P19 := by decide

theorem not_bsi : ¬ BSi 3 {{0, 1, 2}} := by
  intro h
  obtain ⟨i, hi, hle⟩ := h ℕ (Function.Embedding.refl ℕ) P19 P19_uc (fun L hL => by
    rw [mem_singleton.1 hL]; simpa using P19_mem)
  have hi' : i ∈ ({0, 1, 2} : Finset ℕ) := by
    simp only [mem_range] at hi; simp only [mem_insert, mem_singleton]; omega
  simp only [Function.Embedding.refl_apply] at hle
  rw [P19_freq i hi', P19_card] at hle
  norm_num at hle

theorem bsii_triangle : BSii 3 {{0, 1, 2}} :=
  (bsii_iff 3 _ (by decide)).2 ⟨_, FranklPoonen.poonen_eq_form_needs_empty.1⟩

/-- **Literal B–S Theorem 16 fails for `ℒ = {{0,1,2}}`** (union-closed, universe `[3]`). -/
theorem bs16_literal_false :
    (∀ A ∈ ({{0, 1, 2}} : Finset (Finset ℕ)), ∀ B ∈ ({{0, 1, 2}} : Finset (Finset ℕ)),
      A ∪ B ∈ ({{0, 1, 2}} : Finset (Finset ℕ))) ∧
    ({{0, 1, 2}} : Finset (Finset ℕ)).biUnion id = range 3 ∧
    BSii 3 {{0, 1, 2}} ∧ ¬ BSi 3 {{0, 1, 2}} :=
  ⟨by decide, by decide, bsii_triangle, not_bsi⟩

/-- The agent's `not_fcFamily_triangle`, from the explicit family (no use of `poonen`). -/
theorem not_fc_direct : ¬ FranklPoonen.FCFamily ({0, 1, 2} : Finset ℕ) {{0, 1, 2}} := by
  intro h
  obtain ⟨x, hx, hle⟩ := h ℕ id Function.injective_id P19 P19_uc (fun B hB => by
    rw [mem_singleton.1 hB]; simpa using P19_mem)
  simp only [id] at hle
  rw [P19_freq x hx, P19_card] at hle
  omega

end Review3

#print axioms Review3.bs16
#print axioms Review3.bs16_literal_false
#print axioms Review3.not_fc_direct
