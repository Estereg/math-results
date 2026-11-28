/-
Local certificates (Poonen-type configurations) transfer to monotone weights and to up-sets.

A *certified configuration* `(X, 𝔅, c)` (notes/ADDENDA.md §3; PROOF.md, Consequence 2) is a finite
set `X`, a family `𝔅` of subsets of `X` and a weight `c ≥ 0` on `X` with `c(X) > 0` such that every
union-closed `𝒢 ⊆ 2^X` that is closed under union with the members of `𝔅` satisfies
`∑_{A ∈ 𝒢} (2 c(A) - c(X)) ≥ 0` (the weight condition of Poonen's characterisation of
FC-families).

* `upset_of_certified`  : if a union-closed `F` contains every member of `𝔅`, then
                           `∑_{A ∈ V} (2 c(A ∩ X) - c(X)) ≥ 0` for every up-set `V` of `F`
                           (PROOF.md, "local certificates are hereditary").
* `weighted_of_certified` : `∑_{x ∈ X} c_x (2 d_x - T) ≥ 0` for every monotone weight `ω ≥ 0`
                           on `F`, `d_x = ∑_{A ∋ x} ω A`, `T = ∑ ω` (ADDENDA §3, Lemma), and hence
                           some `x ∈ X` has `T ≤ 2 d_x` (`exists_of_certified`).
* `certified_small`     : `(X, {X}, 1)` is certified when `1 ≤ |X| ≤ 2`.
* `hwr_of_small_member` : a union-closed family with a member of size 1 or 2 satisfies the
                           hereditary form with a real probability vector.

The results here take the certified configuration as a hypothesis.  Poonen's theorem (an
FC-family has such a weight `c`) is proved in `FranklPoonen.lean` (`FranklPoonen.poonen`), which
gives `FranklPoonen.weighted_of_fcFamily`.  Nothing here proves Frankl's conjecture.
-/
import FranklDual

open Finset

namespace FranklA

variable {β : Type} [DecidableEq β]

/-- `(X, 𝔅, c)` is a certified configuration (Poonen's weight condition). -/
def Certified (X : Finset β) (𝔅 : Finset (Finset β)) (c : β → ℝ) : Prop :=
  (∀ x ∈ X, 0 ≤ c x) ∧ 0 < ∑ x ∈ X, c x ∧ (∀ B ∈ 𝔅, B ⊆ X) ∧
    ∀ 𝒢 ⊆ X.powerset, (∀ A ∈ 𝒢, ∀ A' ∈ 𝒢, A ∪ A' ∈ 𝒢) → (∀ A ∈ 𝒢, ∀ B ∈ 𝔅, A ∪ B ∈ 𝒢) →
      0 ≤ ∑ A ∈ 𝒢, (2 * ∑ x ∈ A, c x - ∑ x ∈ X, c x)

theorem eq_of_inter_sdiff {X A A' : Finset β} (h1 : A ∩ X = A' ∩ X) (h2 : A \ X = A' \ X) :
    A = A' := by
  ext y
  by_cases hy : y ∈ X
  · have := congrArg (fun S => y ∈ S) h1
    simpa [hy] using this
  · have := congrArg (fun S => y ∈ S) h2
    simpa [hy] using this

/-- **Local certificates are hereditary.**  If `F` is union-closed and contains every member of
`𝔅`, then every up-set `V` of `F` satisfies `∑_{A ∈ V} (2 c(A ∩ X) - c(X)) ≥ 0`. -/
theorem upset_of_certified {X : Finset β} {𝔅 : Finset (Finset β)} {c : β → ℝ}
    (hc : Certified X 𝔅 c) (F : Finset (Finset β)) (hUC : UnionClosed F) (h𝔅 : 𝔅 ⊆ F)
    (V : Finset (Finset β)) (hVF : V ⊆ F) (hup : ∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) :
    0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A ∩ X, c x - ∑ x ∈ X, c x) := by
  obtain ⟨-, -, h𝔅X, hcrit⟩ := hc
  rw [← sum_fiberwise_of_maps_to (g := fun A => A \ X) (t := V.image (fun A => A \ X))
    (fun A hA => mem_image_of_mem _ hA)]
  refine sum_nonneg fun R _ => ?_
  set W := V.filter (fun A => A \ X = R)
  have hinj : ∀ A ∈ W, ∀ A' ∈ W, A ∩ X = A' ∩ X → A = A' := by
    intro A hA A' hA' h
    exact eq_of_inter_sdiff h ((mem_filter.1 hA).2.trans (mem_filter.1 hA').2.symm)
  rw [← sum_image (f := fun S => 2 * ∑ x ∈ S, c x - ∑ x ∈ X, c x) hinj]
  refine hcrit _ ?_ ?_ ?_
  · intro S hS
    obtain ⟨A, -, rfl⟩ := mem_image.1 hS
    exact mem_powerset.2 inter_subset_right
  · intro S hS S' hS'
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hS
    obtain ⟨A', hA', rfl⟩ := mem_image.1 hS'
    obtain ⟨hAV, hAR⟩ := mem_filter.1 hA
    obtain ⟨hA'V, hA'R⟩ := mem_filter.1 hA'
    refine mem_image.2 ⟨A ∪ A', mem_filter.2 ⟨?_, ?_⟩, union_inter_distrib_right A A' X⟩
    · exact hup A hAV _ (hUC A (hVF hAV) A' (hVF hA'V)) subset_union_left
    · rw [union_sdiff_distrib, hAR, hA'R, union_self]
  · intro S hS B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hS
    obtain ⟨hAV, hAR⟩ := mem_filter.1 hA
    have hBX := h𝔅X B hB
    refine mem_image.2 ⟨A ∪ B, mem_filter.2 ⟨?_, ?_⟩, ?_⟩
    · exact hup A hAV _ (hUC A (hVF hAV) B (h𝔅 hB)) subset_union_left
    · rw [union_sdiff_distrib, hAR, sdiff_eq_empty_iff_subset.2 hBX, union_empty]
    · rw [union_inter_distrib_right, inter_eq_left.2 hBX]

/-- Double counting: `∑_A ω(A) c(A ∩ X) = ∑_{x ∈ X} c_x d_x`. -/
theorem sum_weight_inter (F : Finset (Finset β)) (X : Finset β) (c : β → ℝ)
    (ω : Finset β → ℝ) :
    ∑ A ∈ F, ω A * ∑ x ∈ A ∩ X, c x =
      ∑ x ∈ X, c x * ∑ A ∈ F.filter (fun A => x ∈ A), ω A := by
  have h1 : ∀ A ∈ F, ω A * ∑ x ∈ A ∩ X, c x = ∑ x ∈ X, if x ∈ A then c x * ω A else 0 := by
    intro A _
    rw [← sum_filter, mul_sum, inter_comm, ← filter_mem_eq_inter]
    exact sum_congr rfl fun x _ => mul_comm _ _
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, sum_filter]

/-- **FC-family transfer (ADDENDA §3, Lemma).**  If `F` is union-closed and contains every
member of `𝔅`, then `∑_{x ∈ X} c_x (2 d_x - T) ≥ 0` for every monotone weight `ω ≥ 0` on `F`. -/
theorem weighted_of_certified {X : Finset β} {𝔅 : Finset (Finset β)} {c : β → ℝ}
    (hc : Certified X 𝔅 c) (F : Finset (Finset β)) (hUC : UnionClosed F) (h𝔅 : 𝔅 ⊆ F)
    (ω : Finset β → ℝ) (hω : ∀ A ∈ F, 0 ≤ ω A) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) :
    0 ≤ ∑ x ∈ X, c x * (2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A - ∑ A ∈ F, ω A) := by
  have hL := layer_cake_real F ω hω hmono (fun A => 2 * ∑ x ∈ A ∩ X, c x - ∑ x ∈ X, c x)
    (fun V hVF hup => upset_of_certified hc F hUC h𝔅 V hVF hup)
  have e : ∑ A ∈ F, ω A * (2 * ∑ x ∈ A ∩ X, c x - ∑ x ∈ X, c x) =
      ∑ x ∈ X, c x * (2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A - ∑ A ∈ F, ω A) := by
    have h2 : ∑ A ∈ F, ω A * (2 * ∑ x ∈ A ∩ X, c x - ∑ x ∈ X, c x) =
        2 * ∑ A ∈ F, ω A * ∑ x ∈ A ∩ X, c x - (∑ x ∈ X, c x) * ∑ A ∈ F, ω A := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun A _ => by ring
    rw [h2, sum_weight_inter, mul_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [← e]
  exact hL

/-- Weighted FUNC for every union-closed family that contains a certified configuration: some
element of `X` carries at least half of the total weight. -/
theorem exists_of_certified {X : Finset β} {𝔅 : Finset (Finset β)} {c : β → ℝ}
    (hc : Certified X 𝔅 c) (F : Finset (Finset β)) (hUC : UnionClosed F) (h𝔅 : 𝔅 ⊆ F)
    (ω : Finset β → ℝ) (hω : ∀ A ∈ F, 0 ≤ ω A) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) :
    ∃ x ∈ X, ∑ A ∈ F, ω A ≤ 2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A := by
  have h := weighted_of_certified hc F hUC h𝔅 ω hω hmono
  by_contra hcon
  push Not at hcon
  have hlt : ∑ x ∈ X, c x * (2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A - ∑ A ∈ F, ω A) <
      ∑ x ∈ X, (0 : ℝ) := by
    obtain ⟨x₀, hx₀, hcx₀⟩ := exists_pos_of_sum_pos_of_nonneg hc.2.1 hc.1
    refine sum_lt_sum (fun x hx => ?_) ⟨x₀, hx₀, ?_⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (hc.1 x hx) (by linarith [hcon x hx])
    · exact mul_neg_of_pos_of_neg hcx₀ (by linarith [hcon x₀ hx₀])
  rw [sum_const_zero] at hlt
  linarith
where
  exists_pos_of_sum_pos_of_nonneg {X : Finset β} {c : β → ℝ} (h : 0 < ∑ x ∈ X, c x)
      (h0 : ∀ x ∈ X, 0 ≤ c x) : ∃ x ∈ X, 0 < c x := by
    by_contra hn
    push Not at hn
    have : ∑ x ∈ X, c x ≤ 0 := sum_nonpos hn
    linarith

/-- `(X, {X}, 1)` is a certified configuration when `1 ≤ |X| ≤ 2`. -/
theorem certified_small (X : Finset β) (h1 : X.Nonempty) (h2 : X.card ≤ 2) :
    Certified X {X} (fun _ => 1) := by
  refine ⟨fun _ _ => zero_le_one, ?_, fun B hB => (mem_singleton.1 hB).le, ?_⟩
  · simpa using h1
  · intro 𝒢 h𝒢 _ hX
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have hXne : X ≠ ∅ := h1.ne_empty
    let s : Finset β → ℝ := fun A =>
      (if A = ∅ then -(X.card : ℝ) else 0) + (if A = X then (X.card : ℝ) else 0)
    have hle : ∀ A ∈ 𝒢, s A ≤ 2 * (A.card : ℝ) - X.card := by
      intro A hA
      have hAX : A ⊆ X := mem_powerset.1 (h𝒢 hA)
      by_cases hA0 : A = ∅
      · subst hA0
        simp [s, Ne.symm hXne]
      · by_cases hAeq : A = X
        · subst hAeq
          simp [s, hA0]
          linarith
        · simp only [s, hA0, hAeq, ite_false, add_zero]
          have : 1 ≤ A.card := card_pos.2 (nonempty_iff_ne_empty.2 hA0)
          have h2' : (X.card : ℝ) ≤ 2 := by exact_mod_cast h2
          have h1' : (1 : ℝ) ≤ A.card := by exact_mod_cast this
          linarith
    refine le_trans ?_ (sum_le_sum hle)
    simp only [s]
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
    by_cases h0 : ∅ ∈ 𝒢
    · have hXG : X ∈ 𝒢 := by simpa using hX ∅ h0 X (mem_singleton_self X)
      simp only [h0, hXG, ↓reduceIte]
      linarith
    · simp only [h0, ↓reduceIte, zero_add]
      split_ifs <;> positivity

/-- **A member of size 1 or 2 gives the hereditary form** (PROOF.md, Consequence 2): with
`w = 1/|X|` on `X`, every up-set `V` of `F` has `∑_{A ∈ V} (2 w(A) - 1) ≥ 0`. -/
theorem hwr_of_small_member (F : Finset (Finset β)) (hUC : UnionClosed F) (X : Finset β)
    (hX : X ∈ F) (h1 : X.Nonempty) (h2 : X.card ≤ 2) :
    ∃ w : β → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x ∈ F.biUnion id, w x = 1) ∧
      ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) →
        0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1) := by
  have hk : (0 : ℝ) < X.card := by exact_mod_cast card_pos.2 h1
  have hXU : X ⊆ F.biUnion id := fun x hx => mem_biUnion.2 ⟨X, hX, hx⟩
  refine ⟨fun x => if x ∈ X then 1 / (X.card : ℝ) else 0, fun x => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> positivity
  · rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hXU, sum_const, nsmul_eq_mul,
      mul_one_div_cancel hk.ne']
  · intro V hVF hup
    have h := upset_of_certified (certified_small X h1 h2) F hUC
      (singleton_subset_iff.2 hX) V hVF hup
    have e : ∀ A ∈ V, 2 * ∑ x ∈ A, (if x ∈ X then 1 / (X.card : ℝ) else 0) - 1 =
        (1 / (X.card : ℝ)) * (2 * ∑ x ∈ A ∩ X, (1 : ℝ) - ∑ x ∈ X, (1 : ℝ)) := by
      intro A _
      rw [← sum_filter, filter_mem_eq_inter]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      field_simp
    rw [sum_congr rfl e, ← mul_sum]
    exact mul_nonneg (by positivity) h

end FranklA
