/-
Two short remarks of PROOF.md.

1. The up-set clause of "For a fixed family, MWF, HW and K are equivalent to each other, and each
   implies FC for that family and for each of its up-sets":
   * `FranklA.fc_upset_of_hereditary` (HW for `F`, any ordered field, so `ℚ` and `ℝ`),
   * `FranklA.fc_upset_of_weighted` (MWF for `F`, real weights),
   * `FranklA.fc_upset_of_kernel` (K for `F`).
   Each nonempty up-set `V` of a nontrivial union-closed `F` is itself union-closed, contains the
   nonempty member `⋃ F`, and has an element of `⋃ F` in at least half of its members.
2. Consequence 3 (sharpness of the hypothesis), first half:
   * `FranklA.monotone_of_mean` : a condition `μ(A ∪ B) ≥ M(μ A, μ B)` on the support, with `M`
     strictly above `min` at distinct positive arguments, forces `μ A ≤ μ B` for `A ⊆ B` in the
     support;
   * `FranklA.monotone_of_geometric` : the geometric mean (Gowers' first condition) is such an `M`;
   * `FranklA.weighted_of_mean` : under such a condition with `min ≤ M`, the support is
     union-closed and the weighted conclusion follows from `MWFR`, hence from Frankl's conjecture
     (`FranklA.weighted_of_mean_frankl`).
   The second half of Consequence 3 (the `min` version is false for every positive constant) is
   Wang, arXiv:2609.25101, and is not formalized here.
-/
import FranklKernel
import FranklDual
import Mathlib.Analysis.Real.Sqrt

open Finset

namespace FranklA

variable {β : Type} [DecidableEq β]

section Upsets

theorem upset_unionClosed {F V : Finset (Finset β)} (hUC : UnionClosed F) (hVF : V ⊆ F)
    (hup : ∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) : UnionClosed V :=
  fun A hA B hB => hup A hA _ (hUC A (hVF hA) B (hVF hB)) subset_union_left

theorem upset_top_mem {F V : Finset (Finset β)} (hUC : UnionClosed F) (hne : ∃ A ∈ F, A.Nonempty)
    (hVF : V ⊆ F) (hup : ∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) (hV : V.Nonempty) :
    F.biUnion id ∈ V := by
  obtain ⟨A, hA⟩ := hV
  exact hup A hA _ (biUnion_mem hUC hne) (subset_biUnion_of_mem id (hVF hA))

theorem upset_nontrivial {F V : Finset (Finset β)} (hUC : UnionClosed F)
    (hne : ∃ A ∈ F, A.Nonempty) (hVF : V ⊆ F) (hup : ∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V)
    (hV : V.Nonempty) : ∃ A ∈ V, A.Nonempty := by
  refine ⟨_, upset_top_mem hUC hne hVF hup hV, ?_⟩
  obtain ⟨A, hA, x, hx⟩ := hne
  exact ⟨x, mem_biUnion.2 ⟨A, hA, hx⟩⟩

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem sum_swap_w' (F V : Finset (Finset β)) (hV : V ⊆ F) (w : β → 𝕜) :
    ∑ A ∈ V, ∑ x ∈ A, w x =
      ∑ x ∈ F.biUnion id, w x * ((V.filter (fun A => x ∈ A)).card : 𝕜) := by
  have h1 : ∀ A ∈ V, ∑ x ∈ A, w x = ∑ x ∈ F.biUnion id, (if x ∈ A then w x else 0) := by
    intro A hA
    have hsub : A ⊆ F.biUnion id := fun x hx => mem_biUnion.2 ⟨A, hV hA, hx⟩
    rw [← sum_filter]
    have : (F.biUnion id).filter (fun x => x ∈ A) = A := by
      ext x
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [this]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- A probability vector with nonnegative imbalance on `V` gives an element of `⋃ F` in at least
half of the members of `V`. -/
theorem exists_frequent_of_imbalance (F V : Finset (Finset β)) (hVF : V ⊆ F) (w : β → 𝕜)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x ∈ F.biUnion id, w x = 1)
    (h : 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1)) :
    ∃ x ∈ F.biUnion id, V.card ≤ 2 * (V.filter (fun A => x ∈ A)).card := by
  by_contra hcon
  push Not at hcon
  have e : ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1) =
      ∑ x ∈ F.biUnion id, w x * (2 * ((V.filter (fun A => x ∈ A)).card : 𝕜) - V.card) := by
    rw [sum_sub_distrib, ← mul_sum, sum_swap_w' F V hVF w, sum_const, nsmul_eq_mul, mul_one]
    simp only [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hw1, one_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    ring
  have hneg : ∀ x ∈ F.biUnion id,
      2 * ((V.filter (fun A => x ∈ A)).card : 𝕜) - V.card < 0 := by
    intro x hx
    have : 2 * (V.filter (fun A => x ∈ A)).card < V.card := hcon x hx
    have : (2 * (V.filter (fun A => x ∈ A)).card : 𝕜) < V.card := by exact_mod_cast this
    linarith
  obtain ⟨x₀, hx₀, hwx₀⟩ : ∃ x ∈ F.biUnion id, 0 < w x := by
    by_contra hc
    push Not at hc
    have : ∑ x ∈ F.biUnion id, w x = 0 :=
      sum_eq_zero fun x hx => le_antisymm (hc x hx) (hw0 x)
    rw [hw1] at this
    exact one_ne_zero this
  have hlt : ∑ x ∈ F.biUnion id, w x * (2 * ((V.filter (fun A => x ∈ A)).card : 𝕜) - V.card) <
      0 := by
    have hle : ∀ x ∈ F.biUnion id,
        w x * (2 * ((V.filter (fun A => x ∈ A)).card : 𝕜) - V.card) ≤ 0 :=
      fun x hx => mul_nonpos_of_nonneg_of_nonpos (hw0 x) (hneg x hx).le
    calc ∑ x ∈ F.biUnion id, w x * (2 * ((V.filter (fun A => x ∈ A)).card : 𝕜) - V.card)
        ≤ w x₀ * (2 * ((V.filter (fun A => x₀ ∈ A)).card : 𝕜) - V.card) := by
          rw [← add_sum_erase _ _ hx₀]
          have : ∑ x ∈ (F.biUnion id).erase x₀,
              w x * (2 * ((V.filter (fun A => x ∈ A)).card : 𝕜) - V.card) ≤ 0 :=
            sum_nonpos fun x hx => hle x (mem_of_mem_erase hx)
          linarith
      _ < 0 := mul_neg_of_pos_of_neg hwx₀ (hneg x₀ hx₀)
  rw [e] at h
  exact absurd h (not_le.2 hlt)

/-- **HW for `F` implies FC for every nonempty up-set of `F`.** -/
theorem fc_upset_of_hereditary (F : Finset (Finset β)) (hUC : UnionClosed F)
    (hne : ∃ A ∈ F, A.Nonempty) (w : β → 𝕜) (hw0 : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x ∈ F.biUnion id, w x = 1)
    (hHW : ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1))
    (V : Finset (Finset β)) (hVF : V ⊆ F) (hup : ∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V)
    (hV : V.Nonempty) :
    UnionClosed V ∧ (∃ A ∈ V, A.Nonempty) ∧
      ∃ x ∈ F.biUnion id, V.card ≤ 2 * (V.filter (fun A => x ∈ A)).card :=
  ⟨upset_unionClosed hUC hVF hup, upset_nontrivial hUC hne hVF hup hV,
    exists_frequent_of_imbalance F V hVF w hw0 hw1 (hHW V hVF hup)⟩

end Upsets

/-- **MWF for `F` (real weights) implies FC for every nonempty up-set of `F`** (take `ω = 1_V`). -/
theorem fc_upset_of_weighted (F : Finset (Finset β)) (hUC : UnionClosed F)
    (hne : ∃ A ∈ F, A.Nonempty)
    (hMWF : ∀ ω : Finset β → ℝ, (∀ A ∈ F, 0 ≤ ω A) → (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
      (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) →
        ∃ x : β, ∑ A ∈ F, ω A ≤ 2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A)
    (V : Finset (Finset β)) (hVF : V ⊆ F) (hup : ∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V)
    (hV : V.Nonempty) :
    UnionClosed V ∧ (∃ A ∈ V, A.Nonempty) ∧
      ∃ x : β, V.card ≤ 2 * (V.filter (fun A => x ∈ A)).card := by
  refine ⟨upset_unionClosed hUC hVF hup, upset_nontrivial hUC hne hVF hup hV, ?_⟩
  obtain ⟨A₁, hA₁, hA₁ne⟩ := upset_nontrivial hUC hne hVF hup hV
  obtain ⟨x, hx⟩ := hMWF (fun A => if A ∈ V then 1 else 0)
    (fun A _ => by split_ifs <;> norm_num)
    (fun A _ B hB h => by
      by_cases hA : A ∈ V
      · simp [hA, hup A hA B hB h]
      · simp only [hA, ↓reduceIte]; split_ifs <;> norm_num)
    ⟨A₁, hVF hA₁, hA₁ne, by simp [hA₁]⟩
  refine ⟨x, ?_⟩
  rw [sum_boole, sum_boole] at hx
  have e1 : F.filter (fun A => A ∈ V) = V := by
    ext A; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hVF h, h⟩⟩
  have e2 : (F.filter (fun A => x ∈ A)).filter (fun A => A ∈ V) = V.filter (fun A => x ∈ A) := by
    ext A; simp only [mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hVF h.1, h.2⟩, h.1⟩⟩
  rw [e1, e2] at hx
  exact_mod_cast hx

/-- **K for `F` implies FC for every nonempty up-set of `F`.** -/
theorem fc_upset_of_kernel (F : Finset (Finset β)) (hUC : UnionClosed F)
    (hne : ∃ A ∈ F, A.Nonempty) (w : β → ℚ) (hw0 : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x ∈ F.biUnion id, w x = 1) (K : Finset β → Finset β → ℚ) (hK : IsKernel F w K)
    (V : Finset (Finset β)) (hVF : V ⊆ F) (hup : ∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V)
    (hV : V.Nonempty) :
    UnionClosed V ∧ (∃ A ∈ V, A.Nonempty) ∧
      ∃ x ∈ F.biUnion id, V.card ≤ 2 * (V.filter (fun A => x ∈ A)).card :=
  fc_upset_of_hereditary F hUC hne w hw0 hw1
    (fun V' hV'F hup' => hereditary_of_kernel F w K hK V' hV'F hup') V hVF hup hV

section Mean

/-- **Consequence 3, first half.** A union condition with a mean `M` strictly above `min` at
distinct positive arguments forces monotonicity on the support: apply it to `A ⊆ B`. -/
theorem monotone_of_mean (F : Finset (Finset β)) (μ : Finset β → ℝ) (M : ℝ → ℝ → ℝ)
    (hM : ∀ a b, 0 < a → 0 < b → a ≠ b → min a b < M a b)
    (hcond : ∀ A ∈ F, ∀ B ∈ F, 0 < μ A → 0 < μ B → M (μ A) (μ B) ≤ μ (A ∪ B)) :
    ∀ A ∈ F, ∀ B ∈ F, 0 < μ A → 0 < μ B → A ⊆ B → μ A ≤ μ B := by
  intro A hA B hB hμA hμB hAB
  by_contra hlt
  push Not at hlt
  have h1 := hcond A hA B hB hμA hμB
  rw [union_eq_right.2 hAB] at h1
  have h2 := hM _ _ hμA hμB (ne_of_gt hlt)
  rw [min_eq_right hlt.le] at h2
  linarith

/-- The geometric mean is strictly above `min` at distinct positive arguments. -/
theorem min_lt_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    min a b < Real.sqrt (a * b) := by
  rw [Real.lt_sqrt (le_min ha.le hb.le)]
  rcases lt_or_gt_of_ne hab with h | h
  · rw [min_eq_left h.le]; nlinarith
  · rw [min_eq_right h.le]; nlinarith

/-- Gowers' geometric-mean condition forces monotonicity on the support (Edgington's remark). -/
theorem monotone_of_geometric (F : Finset (Finset β)) (μ : Finset β → ℝ)
    (hcond : ∀ A ∈ F, ∀ B ∈ F, 0 < μ A → 0 < μ B → Real.sqrt (μ A * μ B) ≤ μ (A ∪ B)) :
    ∀ A ∈ F, ∀ B ∈ F, 0 < μ A → 0 < μ B → A ⊆ B → μ A ≤ μ B :=
  monotone_of_mean F μ (fun a b => Real.sqrt (a * b))
    (fun _ _ ha hb hab => min_lt_sqrt_mul ha hb hab) hcond

/-- Under a mean condition (`min ≤ M`, strictly above `min` off the diagonal) the support of `μ`
is union-closed, and the weighted conclusion is an instance of `MWFR` for the support. -/
theorem weighted_of_mean (hW : MWFR) (F : Finset (Finset β)) (hUC : UnionClosed F)
    (μ : Finset β → ℝ) (hμ0 : ∀ A ∈ F, 0 ≤ μ A) (M : ℝ → ℝ → ℝ)
    (hmean : ∀ a b, 0 < a → 0 < b → min a b ≤ M a b)
    (hM : ∀ a b, 0 < a → 0 < b → a ≠ b → min a b < M a b)
    (hcond : ∀ A ∈ F, ∀ B ∈ F, 0 < μ A → 0 < μ B → M (μ A) (μ B) ≤ μ (A ∪ B))
    (hpos : ∃ A ∈ F, A.Nonempty ∧ 0 < μ A) :
    ∃ x : β, ∑ A ∈ F, μ A ≤ 2 * ∑ A ∈ F.filter (fun A => x ∈ A), μ A := by
  set S := F.filter (fun A => 0 < μ A) with hS
  have hUCS : UnionClosed S := by
    intro A hA B hB
    rw [hS, mem_filter] at hA hB ⊢
    refine ⟨hUC A hA.1 B hB.1, ?_⟩
    have h1 := hcond A hA.1 B hB.1 hA.2 hB.2
    have h2 := hmean _ _ hA.2 hB.2
    have h3 : 0 < min (μ A) (μ B) := lt_min hA.2 hB.2
    linarith
  have hmono := monotone_of_mean F μ M hM hcond
  obtain ⟨A₁, hA₁, hA₁ne, hA₁pos⟩ := hpos
  obtain ⟨x, hx⟩ := hW β S μ hUCS (fun A hA => (mem_filter.1 hA).2.le)
    (fun A hA B hB h => hmono A (mem_filter.1 hA).1 B (mem_filter.1 hB).1
      (mem_filter.1 hA).2 (mem_filter.1 hB).2 h)
    ⟨A₁, mem_filter.2 ⟨hA₁, hA₁pos⟩, hA₁ne, hA₁pos⟩
  refine ⟨x, ?_⟩
  have hzero : ∀ A ∈ F, ¬ 0 < μ A → μ A = 0 := fun A hA h => le_antisymm (not_lt.1 h) (hμ0 A hA)
  have e1 : ∑ A ∈ S, μ A = ∑ A ∈ F, μ A := by
    rw [hS, sum_filter]
    refine sum_congr rfl fun A hA => ?_
    split_ifs with h
    · rfl
    · exact (hzero A hA h).symm
  have e2 : ∑ A ∈ S.filter (fun A => x ∈ A), μ A = ∑ A ∈ F.filter (fun A => x ∈ A), μ A := by
    rw [hS, filter_comm, sum_filter]
    refine sum_congr rfl fun A hA => ?_
    split_ifs with h
    · rfl
    · exact (hzero A (mem_filter.1 hA).1 h).symm
  rw [e1, e2] at hx
  exact hx

/-- The same, from Frankl's conjecture. -/
theorem weighted_of_mean_frankl (hF : Frankl) (F : Finset (Finset β)) (hUC : UnionClosed F)
    (μ : Finset β → ℝ) (hμ0 : ∀ A ∈ F, 0 ≤ μ A) (M : ℝ → ℝ → ℝ)
    (hmean : ∀ a b, 0 < a → 0 < b → min a b ≤ M a b)
    (hM : ∀ a b, 0 < a → 0 < b → a ≠ b → min a b < M a b)
    (hcond : ∀ A ∈ F, ∀ B ∈ F, 0 < μ A → 0 < μ B → M (μ A) (μ B) ≤ μ (A ∪ B))
    (hpos : ∃ A ∈ F, A.Nonempty ∧ 0 < μ A) :
    ∃ x : β, ∑ A ∈ F, μ A ≤ 2 * ∑ A ∈ F.filter (fun A => x ∈ A), μ A :=
  weighted_of_mean (frankl_iff_mwfr.1 hF) F hUC μ hμ0 M hmean hM hcond hpos

end Mean

end FranklA
