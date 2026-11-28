/-
The kernel form K of Theorem A.

For a family `F` and a probability vector `w` on its ground set, the hereditary inequality
(`∑_{A ∈ V} (2 w(A) - 1) ≥ 0` for every up-set `V` of `F`) holds if and only if there is a
row-stochastic matrix `K` on `F`, supported on pairs `A ⊆ B`, whose column sums are at most
`2 w(B)` (`kernel_iff_hereditary`).  The direction ⇐ is a double count.  The direction ⇒ is
Hall's marriage theorem applied to `N` copies of every member against `N · 2 w(B)` slots at
every member `B`, `N` a common denominator of `w`; this replaces the reference to Strassen's
theorem / max-flow min-cut in the written proof.

Consequence: `frankl_iff_kf : Frankl ↔ KF`.  This does not prove Frankl's conjecture.
-/
import FranklF
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Sigma

open Finset

namespace FranklA

variable {β : Type} [DecidableEq β]

/-- `K` is an upward kernel for `F` and `w`: nonnegative, supported on pairs `A ⊆ B`, with row
sums `1` and column sums at most `2 w(B)`. -/
def IsKernel (F : Finset (Finset β)) (w : β → ℚ) (K : Finset β → Finset β → ℚ) : Prop :=
  (∀ A ∈ F, ∀ B ∈ F, 0 ≤ K A B) ∧ (∀ A ∈ F, ∀ B ∈ F, K A B ≠ 0 → A ⊆ B) ∧
    (∀ A ∈ F, ∑ B ∈ F, K A B = 1) ∧ (∀ B ∈ F, ∑ A ∈ F, K A B ≤ 2 * ∑ x ∈ B, w x)

/-- A kernel gives the hereditary inequality (double counting). -/
theorem hereditary_of_kernel (F : Finset (Finset β)) (w : β → ℚ) (K : Finset β → Finset β → ℚ)
    (hK : IsKernel F w K) (V : Finset (Finset β)) (hVF : V ⊆ F)
    (hup : ∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) :
    0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1) := by
  obtain ⟨h0, hsupp, hrow, hcol⟩ := hK
  have h1 : ∑ B ∈ V, ∑ A ∈ V, K A B ≤ ∑ B ∈ V, 2 * ∑ x ∈ B, w x := by
    refine sum_le_sum fun B hB => ?_
    refine le_trans ?_ (hcol B (hVF hB))
    exact sum_le_sum_of_subset_of_nonneg hVF (fun A hA _ => h0 A hA B (hVF hB))
  have h2 : ∑ B ∈ V, ∑ A ∈ V, K A B = V.card := by
    rw [sum_comm]
    have : ∀ A ∈ V, ∑ B ∈ V, K A B = 1 := by
      intro A hA
      rw [← hrow A (hVF hA)]
      refine sum_subset hVF fun B hB hBV => ?_
      by_contra hne
      exact hBV (hup A hA B hB (hsupp A (hVF hA) B hB hne))
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- The hereditary inequality gives a kernel (Hall's marriage theorem). -/
theorem kernel_of_hereditary (F : Finset (Finset β)) (w : β → ℚ)
    (hw0 : ∀ x ∈ F.biUnion id, 0 ≤ w x)
    (hV : ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1)) :
    ∃ K : Finset β → Finset β → ℚ, IsKernel F w K := by
  classical
  obtain ⟨N, n, hN, hn⟩ := LP.clear_denoms (F.biUnion id) w hw0
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  let cap : Finset β → ℕ := fun B => 2 * ∑ x ∈ B, n x
  have hcap : ∀ B ∈ F, (cap B : ℚ) = N * (2 * ∑ x ∈ B, w x) := by
    intro B hB
    simp only [cap]
    push_cast
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [hn x (mem_biUnion.2 ⟨B, hB, hx⟩)]
    ring
  -- Hall's condition
  let t : {A // A ∈ F} × Fin N → Finset (Σ _ : Finset β, ℕ) := fun p =>
    (F.filter (fun B => p.1.1 ⊆ B)).sigma (fun B => range (cap B))
  have hHall : ∀ s : Finset ({A // A ∈ F} × Fin N), s.card ≤ (s.biUnion t).card := by
    intro s
    let V : Finset (Finset β) := F.filter (fun B => ∃ p ∈ s, p.1.1 ⊆ B)
    have hVF : V ⊆ F := filter_subset _ _
    have hVup : ∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V := by
      intro A hA B hB hAB
      obtain ⟨_, p, hp, hpA⟩ := mem_filter.1 hA
      exact mem_filter.2 ⟨hB, p, hp, hpA.trans hAB⟩
    have h1 : s.card ≤ (s.image Prod.fst).card * N := by
      have hsub : s ⊆ (s.image Prod.fst) ×ˢ (univ : Finset (Fin N)) := fun p hp =>
        mem_product.2 ⟨mem_image_of_mem _ hp, mem_univ _⟩
      have := card_le_card hsub
      rwa [card_product, card_univ, Fintype.card_fin] at this
    have h2 : (s.image Prod.fst).card ≤ V.card := by
      refine card_le_card_of_injOn (fun a => a.1) ?_ ?_
      · intro a ha
        obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 ha)
        exact mem_coe.2 (mem_filter.2 ⟨p.1.2, p, hp, Subset.refl _⟩)
      · intro a _ b _ hab
        exact Subtype.ext hab
    have h3 : N * V.card ≤ ∑ B ∈ V, cap B := by
      have h := hV V hVF hVup
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h
      have hq : ((N * V.card : ℕ) : ℚ) ≤ ((∑ B ∈ V, cap B : ℕ) : ℚ) := by
        push_cast
        rw [sum_congr rfl fun B hB => hcap B (hVF hB), ← mul_sum]
        exact mul_le_mul_of_nonneg_left (by linarith) hNq.le
      exact_mod_cast hq
    have h4 : V.sigma (fun B => range (cap B)) ⊆ s.biUnion t := by
      rintro ⟨B, j⟩ hBj
      obtain ⟨hBV, hj⟩ := mem_sigma.1 hBj
      obtain ⟨hBF, p, hp, hpB⟩ := mem_filter.1 hBV
      exact mem_biUnion.2 ⟨p, hp, mem_sigma.2 ⟨mem_filter.2 ⟨hBF, hpB⟩, hj⟩⟩
    have h5 : (V.sigma (fun B => range (cap B))).card = ∑ B ∈ V, cap B := by
      rw [card_sigma]
      exact sum_congr rfl fun B _ => card_range _
    calc s.card ≤ (s.image Prod.fst).card * N := h1
      _ ≤ V.card * N := Nat.mul_le_mul_right _ h2
      _ = N * V.card := mul_comm _ _
      _ ≤ ∑ B ∈ V, cap B := h3
      _ = (V.sigma (fun B => range (cap B))).card := h5.symm
      _ ≤ (s.biUnion t).card := card_le_card h4
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hHall
  have hfF : ∀ p, (f p).1 ∈ F := fun p => (mem_filter.1 (mem_sigma.1 (hft p)).1).1
  have hfsub : ∀ p, p.1.1 ⊆ (f p).1 := fun p => (mem_filter.1 (mem_sigma.1 (hft p)).1).2
  have hfcap : ∀ p, (f p).2 < cap (f p).1 := fun p => mem_range.1 (mem_sigma.1 (hft p)).2
  -- the kernel
  let cnt : {A // A ∈ F} → Finset β → ℕ := fun a B =>
    (univ.filter (fun i : Fin N => (f (a, i)).1 = B)).card
  let K : Finset β → Finset β → ℚ := fun A B =>
    if hA : A ∈ F then (cnt ⟨A, hA⟩ B : ℚ) / N else 0
  have hKval : ∀ a : {A // A ∈ F}, ∀ B, K a.1 B = (cnt a B : ℚ) / N := by
    intro a B
    simp only [K, a.2, dif_pos]
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro A hA B _
    rw [hKval ⟨A, hA⟩ B]
    positivity
  · intro A hA B _ hne
    rw [hKval ⟨A, hA⟩ B] at hne
    have hc : cnt ⟨A, hA⟩ B ≠ 0 := by
      intro h0
      rw [h0] at hne
      simp at hne
    obtain ⟨i, hi⟩ := card_pos.1 (Nat.pos_of_ne_zero hc)
    have hiB : (f (⟨A, hA⟩, i)).1 = B := (mem_filter.1 hi).2
    rw [← hiB]
    exact hfsub (⟨A, hA⟩, i)
  · intro A hA
    have hsum : ∑ B ∈ F, cnt ⟨A, hA⟩ B = N := by
      have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (t := F)
        (f := fun i => (f (⟨A, hA⟩, i)).1) (fun i _ => hfF _)
      rw [card_univ, Fintype.card_fin] at h
      exact h.symm
    rw [sum_congr rfl fun B _ => hKval ⟨A, hA⟩ B, ← sum_div]
    have : (∑ B ∈ F, (cnt ⟨A, hA⟩ B : ℚ)) = N := by exact_mod_cast hsum
    rw [this, div_self hNq.ne']
  · intro B hB
    have hcol : ∑ a : {A // A ∈ F}, cnt a B ≤ cap B := by
      have h1 : ∑ a : {A // A ∈ F}, cnt a B =
          (univ.filter (fun p : {A // A ∈ F} × Fin N => (f p).1 = B)).card := by
        rw [card_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ => ?_
        simp only [cnt]
        rw [card_filter]
      rw [h1]
      have h2 : (univ.filter (fun p : {A // A ∈ F} × Fin N => (f p).1 = B)).card ≤
          (range (cap B)).card := by
        refine card_le_card_of_injOn (fun p => (f p).2) ?_ ?_
        · intro p hp
          have hpB : (f p).1 = B := (mem_filter.1 (mem_coe.1 hp)).2
          exact mem_coe.2 (mem_range.2 (hpB ▸ hfcap p))
        · intro p hp p' hp' hpp
          have hpB : (f p).1 = B := (mem_filter.1 (mem_coe.1 hp)).2
          have hpB' : (f p').1 = B := (mem_filter.1 (mem_coe.1 hp')).2
          exact hfinj (Sigma.ext (hpB.trans hpB'.symm) (heq_of_eq hpp))
      rwa [card_range] at h2
    have e : ∑ A ∈ F, K A B = (∑ a : {A // A ∈ F}, (cnt a B : ℚ)) / N := by
      rw [← sum_attach, sum_div]
      exact sum_congr rfl fun a _ => hKval a B
    rw [e, div_le_iff₀ hNq, mul_comm, ← hcap B hB]
    exact_mod_cast hcol

/-- **Kernel form ⇔ hereditary form, for one family and one probability vector.** -/
theorem kernel_iff_hereditary (F : Finset (Finset β)) (w : β → ℚ)
    (hw0 : ∀ x ∈ F.biUnion id, 0 ≤ w x) :
    (∃ K : Finset β → Finset β → ℚ, IsKernel F w K) ↔
      ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1) :=
  ⟨fun ⟨K, hK⟩ V hVF hup => hereditary_of_kernel F w K hK V hVF hup,
   kernel_of_hereditary F w hw0⟩

/-- The kernel form K of Theorem A. -/
def KF : Prop :=
  ∀ (β : Type) [DecidableEq β] (F : Finset (Finset β)),
    UnionClosed F → (∃ A ∈ F, A.Nonempty) →
      ∃ (w : β → ℚ) (K : Finset β → Finset β → ℚ),
        (∀ x, 0 ≤ w x) ∧ (∑ x ∈ F.biUnion id, w x = 1) ∧ IsKernel F w K

theorem hw_iff_kf : HW ↔ KF := by
  constructor
  · intro h β _ F hUC hne
    obtain ⟨w, hw0, hw1, hV⟩ := h β F hUC hne
    obtain ⟨K, hK⟩ := kernel_of_hereditary F w (fun x _ => hw0 x) hV
    exact ⟨w, K, hw0, hw1, hK⟩
  · intro h β _ F hUC hne
    obtain ⟨w, K, hw0, hw1, hK⟩ := h β F hUC hne
    exact ⟨w, hw0, hw1, fun V hVF hup => hereditary_of_kernel F w K hK V hVF hup⟩

/-- **Frankl's conjecture ⇔ the kernel form.** -/
theorem frankl_iff_kf : Frankl ↔ KF := frankl_iff_hw.trans hw_iff_kf

end FranklA
