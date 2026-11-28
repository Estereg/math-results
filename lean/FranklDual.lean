/-
Real weights and the duality between the weighted and the hereditary form, for every constant.

* `layer_cake_real`     : a function with nonnegative total on every up-set is nonnegative against
                          every monotone nonnegative REAL weight.
* `real_of_nat`         : a weighted statement `∃ x, c ∑ ω ≤ d ∑_{A ∋ x} ω` that holds for all
                          monotone natural-number weights on a family holds for all monotone
                          nonnegative real weights on it (rounding `N ω` down, `N → ∞`).
* `weighted_iff_hereditary` : for ONE union-closed family and ONE real constant `c`,
                          (every monotone real weight has an element of share `≥ c`)  ⇔
                          (some probability vector `w` on the ground set has `∑_{A ∈ V} w(A) ≥ c |V|`
                          for every up-set `V`).  The direction ⇒ is LP duality (Ville's theorem
                          over `ℝ`, `FranklLP.lean`).
* `MWFR`, `HWR`         : the monotone-weighted and the hereditary form with real weights, and
                          `frankl_iff_mwfr`, `frankl_iff_hwr`, `mwf_iff_mwfr`, `hw_iff_hwr`.

Nothing here proves Frankl's conjecture: it is one side of each equivalence.
-/
import FranklF
import FranklLP
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

namespace FranklA

variable {β : Type} [DecidableEq β]

/-! ### Layer cake for real weights -/

theorem layer_cake_real_aux (F : Finset (Finset β)) (c : Finset β → ℝ)
    (hc : ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, c A) :
    ∀ (n : ℕ) (ω : Finset β → ℝ), (∀ A ∈ F, 0 ≤ ω A) →
      (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
      (F.filter (fun A => 0 < ω A)).card ≤ n → 0 ≤ ∑ A ∈ F, ω A * c A := by
  intro n
  induction n with
  | zero =>
    intro ω hω _ hcard
    have hE : F.filter (fun A => 0 < ω A) = ∅ := card_eq_zero.1 (Nat.le_zero.1 hcard)
    have h0 : ∀ A ∈ F, ω A * c A = 0 := by
      intro A hA
      have hn : ¬ 0 < ω A := fun hpos => by
        have : A ∈ F.filter (fun A => 0 < ω A) := mem_filter.2 ⟨hA, hpos⟩
        rw [hE] at this
        exact absurd this (notMem_empty _)
      have : ω A = 0 := le_antisymm (not_lt.1 hn) (hω A hA)
      rw [this, zero_mul]
    rw [sum_congr rfl h0, sum_const_zero]
  | succ n ih =>
    intro ω hω hmono hcard
    rcases (F.filter (fun A => 0 < ω A)).eq_empty_or_nonempty with hSe | hSne
    · exact ih ω hω hmono (by rw [hSe]; simp)
    · obtain ⟨A₀, hA₀, hmin⟩ := exists_min_image _ ω hSne
      have hm : 0 < ω A₀ := (mem_filter.1 hA₀).2
      have hω' : ∀ A ∈ F, 0 ≤ max (ω A - ω A₀) 0 := fun A _ => le_max_right _ _
      have hmono' : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → max (ω A - ω A₀) 0 ≤ max (ω B - ω A₀) 0 :=
        fun A hA B hB h => max_le_max (sub_le_sub_right (hmono A hA B hB h) _) le_rfl
      have hsupp : F.filter (fun A => 0 < max (ω A - ω A₀) 0) ⊆
          (F.filter (fun A => 0 < ω A)).erase A₀ := by
        intro A hA
        obtain ⟨hAF, hpos⟩ := mem_filter.1 hA
        have h1 : 0 < ω A - ω A₀ := by
          rcases lt_max_iff.1 hpos with h | h
          · exact h
          · exact absurd h (lt_irrefl _)
        refine mem_erase.2 ⟨?_, mem_filter.2 ⟨hAF, by linarith⟩⟩
        rintro rfl
        linarith
      have hcard' : (F.filter (fun A => 0 < max (ω A - ω A₀) 0)).card ≤ n := by
        have h := card_le_card hsupp
        rw [card_erase_of_mem hA₀] at h
        omega
      have h1 := ih (fun A => max (ω A - ω A₀) 0) hω' hmono' hcard'
      have h2 : 0 ≤ ∑ A ∈ F.filter (fun A => 0 < ω A), c A :=
        hc _ (filter_subset _ _) (by
          intro A hA B hB hAB
          rw [mem_filter] at hA ⊢
          exact ⟨hB, lt_of_lt_of_le hA.2 (hmono A hA.1 B hB hAB)⟩)
      have e : ∀ A ∈ F, ω A * c A =
          max (ω A - ω A₀) 0 * c A + ω A₀ * (if 0 < ω A then c A else 0) := by
        intro A hA
        by_cases hpos : 0 < ω A
        · have hge := hmin A (mem_filter.2 ⟨hA, hpos⟩)
          have hi : (if 0 < ω A then c A else 0) = c A := by simp [hpos]
          rw [hi, max_eq_left (by linarith)]
          ring
        · have h0 : ω A = 0 := le_antisymm (not_lt.1 hpos) (hω A hA)
          have hi : (if 0 < ω A then c A else 0) = 0 := by simp [hpos]
          rw [hi, h0, max_eq_right (by linarith)]
          ring
      rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← sum_filter]
      exact add_nonneg h1 (mul_nonneg hm.le h2)

/-- **Layer cake, real weights.**  If `c` has nonnegative total on every up-set of `F`, then
`∑ ω c ≥ 0` for every nonnegative monotone real weight `ω`. -/
theorem layer_cake_real (F : Finset (Finset β)) (ω : Finset β → ℝ) (hω : ∀ A ∈ F, 0 ≤ ω A)
    (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) (c : Finset β → ℝ)
    (hc : ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, c A) :
    0 ≤ ∑ A ∈ F, ω A * c A :=
  layer_cake_real_aux F c hc _ ω hω hmono le_rfl

/-! ### From natural-number weights to real weights -/

/-- A weighted statement with constants `c`, `d` that holds for every monotone natural-number
weight on `F` holds for every monotone nonnegative real weight on `F`. -/
theorem real_of_nat (c d : ℝ) (F : Finset (Finset β))
    (hN : ∀ ω : Finset β → ℕ, (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
      (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) →
        ∃ x : β, c * ∑ A ∈ F, (ω A : ℝ) ≤ d * ∑ A ∈ F.filter (fun A => x ∈ A), (ω A : ℝ))
    (ω : Finset β → ℝ) (hω : ∀ A ∈ F, 0 ≤ ω A)
    (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B)
    (hpos : ∃ A ∈ F, A.Nonempty ∧ 0 < ω A) :
    ∃ x : β, c * ∑ A ∈ F, ω A ≤ d * ∑ A ∈ F.filter (fun A => x ∈ A), ω A := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨A₁, hA₁, ⟨x₀, hx₀⟩, hA₁pos⟩ := hpos
  -- the finitely many possible gaps
  let gap : Finset (Finset β) → ℝ := fun G => c * ∑ A ∈ F, ω A - d * ∑ A ∈ G, ω A
  have hgne : (F.powerset.filter (fun G => 0 < gap G)).Nonempty :=
    ⟨F.filter (fun A => x₀ ∈ A), mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _),
      sub_pos.2 (hcon x₀)⟩⟩
  obtain ⟨G₀, hG₀, hGmin⟩ := exists_min_image _ gap hgne
  have hε : 0 < gap G₀ := (mem_filter.1 hG₀).2
  have hgap : ∀ x, gap G₀ ≤ gap (F.filter (fun A => x ∈ A)) := fun x =>
    hGmin _ (mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), sub_pos.2 (hcon x)⟩)
  -- the scale
  obtain ⟨N, hNlt⟩ := exists_nat_gt (max ((|c| + |d|) * F.card / gap G₀) (1 / ω A₁))
  have hN1 : (|c| + |d|) * F.card / gap G₀ < N := lt_of_le_of_lt (le_max_left _ _) hNlt
  have hN2 : 1 / ω A₁ < N := lt_of_le_of_lt (le_max_right _ _) hNlt
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN2
  have hN3 : (|c| + |d|) * F.card < N * gap G₀ := (div_lt_iff₀ hε).1 hN1
  have hN4 : 1 < N * ω A₁ := by
    have := (div_lt_iff₀ hA₁pos).1 hN2
    linarith
  let ωN : Finset β → ℕ := fun A => ⌊(N : ℝ) * ω A⌋₊
  have hmonoN : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ωN A ≤ ωN B := fun A hA B hB h =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left (hmono A hA B hB h) hNpos.le)
  have hposN : ∃ A ∈ F, A.Nonempty ∧ 0 < ωN A :=
    ⟨A₁, hA₁, ⟨x₀, hx₀⟩, Nat.floor_pos.2 hN4.le⟩
  obtain ⟨x, hx⟩ := hN ωN hmonoN hposN
  -- rounding errors
  have herr : ∀ A ∈ F, |(ωN A : ℝ) - N * ω A| ≤ 1 := by
    intro A hA
    have h0 : 0 ≤ (N : ℝ) * ω A := mul_nonneg hNpos.le (hω A hA)
    have h1 : (ωN A : ℝ) ≤ N * ω A := Nat.floor_le h0
    have h2 : (N : ℝ) * ω A < ωN A + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    constructor <;> linarith
  have hsumerr : ∀ G ⊆ F, |∑ A ∈ G, (ωN A : ℝ) - N * ∑ A ∈ G, ω A| ≤ F.card := by
    intro G hG
    rw [mul_sum, ← sum_sub_distrib]
    calc |∑ A ∈ G, ((ωN A : ℝ) - N * ω A)| ≤ ∑ A ∈ G, |(ωN A : ℝ) - N * ω A| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _A ∈ G, (1 : ℝ) := sum_le_sum fun A hA => herr A (hG hA)
      _ = G.card := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ F.card := by exact_mod_cast card_le_card hG
  have e1 := hsumerr F (Subset.refl _)
  have e2 := hsumerr (F.filter (fun A => x ∈ A)) (filter_subset _ _)
  have hc1 : c * (N * ∑ A ∈ F, ω A) - |c| * F.card ≤ c * ∑ A ∈ F, (ωN A : ℝ) := by
    have h := neg_abs_le (c * (∑ A ∈ F, (ωN A : ℝ) - N * ∑ A ∈ F, ω A))
    rw [abs_mul] at h
    have h' := mul_le_mul_of_nonneg_left e1 (abs_nonneg c)
    linarith
  have hd1 : d * ∑ A ∈ F.filter (fun A => x ∈ A), (ωN A : ℝ) ≤
      d * (N * ∑ A ∈ F.filter (fun A => x ∈ A), ω A) + |d| * F.card := by
    have h := le_abs_self (d * (∑ A ∈ F.filter (fun A => x ∈ A), (ωN A : ℝ) -
      N * ∑ A ∈ F.filter (fun A => x ∈ A), ω A))
    rw [abs_mul] at h
    have h' := mul_le_mul_of_nonneg_left e2 (abs_nonneg d)
    linarith
  have hfin : N * gap (F.filter (fun A => x ∈ A)) ≤ (|c| + |d|) * F.card := by
    simp only [gap]
    linarith
  have := mul_le_mul_of_nonneg_left (hgap x) hNpos.le
  linarith

/-! ### Duality for one family and one constant -/

theorem sum_swap_filter_real (F : Finset (Finset β)) (𝒱 : Finset (Finset (Finset β)))
    (hV : ∀ V ∈ 𝒱, V ⊆ F) (l : Finset (Finset β) → ℝ)
    (P : Finset β → Prop) [DecidablePred P] :
    ∑ A ∈ F.filter P, ∑ V ∈ 𝒱.filter (fun V => A ∈ V), l V =
      ∑ V ∈ 𝒱, l V * (V.filter P).card := by
  have h1 : ∀ A, ∑ V ∈ 𝒱.filter (fun V => A ∈ V), l V = ∑ V ∈ 𝒱, if A ∈ V then l V else 0 :=
    fun A => Finset.sum_filter _ _
  rw [sum_congr rfl fun A _ => h1 A, sum_comm]
  refine sum_congr rfl fun V hVm => ?_
  have hset : (F.filter P).filter (fun A => A ∈ V) = V.filter P := by
    ext A
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨_, hP⟩, hA⟩; exact ⟨hA, hP⟩
    · rintro ⟨hA, hP⟩; exact ⟨⟨hV V hVm hA, hP⟩, hA⟩
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, hset]

/-- `∑_{A ∈ V} ω(A) w(A) = ∑_x w_x ∑_{A ∈ V, A ∋ x} ω(A)`, for `V ⊆ F`. -/
theorem sum_swap_weight (F V : Finset (Finset β)) (hV : V ⊆ F) (w : β → ℝ)
    (ω : Finset β → ℝ) :
    ∑ A ∈ V, ω A * ∑ x ∈ A, w x =
      ∑ x ∈ F.biUnion id, w x * ∑ A ∈ V.filter (fun A => x ∈ A), ω A := by
  have h1 : ∀ A ∈ V, ω A * ∑ x ∈ A, w x =
      ∑ x ∈ F.biUnion id, (if x ∈ A then w x * ω A else 0) := by
    intro A hA
    have hsub : A ⊆ F.biUnion id := fun x hx => mem_biUnion.2 ⟨A, hV hA, hx⟩
    rw [← sum_filter, mul_sum]
    have : (F.biUnion id).filter (fun x => x ∈ A) = A := by
      ext x
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [this]
    exact sum_congr rfl fun x _ => mul_comm _ _
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, mul_sum]

/-- The hereditary certificate gives the weighted statement (easy half; no union-closedness). -/
theorem weighted_of_hereditary (c : ℝ) (F : Finset (Finset β))
    (h : ∃ w : β → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x ∈ F.biUnion id, w x = 1) ∧
      ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → c * V.card ≤ ∑ A ∈ V, ∑ x ∈ A, w x)
    (ω : Finset β → ℝ) (hω : ∀ A ∈ F, 0 ≤ ω A)
    (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) :
    ∃ x ∈ F.biUnion id, c * ∑ A ∈ F, ω A ≤ ∑ A ∈ F.filter (fun A => x ∈ A), ω A := by
  obtain ⟨w, hw0, hw1, hV⟩ := h
  have hL := layer_cake_real F ω hω hmono (fun A => ∑ x ∈ A, w x - c) (by
    intro V hVF hup
    have := hV V hVF hup
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith)
  have hexp : ∑ A ∈ F, ω A * (∑ x ∈ A, w x - c) =
      ∑ x ∈ F.biUnion id, w x * (∑ A ∈ F.filter (fun A => x ∈ A), ω A - c * ∑ A ∈ F, ω A) := by
    have h1 : ∑ x ∈ F.biUnion id, w x * (∑ A ∈ F.filter (fun A => x ∈ A), ω A - c * ∑ A ∈ F, ω A)
        = ∑ x ∈ F.biUnion id, w x * ∑ A ∈ F.filter (fun A => x ∈ A), ω A -
          (∑ x ∈ F.biUnion id, w x) * (c * ∑ A ∈ F, ω A) := by
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [h1, hw1, ← sum_swap_weight F F (Subset.refl _) w ω, one_mul, mul_sum,
      ← sum_sub_distrib]
    exact sum_congr rfl fun A _ => by ring
  rw [hexp] at hL
  by_contra hcon
  push Not at hcon
  have hterm : ∀ x ∈ F.biUnion id,
      w x * (∑ A ∈ F.filter (fun A => x ∈ A), ω A - c * ∑ A ∈ F, ω A) ≤ 0 := fun x hx =>
    mul_nonpos_of_nonneg_of_nonpos (hw0 x) (by linarith [hcon x hx])
  have hzero := (sum_eq_zero_iff_of_nonpos hterm).1 (le_antisymm (sum_nonpos hterm) hL)
  have hw : ∀ x ∈ F.biUnion id, w x = 0 := by
    intro x hx
    rcases mul_eq_zero.1 (hzero x hx) with h | h
    · exact h
    · exact absurd h (by linarith [hcon x hx])
  rw [sum_congr rfl hw, sum_const_zero] at hw1
  exact zero_ne_one hw1

/-- The weighted statement gives the hereditary certificate (LP duality over `ℝ`). -/
theorem hereditary_of_weighted (c : ℝ) (F : Finset (Finset β)) (hUC : UnionClosed F)
    (hne : ∃ A ∈ F, A.Nonempty)
    (hW : ∀ ω : Finset β → ℝ, (∀ A ∈ F, 0 ≤ ω A) → (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
      (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) →
        ∃ x : β, c * ∑ A ∈ F, ω A ≤ ∑ A ∈ F.filter (fun A => x ∈ A), ω A) :
    ∃ w : β → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x ∈ F.biUnion id, w x = 1) ∧
      ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → c * V.card ≤ ∑ A ∈ V, ∑ x ∈ A, w x := by
  classical
  obtain ⟨A₀, hA₀, hA₀ne⟩ := hne
  have hUF : F.biUnion id ∈ F := biUnion_mem hUC ⟨A₀, hA₀, hA₀ne⟩
  have hsubU : ∀ A ∈ F, A ⊆ F.biUnion id := fun A hA x hx => mem_biUnion.2 ⟨A, hA, hx⟩
  have hUne : (F.biUnion id).Nonempty := hA₀ne.mono (hsubU A₀ hA₀)
  let 𝒱 : Finset (Finset (Finset β)) :=
    F.powerset.filter (fun V => ∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V)
  have h𝒱 : ∀ V, V ∈ 𝒱 ↔ V ⊆ F ∧ ∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V := by
    intro V; simp [𝒱, mem_filter, mem_powerset]
  have hVF : ∀ V ∈ 𝒱, V ⊆ F := fun V hV => ((h𝒱 V).1 hV).1
  let M : Finset (Finset β) → β → ℝ := fun V x =>
    ((V.filter (fun A => x ∈ A)).card : ℝ) - c * (V.card : ℝ)
  rcases LPF.ville_finset 𝒱 (F.biUnion id) M with ⟨w, hw0, hw1, hw2⟩ | ⟨l, hl0, hl⟩
  · refine ⟨fun x => if x ∈ F.biUnion id then w x else 0, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ F.biUnion id
      · simpa [hx] using hw0 x hx
      · simp [hx]
    · rw [← hw1]
      exact sum_congr rfl fun x hx => by simp [hx]
    · intro V hV hup
      have h2 := hw2 V ((h𝒱 V).2 ⟨hV, hup⟩)
      have e1 : ∑ A ∈ V, ∑ x ∈ A, (if x ∈ F.biUnion id then w x else 0) =
          ∑ x ∈ F.biUnion id, w x * ((V.filter (fun A => x ∈ A)).card : ℝ) := by
        have h := sum_swap_weight F V hV (fun x => if x ∈ F.biUnion id then w x else 0)
          (fun _ => 1)
        simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
        rw [h]
        exact sum_congr rfl fun x hx => by simp [hx]
      have e2 : ∑ x ∈ F.biUnion id, M V x * w x =
          ∑ x ∈ F.biUnion id, w x * ((V.filter (fun A => x ∈ A)).card : ℝ) - c * V.card := by
        have : ∀ x ∈ F.biUnion id, M V x * w x =
            w x * ((V.filter (fun A => x ∈ A)).card : ℝ) - c * V.card * w x :=
          fun x _ => by simp only [M]; ring
        rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, hw1, mul_one]
      rw [e1]
      linarith
  · exfalso
    let ω : Finset β → ℝ := fun A => ∑ V ∈ 𝒱.filter (fun V => A ∈ V), l V
    have hω : ∀ A ∈ F, 0 ≤ ω A := fun A _ =>
      sum_nonneg fun V hV => hl0 V (mem_filter.1 hV).1
    have hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B := by
      intro A hA B hB hAB
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun V hV _ => hl0 V (mem_filter.1 hV).1)
      intro V hV
      rw [mem_filter] at hV ⊢
      exact ⟨hV.1, ((h𝒱 V).1 hV.1).2 A hV.2 B hB hAB⟩
    obtain ⟨x₀, hx₀⟩ := hUne
    have hωU : 0 < ω (F.biUnion id) := by
      have h := hl x₀ hx₀
      have h' : ∑ V ∈ 𝒱, l V * M V x₀ < ∑ V ∈ 𝒱, (0 : ℝ) := by simpa using h
      obtain ⟨V₁, hV₁, hlt⟩ := Finset.exists_lt_of_sum_lt h'
      have hl1 : 0 < l V₁ := by
        rcases (hl0 V₁ hV₁).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul] at hlt; exact absurd hlt (lt_irrefl _)
        · exact h0
      have hVne : V₁.Nonempty := by
        by_contra hne'
        rw [Finset.not_nonempty_iff_eq_empty] at hne'
        subst hne'
        simp [M] at hlt
      obtain ⟨A, hA⟩ := hVne
      have hUV : F.biUnion id ∈ V₁ :=
        ((h𝒱 V₁).1 hV₁).2 A hA _ hUF (hsubU A (hVF V₁ hV₁ hA))
      calc 0 < l V₁ := hl1
        _ ≤ ω (F.biUnion id) :=
          Finset.single_le_sum (f := l) (fun V hV => hl0 V (mem_filter.1 hV).1)
            (mem_filter.2 ⟨hV₁, hUV⟩)
    obtain ⟨x, hx⟩ := hW ω hω hmono ⟨F.biUnion id, hUF, ⟨x₀, hx₀⟩, hωU⟩
    have hA1 : ∑ A ∈ F, ω A = ∑ V ∈ 𝒱, l V * V.card := by
      have := sum_swap_filter_real F 𝒱 hVF l (fun _ => True)
      simpa using this
    have hA2 : ∀ y, ∑ A ∈ F.filter (fun A => y ∈ A), ω A =
        ∑ V ∈ 𝒱, l V * (V.filter (fun A => y ∈ A)).card :=
      fun y => sum_swap_filter_real F 𝒱 hVF l (fun A => y ∈ A)
    have hM : ∀ y, ∑ V ∈ 𝒱, l V * M V y =
        ∑ A ∈ F.filter (fun A => y ∈ A), ω A - c * ∑ A ∈ F, ω A := by
      intro y
      rw [hA1, hA2 y, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun V _ => by simp only [M]; ring
    by_cases hxU : x ∈ F.biUnion id
    · have h := hl x hxU
      rw [hM x] at h
      linarith
    · have hz : F.filter (fun A => x ∈ A) = ∅ := by
        ext A
        simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hA hxA => hxU (mem_biUnion.2 ⟨A, hA, hxA⟩)
      rw [hz, sum_empty] at hx
      have h := hl x₀ hx₀
      rw [hM x₀] at h
      have h0 : 0 ≤ ∑ A ∈ F.filter (fun A => x₀ ∈ A), ω A :=
        sum_nonneg fun A hA => hω A (mem_filter.1 hA).1
      linarith

/-- **Duality for one family and one constant.**  For a union-closed family `F` with a nonempty
member and a real `c`: every monotone nonnegative real weight that is positive on a nonempty
member has an element of weight share at least `c`, if and only if some probability vector `w`
on the ground set satisfies `∑_{A ∈ V} w(A) ≥ c |V|` for every up-set `V` of `F`. -/
theorem weighted_iff_hereditary (c : ℝ) (F : Finset (Finset β)) (hUC : UnionClosed F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    (∀ ω : Finset β → ℝ, (∀ A ∈ F, 0 ≤ ω A) → (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
      (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) →
        ∃ x : β, c * ∑ A ∈ F, ω A ≤ ∑ A ∈ F.filter (fun A => x ∈ A), ω A) ↔
    (∃ w : β → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x ∈ F.biUnion id, w x = 1) ∧
      ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → c * V.card ≤ ∑ A ∈ V, ∑ x ∈ A, w x) := by
  constructor
  · exact hereditary_of_weighted c F hUC hne
  · intro h ω hω hmono _
    obtain ⟨x, _, hx⟩ := weighted_of_hereditary c F h ω hω hmono
    exact ⟨x, hx⟩

/-! ### The real-weight forms of Theorem A -/

/-- The monotone-weighted form of Frankl's conjecture with real weights (weighted FUNC). -/
def MWFR : Prop :=
  ∀ (β : Type) [DecidableEq β] (F : Finset (Finset β)) (ω : Finset β → ℝ),
    UnionClosed F → (∀ A ∈ F, 0 ≤ ω A) → (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
      (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) →
        ∃ x : β, ∑ A ∈ F, ω A ≤ 2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A

/-- The hereditary form with a real probability vector. -/
def HWR : Prop :=
  ∀ (β : Type) [DecidableEq β] (F : Finset (Finset β)),
    UnionClosed F → (∃ A ∈ F, A.Nonempty) →
      ∃ w : β → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x ∈ F.biUnion id, w x = 1) ∧
        ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) →
          0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1)

theorem hw_imp_hwr : HW → HWR := by
  intro h β _ F hUC hne
  obtain ⟨w, hw0, hw1, hV⟩ := h β F hUC hne
  refine ⟨fun x => (w x : ℝ), fun x => ?_, ?_, ?_⟩
  · show (0 : ℝ) ≤ ((w x : ℚ) : ℝ)
    exact_mod_cast hw0 x
  · show ∑ x ∈ F.biUnion id, ((w x : ℚ) : ℝ) = 1
    exact_mod_cast hw1
  · intro V hVF hup
    have := hV V hVF hup
    show (0 : ℝ) ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, ((w x : ℚ) : ℝ) - 1)
    exact_mod_cast this

theorem hwr_imp_mwfr : HWR → MWFR := by
  intro h β _ F ω hUC hω hmono hpos
  obtain ⟨A₁, hA₁, hA₁ne, _⟩ := hpos
  obtain ⟨w, hw0, hw1, hV⟩ := h β F hUC ⟨A₁, hA₁, hA₁ne⟩
  obtain ⟨x, _, hx⟩ := weighted_of_hereditary (1 / 2) F ⟨w, hw0, hw1, fun V hVF hup => by
    have := hV V hVF hup
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at this
    linarith⟩ ω hω hmono
  exact ⟨x, by linarith⟩

theorem mwfr_imp_mwf : MWFR → MWF := by
  intro h β _ F ω hUC hmono hpos
  obtain ⟨A₁, hA₁, hA₁ne, hA₁pos⟩ := hpos
  obtain ⟨x, hx⟩ := h β F (fun A => (ω A : ℝ)) hUC (fun A _ => Nat.cast_nonneg _)
    (fun A hA B hB hAB => by exact_mod_cast hmono A hA B hB hAB)
    ⟨A₁, hA₁, hA₁ne, by exact_mod_cast hA₁pos⟩
  exact ⟨x, by exact_mod_cast hx⟩

/-- **Frankl's conjecture ⇔ weighted FUNC with real weights.** -/
theorem frankl_iff_mwfr : Frankl ↔ MWFR :=
  ⟨fun h => hwr_imp_mwfr (hw_imp_hwr (frankl_iff_hw.1 h)),
   fun h => frankl_iff_mwf.2 (mwfr_imp_mwf h)⟩

/-- **Frankl's conjecture ⇔ the hereditary form with a real probability vector.** -/
theorem frankl_iff_hwr : Frankl ↔ HWR :=
  ⟨fun h => hw_imp_hwr (frankl_iff_hw.1 h),
   fun h => frankl_iff_mwfr.2 (hwr_imp_mwfr h)⟩

theorem mwf_iff_mwfr : MWF ↔ MWFR := frankl_iff_mwf.symm.trans frankl_iff_mwfr

theorem hw_iff_hwr : HW ↔ HWR := frankl_iff_hw.symm.trans frankl_iff_hwr

/-- A direct proof of `MWF → MWFR` by rounding, without duality (`real_of_nat`). -/
theorem mwf_imp_mwfr_direct : MWF → MWFR := by
  intro h β _ F ω hUC hω hmono hpos
  obtain ⟨x, hx⟩ := real_of_nat 1 2 F (fun ω' hmono' hpos' => by
    obtain ⟨x, hx⟩ := h β F ω' hUC hmono' hpos'
    refine ⟨x, ?_⟩
    rw [one_mul]
    exact_mod_cast hx) ω hω hmono hpos
  exact ⟨x, by linarith⟩

end FranklA
