/-
The kernel form K of Theorem A with **real** `w` and `K` (paper, Definition 2.1(iv)).

* `IsKernelR`               : `K ≥ 0` on `F × F`, `K A B ≠ 0 → A ⊆ B`, row sums `1`, column sums at
                              most `2 w(B)`; everything real-valued.
* `hereditary_of_kernelR`   : a real kernel gives the hereditary inequality (double count).
* `kernel_of_hereditaryR`   : the hereditary inequality for a real `w ≥ 0` gives a real kernel.
                              Proof: for every `ε > 0` round `w` up to a rational `w'` with
                              `w ≤ w' ≤ w + ε'`, take the rational kernel of `kernel_of_hereditary`
                              (Hall's theorem), and pass to the limit `ε → 0` by compactness of the
                              box `[0,1]^{F × F}` (nested closed nonempty sets in a compact set).
* `kernel_iff_hereditaryR`  : Proposition HK of the paper for real `w`.
* `KFR`, `hwr_iff_kfr`, `frankl_iff_kfr` : the global kernel form with real `w, K` is equivalent
                              to Frankl's conjecture.

Nothing here proves Frankl's conjecture.
-/
import FranklKernel
import FranklDual
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

open Finset

namespace FranklA

variable {β : Type} [DecidableEq β]

/-- `K` is a real upward kernel for `F` and a real `w`. -/
def IsKernelR (F : Finset (Finset β)) (w : β → ℝ) (K : Finset β → Finset β → ℝ) : Prop :=
  (∀ A ∈ F, ∀ B ∈ F, 0 ≤ K A B) ∧ (∀ A ∈ F, ∀ B ∈ F, K A B ≠ 0 → A ⊆ B) ∧
    (∀ A ∈ F, ∑ B ∈ F, K A B = 1) ∧ (∀ B ∈ F, ∑ A ∈ F, K A B ≤ 2 * ∑ x ∈ B, w x)

omit [DecidableEq β] in
/-- A real kernel gives the hereditary inequality (double counting). -/
theorem hereditary_of_kernelR (F : Finset (Finset β)) (w : β → ℝ) (K : Finset β → Finset β → ℝ)
    (hK : IsKernelR F w K) (V : Finset (Finset β)) (hVF : V ⊆ F)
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

/-- The closed conditions on a candidate kernel, with column slack `ε`. -/
def kernelSet (F : Finset (Finset β)) (w : β → ℝ) (ε : ℝ) : Set (Finset β → Finset β → ℝ) :=
  {K | (∀ A B, K A B ∈ (if A ∈ F ∧ B ∈ F then Set.Icc (0 : ℝ) 1 else {0})) ∧
    (∀ A B, K A B * (if A ⊆ B then 0 else 1) = 0) ∧
    (∀ A ∈ F, ∑ B ∈ F, K A B = 1) ∧ (∀ B ∈ F, ∑ A ∈ F, K A B ≤ 2 * ∑ x ∈ B, w x + ε)}

theorem isCompact_box (F : Finset (Finset β)) :
    IsCompact {K : Finset β → Finset β → ℝ |
      ∀ A B, K A B ∈ (if A ∈ F ∧ B ∈ F then Set.Icc (0 : ℝ) 1 else {0})} := by
  have : {K : Finset β → Finset β → ℝ |
      ∀ A B, K A B ∈ (if A ∈ F ∧ B ∈ F then Set.Icc (0 : ℝ) 1 else {0})} =
      Set.pi Set.univ (fun A => Set.pi Set.univ
        (fun B => (if A ∈ F ∧ B ∈ F then Set.Icc (0 : ℝ) 1 else {0}))) := by
    ext K
    simp [Set.mem_pi]
  rw [this]
  refine isCompact_univ_pi fun A => isCompact_univ_pi fun B => ?_
  split_ifs
  · exact isCompact_Icc
  · exact isCompact_singleton

theorem isClosed_kernelSet (F : Finset (Finset β)) (w : β → ℝ) (ε : ℝ) :
    IsClosed (kernelSet F w ε) := by
  have e : kernelSet F w ε =
      {K : Finset β → Finset β → ℝ |
        ∀ A B, K A B ∈ (if A ∈ F ∧ B ∈ F then Set.Icc (0 : ℝ) 1 else {0})} ∩
      ((⋂ A, ⋂ B, {K : Finset β → Finset β → ℝ | K A B * (if A ⊆ B then 0 else 1) = 0}) ∩
      ((⋂ A ∈ F, {K : Finset β → Finset β → ℝ | ∑ B ∈ F, K A B = 1}) ∩
      (⋂ B ∈ F, {K : Finset β → Finset β → ℝ | ∑ A ∈ F, K A B ≤ 2 * ∑ x ∈ B, w x + ε}))) := by
    ext K
    simp [kernelSet]
  rw [e]
  have hc : ∀ A B, Continuous fun K : Finset β → Finset β → ℝ => K A B := fun A B =>
    (continuous_apply B).comp (continuous_apply A)
  refine (isCompact_box F).isClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun A => isClosed_iInter fun B =>
      isClosed_eq ((hc A B).mul continuous_const) continuous_const
  · exact isClosed_biInter fun A _ =>
      isClosed_eq (continuous_finsetSum _ fun B _ => hc A B) continuous_const
  · exact isClosed_biInter fun B _ =>
      isClosed_le (continuous_finsetSum _ fun A _ => hc A B) continuous_const

theorem kernelSet_anti (F : Finset (Finset β)) (w : β → ℝ) {ε ε' : ℝ} (h : ε ≤ ε') :
    kernelSet F w ε ⊆ kernelSet F w ε' := by
  rintro K ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, fun B hB => (h4 B hB).trans (by linarith)⟩

/-- For `ε > 0` the slack set is nonempty: round `w` up to a rational vector and use Hall. -/
theorem kernelSet_nonempty (F : Finset (Finset β)) (w : β → ℝ)
    (hw0 : ∀ x ∈ F.biUnion id, 0 ≤ w x)
    (hV : ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1))
    {ε : ℝ} (hε : 0 < ε) : (kernelSet F w ε).Nonempty := by
  classical
  set U := F.biUnion id
  have hU : ∀ B ∈ F, B ⊆ U := fun B hB x hx => mem_biUnion.2 ⟨B, hB, hx⟩
  set δ : ℝ := ε / (2 * (U.card + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hq : ∀ x, ∃ q : ℚ, w x < q ∧ (q : ℝ) < w x + δ := fun x =>
    exists_rat_btwn (lt_add_of_pos_right (w x) hδ)
  choose w' hw'1 hw'2 using hq
  have hw'0 : ∀ x ∈ U, (0 : ℚ) ≤ w' x := fun x hx => by
    have := hw0 x hx
    have := hw'1 x
    exact_mod_cast (show (0 : ℝ) ≤ w' x by linarith)
  have hV' : ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) →
      0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w' x - 1) := by
    intro V hVF hup
    have h := hV V hVF hup
    have hle : ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1) ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, ((w' x : ℚ) : ℝ) - 1) :=
      sum_le_sum fun A _ => by
        have : ∑ x ∈ A, w x ≤ ∑ x ∈ A, ((w' x : ℚ) : ℝ) := sum_le_sum fun x _ => (hw'1 x).le
        linarith
    have : (0 : ℝ) ≤ ((∑ A ∈ V, (2 * ∑ x ∈ A, w' x - 1) : ℚ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  obtain ⟨K', hK'0, hK'supp, hK'row, hK'col⟩ := kernel_of_hereditary F w' hw'0 hV'
  let K : Finset β → Finset β → ℝ := fun A B =>
    if A ∈ F ∧ B ∈ F ∧ A ⊆ B then (K' A B : ℝ) else 0
  have hKF : ∀ A ∈ F, ∀ B ∈ F, K A B = (K' A B : ℝ) := by
    intro A hA B hB
    by_cases hAB : A ⊆ B
    · simp [K, hA, hB, hAB]
    · have : K' A B = 0 := by
        by_contra hne
        exact hAB (hK'supp A hA B hB hne)
      simp [K, hAB, this]
  have hrowR : ∀ A ∈ F, ∑ B ∈ F, K A B = 1 := by
    intro A hA
    rw [sum_congr rfl fun B hB => hKF A hA B hB]
    exact_mod_cast hK'row A hA
  refine ⟨K, ?_, ?_, hrowR, ?_⟩
  · intro A B
    by_cases hA : A ∈ F
    · by_cases hB : B ∈ F
      · simp only [hA, hB, and_self, ↓reduceIte]
        rw [hKF A hA B hB]
        have h0 : (0 : ℝ) ≤ K' A B := by exact_mod_cast hK'0 A hA B hB
        refine ⟨h0, ?_⟩
        have hle : (K' A B : ℝ) ≤ ∑ B' ∈ F, (K' A B' : ℝ) :=
          single_le_sum (f := fun B' => (K' A B' : ℝ))
            (fun B' hB' => by exact_mod_cast hK'0 A hA B' hB') hB
        have : ∑ B' ∈ F, (K' A B' : ℝ) = 1 := by exact_mod_cast hK'row A hA
        linarith
      · simp [K, hB]
    · simp [K, hA]
  · intro A B
    by_cases hAB : A ⊆ B
    · simp [hAB]
    · simp [K, hAB]
  · intro B hB
    rw [sum_congr rfl fun A hA => hKF A hA B hB]
    have h1 : ∑ A ∈ F, (K' A B : ℝ) ≤ 2 * ∑ x ∈ B, ((w' x : ℚ) : ℝ) := by
      have := hK'col B hB
      exact_mod_cast this
    have h2 : ∑ x ∈ B, ((w' x : ℚ) : ℝ) ≤ ∑ x ∈ B, w x + B.card * δ := by
      have : ∑ x ∈ B, ((w' x : ℚ) : ℝ) ≤ ∑ x ∈ B, (w x + δ) :=
        sum_le_sum fun x _ => (hw'2 x).le
      rw [sum_add_distrib, sum_const, nsmul_eq_mul] at this
      exact this
    have h3 : (B.card : ℝ) * δ ≤ ε / 2 := by
      have hc : (B.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card (hU B hB)
      have hpos : (0 : ℝ) < 2 * (U.card + 1) := by positivity
      rw [hδdef, mul_div_assoc', div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith

/-- **The hereditary inequality for a real `w ≥ 0` gives a real kernel.** -/
theorem kernel_of_hereditaryR (F : Finset (Finset β)) (w : β → ℝ)
    (hw0 : ∀ x ∈ F.biUnion id, 0 ≤ w x)
    (hV : ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1)) :
    ∃ K : Finset β → Finset β → ℝ, IsKernelR F w K := by
  let t : ℕ → Set (Finset β → Finset β → ℝ) := fun n => kernelSet F w (1 / ((n : ℝ) + 1))
  have htd : ∀ n, t (n + 1) ⊆ t n := fun n => kernelSet_anti F w (by
    push_cast
    gcongr
    linarith)
  have htn : ∀ n, (t n).Nonempty := fun n => kernelSet_nonempty F w hw0 hV (by positivity)
  have ht0 : IsCompact (t 0) :=
    (isCompact_box F).of_isClosed_subset (isClosed_kernelSet F w _) fun K hK => hK.1
  have htcl : ∀ n, IsClosed (t n) := fun n => isClosed_kernelSet F w _
  obtain ⟨K, hK⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    ht0 htcl
  have hKn : ∀ n, K ∈ t n := Set.mem_iInter.1 hK
  obtain ⟨hbox, hsupp, hrow, -⟩ := hKn 0
  refine ⟨K, ?_, ?_, hrow, ?_⟩
  · intro A hA B hB
    have := hbox A B
    simp only [hA, hB, and_self, ↓reduceIte] at this
    exact this.1
  · intro A _ B _ hne
    by_contra hAB
    have := hsupp A B
    simp only [hAB, ↓reduceIte, mul_one] at this
    exact hne this
  · intro B hB
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have := (hKn n).2.2.2 B hB
    linarith

/-- **Proposition HK for real `w`: kernel form ⇔ hereditary form, for one family.** -/
theorem kernel_iff_hereditaryR (F : Finset (Finset β)) (w : β → ℝ)
    (hw0 : ∀ x ∈ F.biUnion id, 0 ≤ w x) :
    (∃ K : Finset β → Finset β → ℝ, IsKernelR F w K) ↔
      ∀ V ⊆ F, (∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V) → 0 ≤ ∑ A ∈ V, (2 * ∑ x ∈ A, w x - 1) :=
  ⟨fun ⟨K, hK⟩ V hVF hup => hereditary_of_kernelR F w K hK V hVF hup,
   kernel_of_hereditaryR F w hw0⟩

/-- The kernel form K of Theorem A with real `w` and `K` (paper, Definition 2.1(iv)). -/
def KFR : Prop :=
  ∀ (β : Type) [DecidableEq β] (F : Finset (Finset β)),
    UnionClosed F → (∃ A ∈ F, A.Nonempty) →
      ∃ (w : β → ℝ) (K : Finset β → Finset β → ℝ),
        (∀ x, 0 ≤ w x) ∧ (∑ x ∈ F.biUnion id, w x = 1) ∧ IsKernelR F w K

theorem hwr_iff_kfr : HWR ↔ KFR := by
  constructor
  · intro h β _ F hUC hne
    obtain ⟨w, hw0, hw1, hV⟩ := h β F hUC hne
    obtain ⟨K, hK⟩ := kernel_of_hereditaryR F w (fun x _ => hw0 x) hV
    exact ⟨w, K, hw0, hw1, hK⟩
  · intro h β _ F hUC hne
    obtain ⟨w, K, hw0, hw1, hK⟩ := h β F hUC hne
    exact ⟨w, hw0, hw1, fun V hVF hup => hereditary_of_kernelR F w K hK V hVF hup⟩

/-- **Frankl's conjecture ⇔ the kernel form with real `w` and `K`.** -/
theorem frankl_iff_kfr : Frankl ↔ KFR := frankl_iff_hwr.trans hwr_iff_kfr

/-- The rational kernel form and the real kernel form are equivalent. -/
theorem kf_iff_kfr : KF ↔ KFR := frankl_iff_kf.symm.trans frankl_iff_kfr

end FranklA
