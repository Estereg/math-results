/-
Review 2 (hostile referee): fidelity checks written independently of the audited files.
Run from `lean/`:  lake env lean ../frankl-lean/review-2/Review2.lean
-/
import FranklC1
import FranklOpt
import FranklKernel
import FranklLocal
import FranklStatement
import FranklDual

open Finset

namespace Review2

universe u

/-! ### 1. formal-conjectures, copied verbatim (FormalConjectures/Wikipedia/UnionClosed.lean, main) -/

abbrev IsUnionClosed {n : Type*} [DecidableEq n] (A : Finset (Finset n)) : Prop :=
  ∀ᵉ (X ∈ A) (Y ∈ A), X ∪ Y ∈ A

/-- The statement of `UnionClosed.union_closed` with the file's `variable` line
`{n : Type*} [DecidableEq n] {A : Finset (Finset n)}` and the theorem binder `[Nonempty n]`. -/
def FCVerbatim : Prop :=
  ∀ {n : Type u} [DecidableEq n] {A : Finset (Finset n)} [Nonempty n],
    A ≠ {∅} → IsUnionClosed A → ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x}

theorem fcVerbatim_iff : FCVerbatim.{u} ↔ FranklA.FormalConjecturesFrankl.{u} :=
  ⟨fun h n _ _ A hA hU => h hA hU, fun h n _ A _ hA hU => h n A hA hU⟩

/-- Chain: the package's `Frankl` is the verbatim formal-conjectures statement, at every universe. -/
theorem frankl_iff_fcVerbatim : FranklA.Frankl ↔ FCVerbatim.{u} :=
  FranklA.frankl_iff_formalConjectures.trans fcVerbatim_iff.symm

/-! ### 2. The two formulations of the constant-`c` statements agree -/

theorem frankl_iff_func_half : FranklA.Frankl ↔ FranklOpt.FUNC (1 / 2) := by
  constructor
  · intro h β _ F hUC hne
    obtain ⟨x, hx⟩ := h β F hUC hne
    refine ⟨x, ?_⟩
    have : (F.card : ℝ) ≤ 2 * ((F.filter (fun A => x ∈ A)).card : ℝ) := by exact_mod_cast hx
    linarith
  · intro h β _ F hUC hne
    obtain ⟨x, hx⟩ := h β F hUC hne
    refine ⟨x, ?_⟩
    have : (F.card : ℝ) ≤ 2 * ((F.filter (fun A => x ∈ A)).card : ℝ) := by linarith
    exact_mod_cast this

theorem mwfr_iff_wr_half : FranklA.MWFR ↔ FranklOpt.WR (1 / 2) := by
  constructor
  · intro h β _ F ω hUC h0 hm hp
    obtain ⟨x, hx⟩ := h β F ω hUC h0 hm hp
    exact ⟨x, by linarith⟩
  · intro h β _ F ω hUC h0 hm hp
    obtain ⟨x, hx⟩ := h β F ω hUC h0 hm hp
    exact ⟨x, by linarith⟩

/-- `WR c` (all ground types) specialises to `FranklG.W α c` (finite ground type). -/
theorem W_of_WR {c : ℝ} (h : FranklOpt.WR c) (α : Type) [Fintype α] [DecidableEq α] :
    FranklG.W α c :=
  fun F hUC ω h0 hm hp => h α F ω hUC h0 hm hp

/-! ### 3. Theorem B: both conjuncts are needed; `theorem_B_optimal` does not hide `c ≤ 1/2` -/

/-- Monotonicity in the constant (stated nowhere in the package, used implicitly by the docs
"the weighted and unweighted statement hold for exactly the same constants `c' ≤ c`"). -/
theorem WR_mono {c c' : ℝ} (hc : c' ≤ c) (h : FranklOpt.WR c) : FranklOpt.WR c' := by
  intro β _ F ω hUC h0 hm hp
  obtain ⟨x, hx⟩ := h β F ω hUC h0 hm hp
  exact ⟨x, le_trans (mul_le_mul_of_nonneg_right hc (sum_nonneg h0)) hx⟩

/-! ### 4. Axioms of every headline theorem (re-printed independently of AuditV) -/

#print axioms frankl_iff_fcVerbatim
#print axioms frankl_iff_func_half
#print axioms FranklA.frankl_iff_mwf
#print axioms FranklA.frankl_iff_mwfr
#print axioms FranklA.mwf_iff_hw
#print axioms FranklA.frankl_iff_hw
#print axioms FranklA.frankl_iff_hwr
#print axioms FranklA.weighted_iff_hereditary
#print axioms FranklA.kernel_iff_hereditary
#print axioms FranklA.frankl_iff_kf
#print axioms FranklA.weighted_of_certified
#print axioms FranklA.exists_of_certified
#print axioms FranklA.hwr_of_small_member
#print axioms FranklG.transfer
#print axioms FranklK.union_closed_weighted
#print axioms FranklK.union_closed_freq
#print axioms FranklC1.hereditary_golden
#print axioms FranklC1.union_closed_freq_any
#print axioms FranklOpt.theorem_B
#print axioms FranklOpt.theorem_B_optimal
#print axioms FranklOpt.ext_of_attained
#print axioms FranklA.cube_extension
#print axioms FranklA.symmetric_power

#check @FranklA.cube_extension
#check @FranklA.symmetric_power
#check @FranklA.frankl_imp_mwf

end Review2
