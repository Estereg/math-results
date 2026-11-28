/-
Audit file for frankl-lean/VERIFICATION.md: statements, definitions and axioms of every headline
theorem of the union-closed part of the package, and one cross-check.

Run: `lake env lean AuditV.lean` (after `lake build` of the libraries imported below).
-/
import FranklC1
import FranklKernel
import FranklLocal
import FranklOpt

open Finset

/-! ### Definitions -/

#print FranklA.UnionClosed
#print FranklA.Frankl
#print FranklA.FormalConjecturesFrankl
#print FranklA.MWF
#print FranklA.MWFR
#print FranklA.HW
#print FranklA.HWR
#print FranklA.IsKernel
#print FranklA.KF
#print FranklA.Certified
#print FranklOpt.FUNC
#print FranklOpt.WR
#print FranklG.E
#print FranklG.W

/-! ### Statements -/

#check @FranklA.frankl_iff_formalConjectures
#check @FranklA.frankl_iff_mwf
#check @FranklA.mwf_iff_hw
#check @FranklA.frankl_iff_hw
#check @FranklA.frankl_iff_mwfr
#check @FranklA.frankl_iff_hwr
#check @FranklA.weighted_iff_hereditary
#check @FranklA.kernel_iff_hereditary
#check @FranklA.frankl_iff_kf
#check @FranklA.upset_of_certified
#check @FranklA.weighted_of_certified
#check @FranklA.exists_of_certified
#check @FranklA.certified_small
#check @FranklA.hwr_of_small_member
#check @FranklG.transfer
#check @FranklK.union_closed_weighted
#check @FranklK.union_closed_freq
#check @FranklC1.hereditary_golden
#check @FranklC1.union_closed_freq_any
#check @FranklOpt.ext_of_attained
#check @FranklOpt.theorem_B
#check @FranklOpt.theorem_B_optimal

/-! ### Axioms -/

#print axioms FranklA.frankl_iff_formalConjectures
#print axioms FranklA.frankl_iff_mwf
#print axioms FranklA.mwf_iff_hw
#print axioms FranklA.frankl_iff_hw
#print axioms FranklA.frankl_iff_mwfr
#print axioms FranklA.frankl_iff_hwr
#print axioms FranklA.weighted_iff_hereditary
#print axioms FranklA.kernel_iff_hereditary
#print axioms FranklA.frankl_iff_kf
#print axioms FranklA.upset_of_certified
#print axioms FranklA.weighted_of_certified
#print axioms FranklA.exists_of_certified
#print axioms FranklA.certified_small
#print axioms FranklA.hwr_of_small_member
#print axioms FranklG.transfer
#print axioms FranklK.union_closed_weighted
#print axioms FranklK.union_closed_freq
#print axioms FranklC1.hereditary_golden
#print axioms FranklC1.union_closed_freq_any
#print axioms FranklOpt.theorem_B
#print axioms FranklOpt.theorem_B_optimal

/-! ### Cross-check: Theorem B at `c = 1/2` with `H₀ = {∅, {()}}` re-proves `Frankl → MWFR`

This goes through the base-`|H₀|` machinery of `FranklOpt` (here `|H₀| = 2`) and the
`H₀`-extension, not through `FranklA.cube_extension`, so it is an independent second route to the
implication `FranklA.frankl_iff_mwfr` proves. -/

theorem AuditV.frankl_imp_mwfr_via_B : FranklA.Frankl → FranklA.MWFR := by
  intro hF β _ F ω hUC hω hmono hpos
  have hFUNC : FranklOpt.FUNC (1 / 2) := by
    intro β _ F hUC hne
    obtain ⟨x, hx⟩ := hF β F hUC hne
    refine ⟨x, ?_⟩
    have : (F.card : ℝ) ≤ 2 * (F.filter (fun A => x ∈ A)).card := by exact_mod_cast hx
    linarith
  let H₀ : Finset (Finset Unit) := {∅, {()}}
  have hH₀ : FranklA.UnionClosed H₀ := by unfold FranklA.UnionClosed; decide
  have hne : ∃ A ∈ H₀, A.Nonempty := ⟨{()}, by decide, ⟨(), by decide⟩⟩
  have hatt : ∀ y : Unit, ((H₀.filter (fun A => y ∈ A)).card : ℝ) ≤ 1 / 2 * H₀.card := by
    intro y
    have h1 : (H₀.filter (fun A => y ∈ A)).card = 1 := by cases y; decide
    have h2 : H₀.card = 2 := by decide
    rw [h1, h2]
    norm_num
  obtain ⟨x, hx⟩ := FranklOpt.theorem_B (1 / 2) hFUNC H₀ hH₀ hne hatt β F ω hUC hω hmono hpos
  exact ⟨x, by linarith⟩

#print axioms AuditV.frankl_imp_mwfr_via_B
