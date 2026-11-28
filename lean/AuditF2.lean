/-
Audit file for the "F2 formalizations" section of frankl-lean/VERIFICATION.md: definitions,
statements and axioms of the Lean results that close gaps G1 (Poonen's theorem), G5 (real kernel)
and G6 (weighted `(3 - √5)/2` bound for arbitrary ground types) of frankl-lean/review-2/REVIEW.md.

Run: `lake env lean AuditF2.lean` (after `lake build FranklPoonen FranklKernelR FranklC1Any`).
-/
import FranklPoonen
import FranklKernelR
import FranklC1Any

/-! ### Definitions -/

#print FranklPoonen.FCFamily
#print FranklA.Certified
#print FranklPoonen.uplus
#print FranklPoonen.PoonenWeights
#print FranklA.IsKernelR
#print FranklA.KFR

/-! ### G1: Poonen's theorem -/

#check @FranklPoonen.poonen
#check @FranklPoonen.poonen_rat
#check @FranklPoonen.poonen_theorem
#check @FranklPoonen.not_fcFamily_triangle
#check @FranklPoonen.poonen_eq_form_needs_empty
#check @FranklPoonen.weighted_of_fcFamily
#check @FranklPoonen.certified_map

/-! ### G5: real kernel -/

#check @FranklA.hereditary_of_kernelR
#check @FranklA.kernel_of_hereditaryR
#check @FranklA.kernel_iff_hereditaryR
#check @FranklA.hwr_iff_kfr
#check @FranklA.frankl_iff_kfr
#check @FranklA.kf_iff_kfr

/-! ### G6: weighted `(3 - √5)/2` for arbitrary ground types -/

#check @FranklC1.union_closed_weighted_any
#check @FranklC1.hereditary_golden_any

/-! ### Axioms -/

#print axioms FranklPoonen.poonen
#print axioms FranklPoonen.poonen_rat
#print axioms FranklPoonen.poonen_theorem
#print axioms FranklPoonen.not_fcFamily_triangle
#print axioms FranklPoonen.poonen_eq_form_needs_empty
#print axioms FranklPoonen.weighted_of_fcFamily
#print axioms FranklPoonen.certified_map
#print axioms FranklA.hereditary_of_kernelR
#print axioms FranklA.kernel_of_hereditaryR
#print axioms FranklA.kernel_iff_hereditaryR
#print axioms FranklA.hwr_iff_kfr
#print axioms FranklA.frankl_iff_kfr
#print axioms FranklA.kf_iff_kfr
#print axioms FranklC1.union_closed_weighted_any
#print axioms FranklC1.hereditary_golden_any
