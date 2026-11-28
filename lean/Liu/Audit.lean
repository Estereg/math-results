import Liu.Main

/-! Audit: statements and axioms of the Liu development. -/

open Liu

-- the statement, as defined from Liu's paper
#print Liu.h
#print Liu.f
#print Liu.Pi00
#print Liu.negForm
#print Liu.IsTangent
#print Liu.PSDHypothesis
#print Liu.Phi

-- main results
#check @Liu.psd_hypothesis
#check @Liu.negForm_nonneg
#check @Liu.lemma11_l1
-- intermediate results
#check @Liu.psd_x
#check @Liu.kernel_identity
#check @Liu.gram_ge
#check @Liu.phi_part
#check @Liu.inf_form_nonneg
#check @Liu.section_psd
#check @Liu.head_psd
#check @Liu.elim_psd
#check @Liu.B_eq
#check @Liu.Nmn_eq_tc
#check @Liu.hasSum_Wfull
#check @Liu.Wz_abs_le
#check @Liu.tc_abs_le
#check @Liu.phi_expand
#check @Liu.hasSum_G

#print axioms Liu.psd_hypothesis
#print axioms Liu.lemma11_l1
#print axioms Liu.head_psd
#print axioms head_pd
#print axioms head_symm

-- hash of the head matrix, to compare with liu-psd-hypothesis/verify/exact_checks.py
#eval (((List.range 38).foldl (fun acc i => (List.range 38).foldl (fun acc j =>
    acc + ((41 * (i + 2) + (j + 2) + 1 : Nat) : Int) * B (i + 2) (j + 2)) acc) (0 : Int)) % (2 ^ 61 - 1))
