import Liu.TheoremB
import Liu.OValues
import Liu.Diverge

/-!
# Audit: Theorem B (sections of Liu's `[O_mn]`) and the divergence proposition

`#print` of the definitions the statements use, `#check` of the main statements, and
`#print axioms` of every theorem and lemma in `Liu/PowSeries2.lean`, `Liu/OExpand.lean`,
`Liu/TheoremB.lean`, `Liu/OValues.lean` and `Liu/Diverge.lean`.
-/

open Liu

-- definitions
#print Liu.Omega
#print Liu.HasTaylorCoeffs
#print Liu.liuSection
#print Liu.Ocoef
#print Liu.Pgram
#print Liu.cubic

-- Theorem B
#check @Liu.theoremB
#check @Liu.theoremB_principal
#check @Liu.hasTaylorCoeffs_Omega
#check @Liu.taylorCoeffs_unique
#check @Liu.taylorCoeffs_Omega_eq
#check @Liu.Ocoef_symm
#check @Liu.Ocoef_shift
#check @Liu.Ocoef_section_coercive
#check @Liu.Ocoef_section_pos
#check @Liu.Ocoef_values

-- the divergence proposition
#check @Liu.cubic_root_exists
#check @Liu.cubic_root_unique
#check @Liu.liuO_unbounded
#check @Liu.liuO_not_summable
#check @Liu.liuO_diverge_of_gt

-- axioms of every new theorem and lemma
#print axioms Liu.powser_eq_zero
#print axioms Liu.taylorCoeffs_unique
#print axioms Liu.hasSum_of_rows
#print axioms Liu.hasTaylorCoeffs_swap
#print axioms Liu.taylorCoeffs_symm
#print axioms Liu.Omega_symm
#print axioms Liu.one_sub_abs_le
#print axioms Liu.Omega_eq
#print axioms Liu.hasSum_G_abs
#print axioms Liu.summable_tc_mul_abs
#print axioms Liu.hasSum_tc_abs
#print axioms Liu.hasSum_Wfull_abs
#print axioms Liu.phi_expand_abs
#print axioms Liu.hasSum_lc
#print axioms Liu.hasSum_row
#print axioms Liu.hasSum_Frow
#print axioms Liu.lc_abs_le
#print axioms Liu.sh_abs_le
#print axioms Liu.tc0_abs_le
#print axioms Liu.Wall_abs_le
#print axioms Liu.summable_of_bound
#print axioms Liu.hasSum_F2
#print axioms Liu.hasSum_xyF
#print axioms Liu.Pc_eq_zero
#print axioms Liu.hasSum_Pc
#print axioms Liu.gw_nonneg
#print axioms Liu.gw_le_one
#print axioms Liu.γs_of_lt
#print axioms Liu.γs_of_gt
#print axioms Liu.abs_γs
#print axioms Liu.γs_one_nonneg
#print axioms Liu.sum_choose_pow
#print axioms Liu.sum_γs
#print axioms Liu.gf_zero_out
#print axioms Liu.sum_gf
#print axioms Liu.hasSum_gf
#print axioms Liu.abs_gf_le
#print axioms Liu.gf_one_nonneg
#print axioms Liu.hasSum_gw
#print axioms Liu.abs_Ixy_le
#print axioms Liu.hasSum_GI
#print axioms Liu.hasTaylorCoeffs_Omega
#print axioms Liu.taylorCoeffs_Omega_eq
#print axioms Liu.Ocoef_symm
#print axioms Liu.γs_zero_right
#print axioms Liu.Gc_split
#print axioms Liu.gw_shift
#print axioms Liu.Ocoef_shift
#print axioms Liu.Pgram_eq_range
#print axioms Liu.qf_gram
#print axioms Liu.Pgram_qf_nonneg
#print axioms Liu.E_section_coercive
#print axioms Liu.Ocoef_section_coercive
#print axioms Liu.Ocoef_section_pos
#print axioms Liu.theoremB
#print axioms Liu.theoremB_principal
#print axioms Liu.Ocoef_values
#print axioms Liu.cubic_sub
#print axioms Liu.cubic_lt
#print axioms Liu.cubic_root_unique
#print axioms Liu.cubic_root_exists
#print axioms Liu.cubic_root_bounds
#print axioms Liu.uD_eq
#print axioms Liu.Omega_diag
#print axioms Liu.AD_pos
#print axioms Liu.analyticAt_BD
#print axioms Liu.analyticAt_omega
#print axioms Liu.continuous_uD
#print axioms Liu.hasSum_antidiag
#print axioms Liu.mem_eball_of_abs_lt
#print axioms Liu.liuO_unbounded
#print axioms Liu.liuO_not_summable
#print axioms Liu.liuO_diverge_of_gt
