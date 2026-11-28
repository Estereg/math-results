/-
Audit file for the "F8 formalizations" section of frankl-lean/VERIFICATION.md: definitions,
statements and axioms of the Lean results that close items 2–5 of its former list
"Still not formalized" (PROOF.md Consequences 1, 3, 4, the up-set clause, the written Lemma 3,
ADDENDA §5).

Run: `lake env lean AuditF8.lean` (after `lake build FranklTransfer FranklRemarks FranklSmall
FranklEquidist`).
-/
import FranklTransfer
import FranklRemarks
import FranklSmall
import FranklEquidist

/-! ### Cross-check: the explicit transfer re-derives `Frankl → MWF` -/

namespace AuditF8

/-- An independent second route to `FranklA.frankl_imp_mwf`: by contraposition through the explicit
counterexample family `FranklA.transferFamily0`. -/
theorem frankl_imp_mwf_via_transfer : FranklA.Frankl → FranklA.MWF := by
  intro hF β _ F ω hUC hmono hpos
  by_contra h
  push Not at h
  exact FranklA.not_frankl_of_violation F hUC ω hmono hpos h hF

end AuditF8

/-! ### Definitions -/

#print FranklA.wminOf
#print FranklA.qOf
#print FranklA.aOf
#print FranklA.mOf
#print FranklA.kOf
#print FranklA.productFamily
#print FranklA.floorExp
#print FranklA.transferAux
#print FranklA.transferFamily
#print FranklA.transferFamily0
#print FranklA.inducedWeight
#print FranklA.cM
#print FranklA.blockPower
#print FranklA.cyc5
#print FranklA.cyc5Up
#print FranklA.convPow

/-! ### Item 2: Consequence 1 (explicit counterexample transfer) -/

#check @FranklA.counterexample_transfer
#check @FranklA.transfer_pos
#check @FranklA.counterexample_transfer_real
#check @FranklA.not_frankl_of_violation
#check @FranklA.explicit_pair
#check @FranklA.card_transferAux
#check @FranklA.card_filter_old
#check @FranklA.two_mul_card_filter_new
#check @AuditF8.frankl_imp_mwf_via_transfer

/-! ### Item 3: up-set clause and Consequence 3 -/

#check @FranklA.fc_upset_of_hereditary
#check @FranklA.fc_upset_of_weighted
#check @FranklA.fc_upset_of_kernel
#check @FranklA.monotone_of_mean
#check @FranklA.monotone_of_geometric
#check @FranklA.weighted_of_mean
#check @FranklA.weighted_of_mean_frankl

/-! ### Item 4: Lemma 3 (conclusion with explicit parameters; the equidistribution step) -/

#check @FranklA.lemma3_explicit
#check @FranklA.lemma3_approx
#check @FranklA.convPow_eq_sum_tuples
#check @FranklA.dft_convPow
#check @FranklA.norm_dft_lt_one
#check @FranklA.convPow_tendsto
#check @FranklA.expect_tendsto

/-! ### Item 5: computational claims with a short exact proof -/

#check @FranklA.hwr_of_card_le_five
#check @FranklA.upset_sum_cM_nonneg
#check @FranklA.card_blockPower
#check @FranklA.unionClosed_blockPower
#check @FranklA.two_mul_card_filter_blockPower
#check @FranklA.blockPower_imbalance_zero
#check @FranklA.blockPower_hw
#check @FranklA.matching_iff_dominates
#check @FranklA.cyc5_card
#check @FranklA.cyc5_unionClosed
#check @FranklA.cyc5_generated
#check @FranklA.cyc5Up_upset
#check @FranklA.cyc5Up_no_matching

/-! ### Axioms -/

#print axioms FranklA.counterexample_transfer
#print axioms FranklA.transfer_pos
#print axioms FranklA.counterexample_transfer_real
#print axioms FranklA.not_frankl_of_violation
#print axioms FranklA.explicit_pair
#print axioms AuditF8.frankl_imp_mwf_via_transfer
#print axioms FranklA.fc_upset_of_hereditary
#print axioms FranklA.fc_upset_of_weighted
#print axioms FranklA.fc_upset_of_kernel
#print axioms FranklA.monotone_of_mean
#print axioms FranklA.monotone_of_geometric
#print axioms FranklA.weighted_of_mean
#print axioms FranklA.weighted_of_mean_frankl
#print axioms FranklA.lemma3_explicit
#print axioms FranklA.lemma3_approx
#print axioms FranklA.convPow_eq_sum_tuples
#print axioms FranklA.dft_convPow
#print axioms FranklA.norm_dft_lt_one
#print axioms FranklA.convPow_tendsto
#print axioms FranklA.expect_tendsto
#print axioms FranklA.hwr_of_card_le_five
#print axioms FranklA.upset_sum_cM_nonneg
#print axioms FranklA.card_blockPower
#print axioms FranklA.two_mul_card_filter_blockPower
#print axioms FranklA.blockPower_imbalance_zero
#print axioms FranklA.blockPower_hw
#print axioms FranklA.matching_iff_dominates
#print axioms FranklA.cyc5_card
#print axioms FranklA.cyc5_unionClosed
#print axioms FranklA.cyc5_generated
#print axioms FranklA.cyc5Up_upset
#print axioms FranklA.cyc5Up_no_matching
