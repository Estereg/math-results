import Liu.Measure
import Liu.Lemma11Measure

/-! Audit: statements and axioms of the general-measure form of Liu's PSD hypothesis. -/

open Liu

-- the statement
#print Liu.I01
#print Liu.sint
#print Liu.negFormM
#print Liu.IsTangentM
#print Liu.PSDHypothesisMeasure

-- main results
#check @Liu.psd_hypothesis_measure
#check @Liu.negFormM_nonneg
#check @Liu.psd_hypothesis_signed
#check @Liu.sint_one_signed
#check @Liu.negFormM_eq_prod
#check @Liu.psdHypothesis_of_measure
#check @Liu.psd_hypothesis'
#print Liu.PhiM
#print Liu.segM
#check @Liu.lemma11_l1_measure
#check @Liu.PhiM_segment
-- intermediate results
#check @Liu.negFormM_split
#check @Liu.gram_geM
#check @Liu.phi_partM
#check @Liu.hasSum_sint
#check @Liu.continuous_sint
#check @Liu.sint_atoms

#print axioms Liu.psd_hypothesis_measure
#print axioms Liu.psd_hypothesis_signed
#print axioms Liu.negFormM_eq_prod
#print axioms Liu.psd_hypothesis'
#print axioms Liu.lemma11_l1_measure
