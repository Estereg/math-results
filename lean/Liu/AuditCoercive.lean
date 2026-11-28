import Liu.Coercive

/-! Audit: statements and axioms of the coercivity theorem (Theorem A of `liu-psd-hypothesis/paper/liu-psd.tex`,
`REPORT.md` Theorem 1), strict positivity, the zero set, strict Lemma 11 and the finite cases. -/

open Liu

-- the statement, in the paper's coordinate `x`
#print Liu.negFormX
#print Liu.momX
#print Liu.coerNormX
#print Liu.xZero
#print Liu.Coercivity
#print Liu.StrictPositivity
#print Liu.ZeroSet

-- main results
#check @Liu.coercivity
#check @Liu.strictPositivity
#check @Liu.zeroSet
#check @Liu.coercivity_signed
#check @Liu.summable_coerNormX
#check @Liu.lemma11_l1_measure_strict
#check @Liu.negForm_coercive
#check @Liu.negForm_pos
-- the same in Liu's coordinate `s = 1 - x`
#print Liu.coerNormM
#print Liu.sOne
#check @Liu.negFormM_coercive
#check @Liu.negFormM_pos
#check @Liu.negFormM_eq_zero_iff
#check @Liu.negFormM_map
#check @Liu.momM_map
-- intermediate results
#check @Liu.section_coercive
#check @Liu.inf_form_coercive
#check @Liu.tendsto_sections
#check @Liu.absorb
#check @Liu.sint_eq_of_moments

#print axioms Liu.coercivity
#print axioms Liu.strictPositivity
#print axioms Liu.zeroSet
#print axioms Liu.coercivity_signed
#print axioms Liu.summable_coerNormX
#print axioms Liu.lemma11_l1_measure_strict
#print axioms Liu.negForm_coercive
#print axioms Liu.negForm_pos
#print axioms Liu.negFormM_coercive
#print axioms Liu.negFormM_pos
#print axioms Liu.negFormM_eq_zero_iff
