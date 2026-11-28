import Liu.Repair

/-! Audit: statement and axioms of the repair proposition (Proposition `prop:repair` of
`liu-psd-hypothesis/paper/liu-psd.tex`, the finitely supported repair of Liu's Theorem 12), of the
counterexample to its statement as first printed, and of the main lemmas. -/

open Liu

-- the objects
#print Liu.Psi
#print Liu.Phi
#print Liu.Pi00
#print Liu.f
#print Liu.h
#print Liu.mix
#print Liu.Jobj
#print Liu.IsProb
#print Liu.RepairFeasible
#print Liu.AtMostThreeAtoms
#print Liu.RepairAsPrinted
#print Liu.RepairStatement

-- main results
#check @Liu.repair
#check @Liu.not_repairAsPrinted
#check @Liu.repair_feasible_iff
#check @Liu.repair_general
-- main lemmas
#check @Liu.Psi_nonpos
#check @Liu.Jobj_line
#check @Liu.reduce0
#check @Liu.exists_minimizer

#print axioms Liu.repair
#print axioms Liu.not_repairAsPrinted
#print axioms Liu.repair_feasible_iff
#print axioms Liu.repair_general
#print axioms Liu.Psi_nonpos
#print axioms Liu.Jobj_line
#print axioms Liu.reduce0
#print axioms Liu.exists_minimizer
#print axioms Liu.endpoint
#print axioms Liu.isClosed_feasible
#print axioms Liu.continuous_Jobj
