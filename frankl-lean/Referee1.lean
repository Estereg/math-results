/-
Referee file 1: axiom audit and fully elaborated statements of the final theorems.
Compile with `lake env lean Referee1.lean`.
-/
import FranklK

-- Final theorems
#print axioms FranklK.union_closed_weighted
#print axioms FranklK.union_closed_freq
#print axioms FranklK.oneVar_golden

-- Critical intermediate theorems
#print axioms Sharp1.one_var_sharp
#print axioms Sharp1.F_nonneg_left
#print axioms Sharp1.F_nonneg_right
#print axioms Sharp1.k_nonneg_left
#print axioms Sharp1.F_hasDerivAt
#print axioms EntIneq.G_concave
#print axioms EntIneq.G_eq
#print axioms EntIneq.one_var
#print axioms FranklJ.two_var
#print axioms FranklJ.twoVar_of_oneVar
#print axioms FranklJ.W_of_oneVar
#print axioms FranklJ.W_golden
#print axioms FranklJ.union_closed_weighted_golden
#print axioms FranklJ.union_closed_freq_golden
#print axioms FranklH.pair_ineq
#print axioms FranklH.main_ind
#print axioms FranklH.E_of_twoVar
#print axioms FranklH.weighted_of_twoVar
#print axioms FranklG.gibbs
#print axioms FranklG.transfer
#print axioms FranklG.W_imp_freq

-- Statements as elaborated (signature only), then with all instances explicit.
#check @FranklK.union_closed_weighted
#check @FranklK.union_closed_freq

set_option pp.explicit true in
#check @FranklK.union_closed_freq

-- Definitions used along the chain, as stored in the environment.
#print FranklG.eta
#print FranklG.ent
#print FranklG.IsDist
#print FranklG.marg
#print FranklG.unionLaw
#print FranklG.E
#print FranklG.W
#print FranklG.bin
#print FranklH.TwoVar
#print FranklH.proj
#print FranklH.com
#print FranklH.Supp
#print FranklJ.OneVar

-- `FranklH.bin` and `EntIneq.bin` were merged into the single definition `FranklG.bin`
-- (referee remark R6); the former `rfl` check between the two copies is no longer needed.
