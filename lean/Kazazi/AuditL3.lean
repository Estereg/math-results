import Kazazi.L3.Theorem

/-! Audit of the third proof (paper, §10): statements, axioms, and the certificate modules that
the final theorems load. Run with `lake env lean Kazazi/AuditL3.lean`. -/

open Kazazi Kazazi.Calc Kazazi.KL

-- definitions
#print Kazazi.pathEdges
#print Kazazi.edgeDist
#print Kazazi.Lk
#print Kazazi.L3
#print Kazazi.DChain
-- statements
#check @Kazazi.thmA
#check @Kazazi.keyLemmaAt_of_L3
#check @Kazazi.corB_dirac
#check @Kazazi.corB_ore
#check @Kazazi.lk_zero
#check @Kazazi.lk_one
#check @Kazazi.l2_of_l1_dirac
#check @Kazazi.l3_of_l2_dirac
#check @Kazazi.l2_of_l1_ore
#check @Kazazi.l3_of_l2_ore
#check @Kazazi.l3_dirac
#check @Kazazi.l3_ore
#check @Kazazi.kazazi_conjecture_7_8_via_L3
#check @Kazazi.kazazi_ore_via_L3
#check @Kazazi.lk_succ
#check @Kazazi.Calc.checkM_sound
#check @Kazazi.Calc.checkA_sound
#check @Kazazi.Calc.checkChain_sound
-- axioms
#print axioms Kazazi.kazazi_conjecture_7_8_via_L3
#print axioms Kazazi.kazazi_ore_via_L3
#print axioms Kazazi.thmA
#print axioms Kazazi.keyLemmaAt_of_L3
#print axioms Kazazi.corB_dirac
#print axioms Kazazi.corB_ore
#print axioms Kazazi.lk_zero
#print axioms Kazazi.lk_one
#print axioms Kazazi.l2_of_l1_dirac
#print axioms Kazazi.l3_of_l2_dirac
#print axioms Kazazi.l2_of_l1_ore
#print axioms Kazazi.l3_of_l2_ore
#print axioms Kazazi.l3_dirac
#print axioms Kazazi.l3_ore
#print axioms Kazazi.lk_succ
#print axioms Kazazi.decomp
#print axioms Kazazi.Calc.checkM_sound
#print axioms Kazazi.Calc.checkA_sound
#print axioms Kazazi.Calc.checkChain_sound
#print axioms Kazazi.Calc.edgeDist_le_jdist
#print axioms Kazazi.Calc.validArr_ham
#print axioms Kazazi.KL.classListA_complete
#print axioms Kazazi.KL.tableA_ok
#print axioms Kazazi.L3Cert.Step1.step
#print axioms Kazazi.L3Cert.Step2D.step
#print axioms Kazazi.L3Cert.Step3D.step
#print axioms Kazazi.L3Cert.Step2O.step
#print axioms Kazazi.L3Cert.Step3O.step

-- the certificate modules in the environment of the final theorems
open Lean in
#eval show CoreM Unit from do
  let mods := (← getEnv).header.moduleNames
  let count := fun (p : Name) => (mods.filter fun m => p.isPrefixOf m).size
  IO.println s!"Kazazi.KLCerts.*: {count `Kazazi.KLCerts}, Kazazi.KLCertsOre.*: {count `Kazazi.KLCertsOre}"
  IO.println s!"Kazazi.KL.Classes: {mods.contains `Kazazi.KL.Classes}, Kazazi.KL.ClassesOre: {mods.contains `Kazazi.KL.ClassesOre}"
  IO.println s!"Kazazi.L3Cert.*: {count `Kazazi.L3Cert}"
