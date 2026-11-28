import Kazazi

/-! Axiom audit for the Kazazi library. Only `propext`, `Classical.choice`, `Quot.sound` are
allowed. Run: `lake env lean Kazazi/Audit.lean` (after `lake build Kazazi`). -/

open Kazazi

-- the statement
#check @Kazazi.kazazi_conjecture_7_8
#check @Kazazi.Conjecture78
#check @Kazazi.KeyLemma
#check @Kazazi.main_of_keyLemma
#check @Kazazi.keyLemma

-- main theorems
#print axioms Kazazi.kazazi_conjecture_7_8
#print axioms Kazazi.keyLemma
#print axioms Kazazi.main_of_keyLemma
-- human part
#print axioms Kazazi.lemma1
#print axioms Kazazi.lemma2
#print axioms Kazazi.lemma3
#print axioms Kazazi.exit_of_junction
#print axioms Kazazi.ExitOf.mirror
#print axioms Kazazi.exits_clique
#print axioms Kazazi.keyLemma_any
#print axioms Kazazi.prop4
#print axioms Kazazi.main_dirac
#print axioms Kazazi.reach_rotate
-- calculus and checker
#print axioms Kazazi.Calc.checkLeaf_sound
#print axioms Kazazi.Calc.name_sound
#print axioms Kazazi.Calc.l1_sound
#print axioms Kazazi.Calc.check_sound
-- reduction of §5 and the certificates
#print axioms Kazazi.KL.reduce
#print axioms Kazazi.KL.model_toWorld
#print axioms Kazazi.KL.classList_complete
#print axioms Kazazi.KL.classList_covers
#print axioms Kazazi.KL.classList_valid
#print axioms Kazazi.KLCerts.K00.ok
#print axioms Kazazi.KLCerts.K83.ok
