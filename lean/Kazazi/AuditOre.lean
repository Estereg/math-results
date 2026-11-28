import Kazazi.Ore.Theorem

/-! Axiom audit for the Ore-type strengthening. Only `propext`, `Classical.choice`, `Quot.sound` are
allowed (in particular no `Lean.ofReduceBool`). Run: `lake env lean Kazazi/AuditOre.lean` (after
`lake build Kazazi.Ore.Theorem`). -/

open Kazazi

-- the statements
#check @Kazazi.kazazi_ore
#check @Kazazi.kazazi_conjecture_7_8_of_ore
#check @Kazazi.conjecture78_of_ore
#check @Kazazi.ConjectureOre
#check @Kazazi.KeyLemmaOre
#check @Kazazi.main_of_keyLemmaOre
#check @Kazazi.keyLemmaOre
#check @Kazazi.Ore
#check @Kazazi.Calc.ValidOre

-- main theorems
#print axioms Kazazi.kazazi_ore
#print axioms Kazazi.kazazi_conjecture_7_8_of_ore
#print axioms Kazazi.conjecture78_of_ore
#print axioms Kazazi.keyLemmaOre
#print axioms Kazazi.main_of_keyLemmaOre
-- human part
#print axioms Kazazi.lemma1_sum
#print axioms Kazazi.lemma1_ore
#print axioms Kazazi.Ore.mono
#print axioms Kazazi.Dirac.ore
#print axioms Kazazi.four_le_card_ore
#print axioms Kazazi.lemma3_sum
#print axioms Kazazi.lemma3_ore
#print axioms Kazazi.exits_clique
#print axioms Kazazi.keyLemma_any
#print axioms Kazazi.prop4
#print axioms Kazazi.main_of
#print axioms Kazazi.main_ore
-- calculus and Ore checker
#print axioms Kazazi.Calc.checkLeaf_soundOre
#print axioms Kazazi.Calc.l1_sound_sum
#print axioms Kazazi.Calc.atom_ne
#print axioms Kazazi.Calc.ore_sound
#print axioms Kazazi.Calc.checkOre_sound
#print axioms Kazazi.Calc.checkNOre_valid
-- reduction of §5 and the Ore certificates
#print axioms Kazazi.KL.reduce
#print axioms Kazazi.KL.classListOre_complete
#print axioms Kazazi.KL.classListOre_covers
#print axioms Kazazi.KL.classListOre_valid
#print axioms Kazazi.KLCertsOre.K00.ok
#print axioms Kazazi.KLCertsOre.K82.ok
#print axioms Kazazi.KLCertsOre.K83.ok
