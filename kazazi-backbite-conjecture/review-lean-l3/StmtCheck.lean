import Kazazi.L3.Theorem
import Kazazi.Theorem
import Kazazi.Ore.Theorem

open Kazazi

universe u

-- final statements are definitionally (in fact syntactically) the same types
example : (type_of% @kazazi_conjecture_7_8_via_L3.{u}) = (type_of% @kazazi_conjecture_7_8.{u}) := rfl
example : (type_of% @kazazi_ore_via_L3.{u}) = (type_of% @kazazi_ore.{u}) := rfl
-- and both equal the named propositions
example : (type_of% @kazazi_conjecture_7_8_via_L3.{u}) = Conjecture78.{u} := rfl
example : (type_of% @kazazi_ore_via_L3.{u}) = ConjectureOre.{u} := rfl

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for (a, b) in [(``kazazi_conjecture_7_8_via_L3, ``kazazi_conjecture_7_8), (``kazazi_ore_via_L3, ``kazazi_ore)] do
    let ta := (env.find? a).get!.type
    let tb := (env.find? b).get!.type
    let la := (env.find? a).get!.levelParams
    let lb := (env.find? b).get!.levelParams
    -- rename level params to compare syntactically
    let tb' := tb.instantiateLevelParams lb (la.map Level.param)
    logInfo m!"{a} vs {b}: syntactically equal after level renaming = {ta == tb'}; levels {la} {lb}"

#check @kazazi_conjecture_7_8
#check @kazazi_ore
#print Conjecture78
#print ConjectureOre
#print Kazazi.Dirac
#print Kazazi.Ore
#print Kazazi.IsHamPath
#print Kazazi.Reach
#print Kazazi.BBStep
#print Kazazi.backbiteFront
#print Kazazi.backbiteBack
#print Kazazi.KeyLemmaAt
#print Kazazi.Calc.Mode.Holds

-- edgeDist is not symmetric on arbitrary lists (lengths may differ); on two Hamiltonian
-- paths both edge sets have n-1 elements, so it is. Lk quantifies over ordered pairs, so
-- symmetry is not needed by any statement.
