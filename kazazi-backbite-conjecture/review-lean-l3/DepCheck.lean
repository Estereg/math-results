import Kazazi.L3.Theorem

/-! Constant-level dependencies: for each target, the set of modules whose constants occur in the
transitive closure of its type and value. Also reports the environment's module list. -/

open Lean Elab Command

partial def closure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for c in ci.type.getUsedConstants do stack := c :: stack
      if let some v := ci.value? (allowOpaque := true) then
        for c in v.getUsedConstants do stack := c :: stack
      match ci with
      | .inductInfo ii => for c in ii.ctors do stack := c :: stack
      | _ => pure ()
  return seen

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  IO.println s!"environment: {mods.size} modules; Kazazi.* = {(mods.filter (`Kazazi).isPrefixOf).size}"
  for p in [`Kazazi.KLCerts, `Kazazi.KLCertsOre, `Kazazi.KL.Classes, `Kazazi.KL.ClassesOre,
            `Kazazi.Theorem, `Kazazi.Ore.Theorem, `Kazazi.Calc.Check] do
    IO.println s!"  {p}: {(mods.filter fun m => m == p || p.isPrefixOf m).size} modules loaded"
  for t in [``Kazazi.kazazi_conjecture_7_8_via_L3, ``Kazazi.kazazi_ore_via_L3, ``Kazazi.corB_dirac,
            ``Kazazi.corB_ore, ``Kazazi.thmA, ``Kazazi.lk_one] do
    let s := closure env [t]
    let mut used : Std.HashMap Name Nat := {}
    for n in s.toList do
      if let some i := env.getModuleIdxFor? n then
        let m := mods[i.toNat]!
        if (`Kazazi).isPrefixOf m then
          used := used.insert m (used.getD m 0 + 1)
    let l := used.toList.map (·.1) |>.toArray.qsort (·.toString < ·.toString)
    IO.println s!"{t}: {s.size} constants; Kazazi modules used ({l.size}):"
    IO.println s!"    {l.toList}"
