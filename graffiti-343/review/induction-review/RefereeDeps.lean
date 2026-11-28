import Graffiti343

/-! Referee's independent checks (not the formalizer's walker).
1. Structural (`==`, not `rfl`) equality of the types of `theorem_B_induction` and `theorem_B`,
   with identical universe parameter lists.
2. Worklist closure over types and values (including recursors/ctors reached through
   `getUsedConstants`), reported by defining module, for every `Graffiti343.*` constant. -/

open Lean Meta Elab Command

def closure (env : Environment) (root : Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for c in ci.type.getUsedConstants do stack := stack.push c
      if let some v := ci.value? (allowOpaque := true) then
        for c in v.getUsedConstants do stack := stack.push c
      -- inductive types: also follow constructors and recursors
      match ci with
      | .inductInfo ii => for c in ii.ctors do stack := stack.push c
      | _ => pure ()
  return seen

#eval show CommandElabM Unit from do
  let env ← getEnv
  let a := env.find? ``Graffiti343.theorem_B_induction |>.get!
  let b := env.find? ``Graffiti343.theorem_B |>.get!
  logInfo m!"levelParams: {a.levelParams} vs {b.levelParams}; types structurally equal: {a.type == b.type}"
  let s := closure env ``Graffiti343.theorem_B_induction
  let t := closure env ``Graffiti343.theorem_B
  let mut rows : Array String := #[]
  for n in s.toArray do
    if (`Graffiti343).isPrefixOf n then
      let m := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD `here
      rows := rows.push s!"{m} {n}"
  rows := rows.qsort (· < ·)
  logInfo m!"closure size {s.size}; Graffiti343 constants: {rows.size}\n{String.intercalate "\n" rows.toList}"
  -- Graffiti343 constants used by theorem_B but NOT by theorem_B_induction
  let mut only : Array String := #[]
  for n in t.toArray do
    if (`Graffiti343).isPrefixOf n && !s.contains n then
      let m := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD `here
      only := only.push s!"{m} {n}"
  only := only.qsort (· < ·)
  logInfo m!"used by theorem_B only: {only.size}\n{String.intercalate "\n" only.toList}"
