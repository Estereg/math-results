import Graffiti343
open Lean Elab Command
#eval show CommandElabM Unit from do
  let env ← getEnv
  let a := env.find? ``Graffiti343.theorem_B_induction |>.get!
  let b := env.find? ``Graffiti343.theorem_B |>.get!
  let a' := a.type.instantiateLevelParams a.levelParams (b.levelParams.map Level.param)
  logInfo m!"after renaming {a.levelParams} -> {b.levelParams}: structurally equal = {a' == b.type}"
  logInfo m!"theorem_B_induction is a theorem: {a matches .thmInfo _}; theorem_B: {b matches .thmInfo _}"
