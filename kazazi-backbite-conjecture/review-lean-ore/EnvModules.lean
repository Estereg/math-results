import Kazazi.Ore.Theorem
import Lean
/-! Scratch check: which Kazazi certificate modules the environment of `Kazazi.Ore.Theorem` loads. -/
open Lean in
#eval show CoreM Unit from do
  let mods := (← getEnv).header.moduleNames
  let c (p : Name) := (mods.filter (fun m => p.isPrefixOf m)).size
  IO.println s!"KLCerts: {c `Kazazi.KLCerts}, KLCertsOre: {c `Kazazi.KLCertsOre}, KL.Classes loaded: {mods.contains `Kazazi.KL.Classes}, Kazazi.Theorem loaded: {mods.contains `Kazazi.Theorem}"
