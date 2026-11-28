import Graffiti343.Main

/-! Axiom audit for the Conjecture 343 development. Expected output for each line:
`'…' depends on axioms: [propext, Classical.choice, Quot.sound]`. -/

open Graffiti343

#check @graffiti_343
#check @graffiti_343_nat
#check @totalDominationNumber_le_half_add
#check @support_bound
#check @card_supports_degTwo_le
#check @half_card_le_annihilationNumber

#print axioms graffiti_343
#print axioms graffiti_343_nat
#print axioms totalDominationNumber_le_half_add
#print axioms support_bound
#print axioms card_supports_degTwo_le
#print axioms half_card_le_annihilationNumber
#print axioms natCeil_half

/-! Sanity checks: the hypotheses of `graffiti_343` are satisfiable (path on 3 vertices), and
the annihilation number evaluates as by hand: `A(P₅) = 3`, `A(P̄₅) = 3`, `A(P̄₆) = 3`. -/

example : (SimpleGraph.pathGraph 3).IsTree ∧ 2 < Fintype.card (Fin 3) ∧
    (degTwo (SimpleGraph.pathGraph 3)).Nonempty :=
  ⟨SimpleGraph.isTree_pathGraph_add_one 2, by decide, ⟨1, by decide⟩⟩

#eval annihilationNumber (SimpleGraph.pathGraph 5)
#eval annihilationNumber (SimpleGraph.pathGraph 5)ᶜ
#eval annihilationNumber (SimpleGraph.pathGraph 6)ᶜ
#eval degreeSeq (SimpleGraph.pathGraph 5)ᶜ
