import Graffiti343.CorollaryC
import Mathlib.Combinatorics.SimpleGraph.Star

/-! Axiom audit for Theorem B and Corollary C. Expected output for each `#print axioms` line:
`'…' depends on axioms: [propext, Classical.choice, Quot.sound]`. -/

open Graffiti343 SimpleGraph

#check @theorem_B
#check @theorem_B_of_not_exceptional
#check @epsilon
#check @support_bound_sharp
#check @card_supports_degTwo_le_or_path
#check @two_mul_totalDominationNumber_le_of_path
#check @two_mul_totalDominationNumber_le_path
#check @card_supports_le_two_of_path
#check @forall_degree_le_two_iff_iso_pathGraph
#check @corollary_C
#check @corollary_C_ceil
#check @corollary_C_compl_nat
#check @corollary_C_self_nat
#check @graffiti_343_general
#check @graffiti_343_general_self

#print axioms theorem_B
#print axioms theorem_B_of_not_exceptional
#print axioms support_bound_sharp
#print axioms card_supports_degTwo_le_or_path
#print axioms forall_degree_le_two_of_reachable
#print axioms two_mul_totalDominationNumber_le_of_path
#print axioms two_mul_totalDominationNumber_le_path
#print axioms card_supports_le_two_of_path
#print axioms depth_injective
#print axioms exists_depth_eq
#print axioms forall_degree_le_two_iff_iso_pathGraph
#print axioms pathGraph_degree_le_two
#print axioms corollary_C
#print axioms corollary_C_ceil
#print axioms corollary_C_compl_nat
#print axioms corollary_C_self_nat
#print axioms graffiti_343_general
#print axioms graffiti_343_general_self

/-! ### Sanity checks: the hypotheses are satisfiable, and each case is non-vacuous -/

/-- The star `K_{1,3}` is a tree on 4 vertices with no vertex of degree two: it satisfies the
hypotheses of `graffiti_343_general` but not the `hD2` hypothesis of `graffiti_343`. -/
example : (starGraph (0 : Fin 4)).IsTree ∧ 2 < Fintype.card (Fin 4) ∧
    degTwo (starGraph (0 : Fin 4)) = ∅ :=
  ⟨isTree_starGraph 0, by decide, by decide⟩

/-- `P₆` is exceptional: `ε(P₆) = 1`. -/
example : (pathGraph 6).IsTree ∧ 2 < Fintype.card (Fin 6) ∧ epsilon (pathGraph 6) = 1 :=
  ⟨isTree_pathGraph_add_one 5, by decide, by decide⟩

/-- `P₈` is not exceptional (`n ≡ 0 mod 4`, the case handled by
`two_mul_totalDominationNumber_le_of_path`). -/
example : epsilon (pathGraph 8) = 0 ∧ Fintype.card (Fin 8) % 4 = 0 ∧
    ∀ v, (pathGraph 8).degree v ≤ 2 := ⟨by decide, by decide, by decide⟩

/-- `P₇` and `K_{1,5}` are not exceptional: the hypothesis of `theorem_B_of_not_exceptional`
holds for them. -/
example : ¬ (Fintype.card (Fin 7) % 4 = 2 ∧ ∀ v, (pathGraph 7).degree v ≤ 2) := by decide
example : ¬ (Fintype.card (Fin 6) % 4 = 2 ∧ ∀ v, (starGraph (0 : Fin 6)).degree v ≤ 2) := by
  decide

/-- The hypotheses of `two_mul_totalDominationNumber_le_of_path` are satisfiable. -/
example : (pathGraph 4).IsTree ∧ 2 < Fintype.card (Fin 4) ∧
    (∀ v, (pathGraph 4).degree v ≤ 2) ∧ Fintype.card (Fin 4) % 4 = 0 :=
  ⟨isTree_pathGraph_add_one 3, by decide, by decide, by decide⟩

/-- `graffiti_343_general` implies `graffiti_343` (it drops `hD2`). -/
example {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 < Fintype.card V) (_hD2 : (degTwo T).Nonempty) :
    totalDominationNumber T ≤ annihilationNumber Tᶜ + ⌈((numCompDegTwo T : ℕ) : ℚ) / 2⌉₊ :=
  graffiti_343_general T hT hn

/-- Applied to the star `K_{1,3}` (where `D₂ = ∅`, so `c₂ = 0`): `γt ≤ A(T̄) + 0`. -/
example : totalDominationNumber (starGraph (0 : Fin 4)) ≤
    annihilationNumber (starGraph (0 : Fin 4))ᶜ +
      ⌈((numCompDegTwo (starGraph (0 : Fin 4)) : ℕ) : ℚ) / 2⌉₊ :=
  graffiti_343_general _ (isTree_starGraph 0) (by decide)

#eval epsilon (pathGraph 6)
#eval epsilon (pathGraph 10)
#eval epsilon (pathGraph 8)
#eval epsilon (starGraph (0 : Fin 6))
#eval (degTwo (starGraph (0 : Fin 4))).card
