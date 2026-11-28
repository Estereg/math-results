import Graffiti343.TheoremBInduction

/-! Axiom audit for the second proof of Theorem B (the longest-path induction of Appendix A).
Expected output for each `#print axioms` line:
`'…' depends on axioms: [propext, Classical.choice, Quot.sound]`.

The `#eval` below walks the dependency graph of `theorem_B_induction` (types and proof terms of
every constant it uses, transitively) and fails if it reaches the support bound or the
colouring lemmas behind it. As a control it checks that the closure of `theorem_B` does reach
`support_bound_sharp`. -/

open Graffiti343

#check @theorem_B_induction
#check @theorem_B_step
#check @theorem_B_induction_aux

/-- The two proofs of Theorem B have the same statement. -/
example : type_of% @theorem_B_induction.{0} = type_of% @theorem_B.{0} := rfl

#print axioms theorem_B_induction
#print axioms theorem_B_step
#print axioms theorem_B_induction_aux
#print axioms base_case
#print axioms case1
#print axioms case2
#print axioms case3B
#print axioms case3A_i
#print axioms case3A_alpha
#print axioms case3A_beta
#print axioms case3A_gamma
#print axioms reduce
#print axioms two_mul_card_cc_add_sum_degree
#print axioms kappa_insert
#print axioms numCompDegTwo_sub
#print axioms epsilon_sub
#print axioms exists_tds_swap

open Lean in
/-- All constants reachable from `todo` through types and values, with a step budget `fuel`;
the flag is `false` if the budget ran out. -/
def depClosure (env : Environment) : ℕ → List Name → NameSet → NameSet × Bool
  | 0, todo, seen => (seen, todo.isEmpty)
  | _ + 1, [], seen => (seen, true)
  | fuel + 1, n :: rest, seen =>
    if seen.contains n then depClosure env fuel rest seen
    else
      match env.find? n with
      | some ci => depClosure env fuel (ci.getUsedConstantsAsSet.toList ++ rest) (seen.insert n)
      | none => depClosure env fuel rest (seen.insert n)

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let excluded := [``support_bound_sharp, ``support_bound, ``two_mul_add_card_le,
    ``two_mul_add_card_le_of_adj, ``two_mul_totalDominationNumber_le_path,
    ``two_mul_totalDominationNumber_of_path, ``theorem_B, ``theorem_B_of_not_exceptional,
    ``two_mul_totalDominationNumber_le_of_path, ``two_mul_card_filter_range_le,
    ``card_supports_degTwo_le_or_path, ``card_supports_le_two_of_path, ``card_supports_degTwo_le]
  let (s, done) := depClosure env 100000000 [``theorem_B_induction] {}
  unless done do throwError "dependency walk did not finish"
  for bad in excluded do
    if s.contains bad then throwError "theorem_B_induction depends on {bad}"
  let (ctrl, _) := depClosure env 100000000 [``theorem_B] {}
  unless ctrl.contains ``support_bound_sharp do
    throwError "control failed: theorem_B should depend on support_bound_sharp"
  logInfo m!"theorem_B_induction: {s.size} constants in its dependency closure, none of {excluded}"
