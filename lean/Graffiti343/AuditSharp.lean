import Graffiti343.Sharp

/-! Axiom audit for `Sharp.lean`. Expected output for each `#print axioms` line:
`'…' depends on axioms: [propext, Classical.choice, Quot.sound]`. -/

open Graffiti343 SimpleGraph

#check @IsTotalDominating.map_iso
#check @totalDominationNumber_congr
#check @degree_eq_two_of_interior
#check @degree_eq_one_of_depth_last
#check @degree_eq_one_iff_depth
#check @numCompDegTwo_eq_one_of_leafRoot
#check @card_leaves_of_leafRoot
#check @numCompDegTwo_eq_one_of_path
#check @card_leaves_of_path
#check @card_le_two_mul_totalDominationNumber_of_path
#check @add_two_le_two_mul_totalDominationNumber_of_path
#check @two_mul_totalDominationNumber_of_path
#check @totalDominationNumber_of_path
#check @two_mul_totalDominationNumber_of_path_of_odd_or_two
#check @two_mul_totalDominationNumber_of_path_of_zero
#check @annihilationNumber_compl_of_path
#check @two_mul_totalDominationNumber_of_exceptional
#check @theorem_B_eq_of_exceptional
#check @sharp_a
#check @sharp_b
#check @sharp_c
#check @sharp_d'
#check @sharp_d
#check @sharp_a_pathGraph
#check @sharp_b_pathGraph
#check @sharp_c_pathGraph
#check @totalDominationNumber_pathGraph
#check @numCompDegTwo_pathGraph

#print axioms IsTotalDominating.map_iso
#print axioms totalDominationNumber_congr
#print axioms degree_eq_two_of_interior
#print axioms degree_eq_one_of_depth_last
#print axioms degree_eq_one_iff_depth
#print axioms numCompDegTwo_eq_one_of_leafRoot
#print axioms card_leaves_of_leafRoot
#print axioms numCompDegTwo_eq_one_of_path
#print axioms card_leaves_of_path
#print axioms card_le_two_mul_totalDominationNumber_of_path
#print axioms add_two_le_two_mul_totalDominationNumber_of_path
#print axioms two_mul_totalDominationNumber_of_path
#print axioms totalDominationNumber_of_path
#print axioms two_mul_totalDominationNumber_of_path_of_odd_or_two
#print axioms two_mul_totalDominationNumber_of_path_of_zero
#print axioms annihilationNumber_compl_of_path
#print axioms two_mul_totalDominationNumber_of_exceptional
#print axioms theorem_B_eq_of_exceptional
#print axioms sharp_a
#print axioms sharp_b
#print axioms sharp_c
#print axioms sharp_d'
#print axioms sharp_d
#print axioms sharp_a_pathGraph
#print axioms sharp_b_pathGraph
#print axioms sharp_c_pathGraph
#print axioms totalDominationNumber_pathGraph
#print axioms numCompDegTwo_pathGraph

/-! Sanity checks: the exact formula gives `γt(P₃), γt(P₄), γt(P₅), γt(P₆) = 2, 2, 3, 4`, which
matches hand computation; `c(<D₂(P₃)>) = 1`. -/

example : totalDominationNumber (pathGraph 3) = 2 := by
  rw [totalDominationNumber_pathGraph (by norm_num)]; decide
example : totalDominationNumber (pathGraph 4) = 2 := by
  rw [totalDominationNumber_pathGraph (by norm_num)]; decide
example : totalDominationNumber (pathGraph 5) = 3 := by
  rw [totalDominationNumber_pathGraph (by norm_num)]; decide
example : totalDominationNumber (pathGraph 6) = 4 := by
  rw [totalDominationNumber_pathGraph (by norm_num)]; decide
example : numCompDegTwo (pathGraph 3) = 1 := numCompDegTwo_pathGraph (by norm_num)
