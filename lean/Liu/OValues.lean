import Liu.TheoremB

/-!
# Spot values of `Ocoef`, against the exact brute-force expansion of Liu's (78)

`liu-psd-hypothesis/verify/exact_checks.py` (block E) expands the integrand of (78) directly and finds
`O₂₂ = 5/2`, `O₃₃ = 211/48`, `O₃₄ = -95/32`, `O₄₄ = 187/32`.  The Lean array `Ocoef` gives the same
values; in `O₂₂` the `log 2` contributions of `Wx` and `Pc` cancel.
-/

namespace Liu
open Real Finset

lemma Ocoef_values :
    Ocoef 2 2 = 5 / 2 ∧ Ocoef 3 3 = 211 / 48 ∧ Ocoef 3 4 = -95 / 32 ∧ Ocoef 4 4 = 187 / 32 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [Ocoef, Wx, Wall, blc, lc, sh, Wfull, tc, Pc, fq, e1, Gc, gw, γs, sum_range_succ,
    Nat.choose] <;>
  norm_num

end Liu
