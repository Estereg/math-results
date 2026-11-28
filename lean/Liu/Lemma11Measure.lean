import Liu.Measure

/-!
# Liu's Lemma 11 at `l = 1`, `p(x) = 1 - x`, for general finite measures

`P ↦ ∫∫ h(Π_{s,t}(0,0)) P(ds) P(dt)` is concave along every segment `(1-u) P + u Q` between finite
Borel measures `P, Q` on `[0,1]` with equal mass, equal `∫ s` (48) and equal `∫ f(s̄)` (49).
For probability measures with `E_P S = E_Q S = c` and `E_P f(S̄) = E_Q f(S̄) = d` this is the
concavity asserted by Lemma 11 on its constraint set.
-/

namespace Liu
open Real Finset MeasureTheory

noncomputable section

/-- Lemma 11's functional `P ↦ ∫∫ h(Π_{s,t}(0,0)) P(ds) P(dt)` -/
def PhiM (P : Measure I01) : ℝ := ∫ s, ∫ t, h (Pi00 s t) ∂P ∂P

/-- the point `(1-u) P + u Q` of the segment from `P` to `Q` -/
def segM (P Q : Measure I01) (u : ℝ) : Measure I01 := (1 - u).toNNReal • P + u.toNNReal • Q

instance (P Q : Measure I01) [IsFiniteMeasure P] [IsFiniteMeasure Q] (u : ℝ) :
    IsFiniteMeasure (segM P Q u) := by
  unfold segM; infer_instance

variable {P Q : Measure I01} [IsFiniteMeasure P] [IsFiniteMeasure Q]

lemma integral_segM {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {g : I01 → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂segM P Q u = (1 - u) * ∫ x, g x ∂P + u * ∫ x, g x ∂Q := by
  unfold segM
  rw [integral_add_measure (integrable_of_continuous hg) (integrable_of_continuous hg),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def,
    Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hu0, smul_eq_mul, smul_eq_mul]

lemma continuous_inner_h (ν : Measure I01) [IsFiniteMeasure ν] :
    Continuous fun s : I01 => ∫ t, h (Pi00 s t) ∂ν := by
  have := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun s t : I01 => h (Pi00 s t)) (by unfold Function.uncurry Pi00; fun_prop) isCompact_univ
  simpa only [Measure.restrict_univ] using this

/-- `B(X, Y) = ∫ (∫ h(Π_{s,t}) Y(dt)) X(ds)` -/
local notation "B" X:max Y:max => ∫ s, ∫ t, h (Pi00 s t) ∂Y ∂X

/-- the segment identity `Φ((1-u)P + uQ) - (1-u)Φ(P) - uΦ(Q) = u(1-u) · (-∫∫ h(Π) d(Q-P) d(Q-P))` -/
lemma PhiM_segment {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    PhiM (segM P Q u) - ((1 - u) * PhiM P + u * PhiM Q) = u * (1 - u) * negFormM Q P := by
  have cP := continuous_inner_h P
  have cQ := continuous_inner_h Q
  have inner : ∀ s : I01, ∫ t, h (Pi00 s t) ∂segM P Q u =
      (1 - u) * ∫ t, h (Pi00 s t) ∂P + u * ∫ t, h (Pi00 s t) ∂Q := fun s =>
    integral_segM hu0 hu1 (by unfold Pi00; fun_prop)
  have outer : PhiM (segM P Q u) = (1 - u) * ((1 - u) * B P P + u * B P Q) +
      u * ((1 - u) * B Q P + u * B Q Q) := by
    unfold PhiM
    simp only [inner]
    rw [integral_segM hu0 hu1 (g := fun s : I01 =>
        (1 - u) * (∫ t, h (Pi00 s t) ∂P) + u * ∫ t, h (Pi00 s t) ∂Q)
        ((continuous_const.mul cP).add (continuous_const.mul cQ)),
      integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
    all_goals first
      | exact integrable_of_continuous (continuous_const.mul cP)
      | exact integrable_of_continuous (continuous_const.mul cQ)
  have hneg : negFormM Q P = -(B Q Q - B Q P - B P Q + B P P) := by
    unfold negFormM sint
    rw [integral_sub (integrable_of_continuous cQ) (integrable_of_continuous cP),
      integral_sub (integrable_of_continuous cQ) (integrable_of_continuous cP)]
    ring
  rw [outer, hneg]
  unfold PhiM
  ring

/-- **Lemma 11 of Liu at `l = 1`, `p(x) = 1 - x`, for finite Borel measures on `[0,1]`**:
if `P` and `Q` have equal mass, equal `∫ s` (48) and equal `∫ f(s̄)` (49), then
`Φ(P) = ∫∫ h(Π) dP dP` is concave along the segment from `P` to `Q`. -/
theorem lemma11_l1_measure (hm : ∫ _, (1 : ℝ) ∂P = ∫ _, (1 : ℝ) ∂Q)
    (h1 : ∫ s, (s : ℝ) ∂P = ∫ s, (s : ℝ) ∂Q)
    (h2 : ∫ s, f (1 - (s : ℝ)) ∂P = ∫ s, f (1 - (s : ℝ)) ∂Q) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - u) * PhiM P + u * PhiM Q ≤ PhiM (segM P Q u) := by
  have hT : IsTangentM Q P := by
    refine ⟨?_, ?_, ?_⟩ <;> unfold sint <;> linarith
  have hN := negFormM_nonneg hT
  have key := PhiM_segment (P := P) (Q := Q) hu0 hu1
  have : 0 ≤ u * (1 - u) * negFormM Q P := mul_nonneg (mul_nonneg hu0 (by linarith)) hN
  linarith

end

end Liu
