import Liu.Lemma11Measure
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Coercivity of Liu's quadratic form, strict positivity, and its zero set

This file proves the main theorem of `liu-psd-hypothesis/paper/liu-psd.tex` (Theorem A; `REPORT.md`,
Theorem 1) for finite signed Borel measures `μ` on `[0,1]`.  In the variable `x` of the paper,
with `I(x,y) = xy(1 + x̄ȳ)` and `M_k = ∫ x^k dμ`:

* (coercivity) if `M_1 = M_2 = 0`, then
  `-∫∫ h(I(x,y)) dμ(x) dμ(y) ≥ (49/100) Σ_{k≥3} M_k² / (k(k-1))` (`coercivity`);
* (strict positivity) if moreover `M_0 = 0` and `μ ≠ 0`, the left side is `> 0`
  (`strictPositivity`);
* (zero set) if `M_1 = M_2 = 0`, the left side is `0` exactly when `μ = M_0 δ_0` (`zeroSet`).

A signed measure is a pair `(νp, νm)` of finite Borel measures, `μ = νp - νm`, as in
`Liu.Measure`; `μ ≠ 0` is `νp ≠ νm`, and `μ = c δ_0` is `νp + c⁻ δ_0 = νm + c⁺ δ_0`.

The proof works in Liu's coordinate `s = 1 - x` (`negFormM`, `momM` of `Liu.Measure`) and
transports to `x` through the reflection `refl`.  The constant comes from `inf_form_coercive`.
The zero set uses the Weierstrass theorem: a signed measure all of whose moments `M_k`, `k ≥ 1`,
vanish integrates every continuous `g` to `M_0 g(x = 0)`.

Also: the strict form of Lemma 11 at `l = 1` (`lemma11_l1_measure_strict`), and the finitely
supported cases derived from the measure statements (`negForm_coercive`, `negForm_pos`).
-/

namespace Liu
open Real Finset MeasureTheory Filter Topology

noncomputable section

/-! ### Coercivity in Liu's coordinate `s` -/

/-- `Σ_{k≥3} M_k²/(k(k-1))`, with `M_k = ∫ x^k dμ`, `x = 1 - s` -/
def coerNormM (μp μm : Measure I01) : ℝ :=
  ∑' k : ℕ, momM μp μm (k + 3) ^ 2 / (((k : ℝ) + 3) * ((k : ℝ) + 2))

variable {μp μm : Measure I01} [IsFiniteMeasure μp] [IsFiniteMeasure μm]

omit [IsFiniteMeasure μp] [IsFiniteMeasure μm] in
lemma coerNormM_term (k : ℕ) :
    Dz k * momM μp μm (k + 3) ^ 2 = momM μp μm (k + 3) ^ 2 / (((k : ℝ) + 3) * ((k : ℝ) + 2)) := by
  unfold Dz; rw [one_div, inv_mul_eq_div]; congr 1; ring

lemma summable_coerNormM :
    Summable fun k : ℕ => momM μp μm (k + 3) ^ 2 / (((k : ℝ) + 3) * ((k : ℝ) + 2)) :=
  (summable_Dz_sq (fun m => momM μp μm (m + 3)) (tv μp μm) (fun _ => abs_momM_le _)).congr
    coerNormM_term

omit [IsFiniteMeasure μp] [IsFiniteMeasure μm] in
lemma coerNormM_nonneg : 0 ≤ coerNormM μp μm := tsum_nonneg fun k => by positivity

/-- **Theorem A, coercivity** (Liu's coordinate): `M_1 = M_2 = 0` implies
`-∫∫ h(Π_{s,t}(0,0)) dμ dμ ≥ (49/100) Σ_{k≥3} M_k²/(k(k-1))` -/
theorem negFormM_coercive (h1 : momM μp μm 1 = 0) (h2 : momM μp μm 2 = 0) :
    49 / 100 * coerNormM μp μm ≤ negFormM μp μm := by
  have hf' : sint μp μm (fun s => f (X s)) = 0 := by rw [sint_fX, h1, h2]; ring
  have hN : coerNormM μp μm = ∑' m, Dz m * momM μp μm (m + 3) ^ 2 :=
    tsum_congr fun k => (coerNormM_term k).symm
  rw [negFormM_split h1 hf', phi_partM h1 h2, hN]
  have hg := gram_geM (μp := μp) (μm := μm)
  rw [R_shiftM (momM μp μm) (tv μp μm) abs_momM_le h2] at hg
  have hinf := inf_form_coercive (fun m => momM μp μm (m + 3)) (tv μp μm) (fun m => abs_momM_le _)
  linarith

/-! ### Signed measures with vanishing moments: Weierstrass -/

/-- the point `s = 1`, i.e. `x = 0` -/
def sOne : I01 := ⟨1, zero_le_one, le_rfl⟩

lemma X_sOne : X sOne = 0 := by simp [X, sOne]

lemma sint_sub {g k : I01 → ℝ} (hg : Continuous g) (hk : Continuous k) :
    sint μp μm (fun s => g s - k s) = sint μp μm g - sint μp μm k := by
  unfold sint
  rw [integral_sub (integrable_of_continuous hg) (integrable_of_continuous hk),
    integral_sub (integrable_of_continuous hg) (integrable_of_continuous hk)]
  ring

/-- if `M_k = 0` for all `k ≥ 1`, a polynomial `p(s)` integrates to `M_0 p(1)` -/
lemma sint_poly (hk : ∀ k, 1 ≤ k → momM μp μm k = 0) (p : Polynomial ℝ) :
    sint μp μm (fun s => p.eval (s : ℝ)) = momM μp μm 0 * p.eval 1 := by
  set q := p.comp (Polynomial.C 1 - Polynomial.X) with hq
  have e : ∀ s : I01, p.eval (s : ℝ) = ∑ k ∈ range (q.natDegree + 1), q.coeff k * X s ^ k := by
    intro s
    rw [← Polynomial.eval_eq_sum_range]
    simp [hq, X]
  rw [sint_congr e, sint_sum _ (fun k s => q.coeff k * X s ^ k) (fun k => by fun_prop)]
  have hterm : ∀ k ∈ range (q.natDegree + 1),
      sint μp μm (fun s => q.coeff k * X s ^ k) = q.coeff k * momM μp μm k :=
    fun k _ => sint_const_mul _ (fun s => X s ^ k)
  rw [sum_congr rfl hterm, sum_range_succ',
    sum_eq_zero fun k _ => by rw [hk (k + 1) (by omega), mul_zero], zero_add,
    Polynomial.coeff_zero_eq_eval_zero]
  simp [hq, mul_comm]

/-- **Weierstrass**: if `M_k = 0` for all `k ≥ 1`, then `∫ g dμ = M_0 g(x = 0)` for every
continuous `g` -/
lemma sint_eq_of_moments (hk : ∀ k, 1 ≤ k → momM μp μm k = 0) {g : I01 → ℝ} (hg : Continuous g) :
    sint μp μm g = momM μp μm 0 * g sOne := by
  set c := momM μp μm 0
  let L : C(I01, ℝ) →+ ℝ := AddMonoidHom.mk' (fun g => sint μp μm g - c * g sOne) (by
    intro a b
    change sint μp μm (fun s => a s + b s) - c * (a sOne + b sOne) =
      (sint μp μm a - c * a sOne) + (sint μp μm b - c * b sOne)
    rw [sint_add a.continuous b.continuous]; ring)
  have hL : Continuous L := by
    refine AddMonoidHomClass.continuous_of_bound L (tv μp μm + |c|) fun g => ?_
    have h1 : |sint μp μm g| ≤ ‖g‖ * tv μp μm := abs_sint_le fun s => by
      rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm s
    have h2 : |g sOne| ≤ ‖g‖ := by rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm sOne
    change ‖sint μp μm g - c * g sOne‖ ≤ _
    rw [Real.norm_eq_abs]
    calc |sint μp μm g - c * g sOne| ≤ |sint μp μm g| + |c| * |g sOne| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ‖g‖ * tv μp μm + |c| * ‖g‖ := by gcongr
      _ = (tv μp μm + |c|) * ‖g‖ := by ring
  have hclosed : IsClosed {g : C(I01, ℝ) | L g = 0} := isClosed_eq hL continuous_const
  have hpoly : (polynomialFunctions I01 : Set C(I01, ℝ)) ⊆ {g | L g = 0} := by
    rw [polynomialFunctions_coe]
    rintro _ ⟨p, rfl⟩
    change sint μp μm (fun s => p.eval (s : ℝ)) - c * p.eval ((sOne : I01) : ℝ) = 0
    rw [sint_poly hk p]
    exact sub_self _
  have hmem := continuousMap_mem_polynomialFunctions_closure 0 1 ⟨g, hg⟩
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe] at hmem
  have h0 : L ⟨g, hg⟩ = 0 := closure_minimal hpoly hclosed hmem
  change sint μp μm g - c * g sOne = 0 at h0
  linarith

/-! ### Zero set and strict positivity in Liu's coordinate -/

lemma integral_add_smul_dirac (μ : Measure I01) [IsFiniteMeasure μ] (a : ℝ) {g : I01 → ℝ}
    (hg : Continuous g) :
    ∫ s, g s ∂(μ + a.toNNReal • Measure.dirac sOne) = ∫ s, g s ∂μ + max a 0 * g sOne := by
  rw [integral_add_measure (integrable_of_continuous (μ := μ) hg)
      (integrable_of_continuous (μ := a.toNNReal • Measure.dirac sOne) hg),
    integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, Real.coe_toNNReal',
    smul_eq_mul]

lemma max_sub_max_neg (c : ℝ) : max c 0 - max (-c) 0 = c := by
  rcases le_total 0 c with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- **zero set** (Liu's coordinate): when `M_1 = M_2 = 0`, the form vanishes exactly at
`μ = M_0 δ_{s=1}`, i.e. `μp + M_0⁻ δ_{s=1} = μm + M_0⁺ δ_{s=1}` -/
theorem negFormM_eq_zero_iff (h1 : momM μp μm 1 = 0) (h2 : momM μp μm 2 = 0) :
    negFormM μp μm = 0 ↔
      μp + (-momM μp μm 0).toNNReal • Measure.dirac sOne =
        μm + (momM μp μm 0).toNNReal • Measure.dirac sOne := by
  constructor
  · intro h0
    have hc := negFormM_coercive h1 h2
    rw [h0] at hc
    have hN : coerNormM μp μm = 0 := le_antisymm (by linarith) coerNormM_nonneg
    have h3 : ∀ k, momM μp μm (k + 3) = 0 := by
      intro k
      have hle := (summable_coerNormM (μp := μp) (μm := μm)).le_tsum k (fun j _ => by positivity)
      have hle' : momM μp μm (k + 3) ^ 2 / (((k : ℝ) + 3) * ((k : ℝ) + 2)) ≤ 0 := by
        unfold coerNormM at hN; linarith
      have hpos : (0 : ℝ) < ((k : ℝ) + 3) * ((k : ℝ) + 2) := by positivity
      rw [div_le_iff₀ hpos, zero_mul] at hle'
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hle' (sq_nonneg _))
    have hk : ∀ k, 1 ≤ k → momM μp μm k = 0 := by
      intro k hk1
      rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
      · exact h1
      · exact h2
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
        exact h3 j
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro F
    rw [integral_add_smul_dirac μp _ F.continuous, integral_add_smul_dirac μm _ F.continuous]
    have hF := sint_eq_of_moments hk F.continuous
    unfold sint at hF
    have := max_sub_max_neg (momM μp μm 0)
    linear_combination hF - F sOne * this
  · intro hμ
    have key : ∀ g : I01 → ℝ, Continuous g → sint μp μm g = momM μp μm 0 * g sOne := by
      intro g hg
      have e := congrArg (fun ν => ∫ s, g s ∂ν) hμ
      rw [integral_add_smul_dirac μp _ hg, integral_add_smul_dirac μm _ hg] at e
      unfold sint
      have := max_sub_max_neg (momM μp μm 0)
      linear_combination e + g sOne * this
    have hin : ∀ s : I01, sint μp μm (fun t => h (Pi00 s t)) = 0 := fun s => by
      rw [key _ (by unfold Pi00; fun_prop)]
      simp [Pi00, f, h, sOne]
    unfold negFormM
    rw [sint_congr hin]
    simp [sint]

/-- **strict positivity** (Liu's coordinate): `M_0 = M_1 = M_2 = 0` and `μ ≠ 0` imply
`-∫∫ h(Π_{s,t}(0,0)) dμ dμ > 0` -/
theorem negFormM_pos (h0 : momM μp μm 0 = 0) (h1 : momM μp μm 1 = 0) (h2 : momM μp μm 2 = 0)
    (hne : μp ≠ μm) : 0 < negFormM μp μm := by
  have hnn : 0 ≤ negFormM μp μm :=
    (mul_nonneg (by norm_num) coerNormM_nonneg).trans (negFormM_coercive h1 h2)
  refine lt_of_le_of_ne hnn fun h => hne ?_
  have := (negFormM_eq_zero_iff h1 h2).1 h.symm
  rwa [h0, neg_zero, Real.toNNReal_zero, zero_smul, add_zero, add_zero] at this

/-! ### Lemma 11 at `l = 1`, strict -/

/-- **Lemma 11 of Liu at `l = 1`, strict concavity**: for finite Borel measures `P ≠ Q` on `[0,1]`
with equal mass, equal `∫ s` and equal `∫ f(s̄)`, and `0 < u < 1`,
`(1-u) Φ(P) + u Φ(Q) < Φ((1-u)P + uQ)` -/
theorem lemma11_l1_measure_strict {P Q : Measure I01} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hm : ∫ _, (1 : ℝ) ∂P = ∫ _, (1 : ℝ) ∂Q) (hs : ∫ s, (s : ℝ) ∂P = ∫ s, (s : ℝ) ∂Q)
    (hf : ∫ s, f (1 - (s : ℝ)) ∂P = ∫ s, f (1 - (s : ℝ)) ∂Q) (hne : P ≠ Q) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) : (1 - u) * PhiM P + u * PhiM Q < PhiM (segM P Q u) := by
  have hT : IsTangentM Q P := ⟨by unfold sint; linarith, by unfold sint; linarith,
    by unfold sint; linarith⟩
  obtain ⟨m1, m2⟩ := moments_of_tangent hT
  have m0 : momM Q P 0 = 0 := by
    have : momM Q P 0 = sint Q P (fun _ => 1) := by unfold momM; simp
    rw [this]; exact hT.1
  have hpos := negFormM_pos m0 m1 m2 (Ne.symm hne)
  have hseg := PhiM_segment (P := P) (Q := Q) hu0.le hu1.le
  have : 0 < u * (1 - u) * negFormM Q P := mul_pos (mul_pos hu0 (by linarith)) hpos
  linarith

/-! ### The paper's coordinate `x` -/

/-- the reflection `s ↦ 1 - s` of `[0,1]`, which carries Liu's `s` to the paper's `x` -/
def refl (x : I01) : I01 := ⟨1 - (x : ℝ), by linarith [x.2.2], by linarith [x.2.1]⟩

lemma continuous_refl : Continuous refl :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

lemma refl_refl (x : I01) : refl (refl x) = x := Subtype.ext (by simp [refl])

/-- the point `x = 0` -/
def xZero : I01 := ⟨0, le_rfl, zero_le_one⟩

lemma refl_xZero : refl xZero = sOne := Subtype.ext (by simp [refl, xZero, sOne])

/-- `-∫∫ h(I(x,y)) dμ(x) dμ(y)` for `μ = νp - νm` -/
def negFormX (νp νm : Measure I01) : ℝ :=
  -sint νp νm (fun x => sint νp νm (fun y => h (Ixy x y)))

/-- `M_k = ∫ x^k dμ` -/
def momX (νp νm : Measure I01) (k : ℕ) : ℝ := sint νp νm (fun x => (x : ℝ) ^ k)

/-- `Σ_{k≥3} M_k²/(k(k-1))` -/
def coerNormX (νp νm : Measure I01) : ℝ :=
  ∑' k : ℕ, momX νp νm (k + 3) ^ 2 / (((k : ℝ) + 3) * ((k : ℝ) + 2))

variable {νp νm : Measure I01} [IsFiniteMeasure νp] [IsFiniteMeasure νm]

omit [IsFiniteMeasure νp] [IsFiniteMeasure νm] in
lemma sint_map {g : I01 → ℝ} (hg : Continuous g) :
    sint (νp.map refl) (νm.map refl) g = sint νp νm (fun x => g (refl x)) := by
  unfold sint
  rw [integral_map continuous_refl.aemeasurable hg.aestronglyMeasurable,
    integral_map continuous_refl.aemeasurable hg.aestronglyMeasurable]

lemma negFormM_map : negFormM (νp.map refl) (νm.map refl) = negFormX νp νm := by
  unfold negFormM negFormX
  rw [sint_map (continuous_sint (by unfold Function.uncurry Pi00; fun_prop))]
  congr 1
  refine sint_congr fun x => ?_
  rw [sint_map (by unfold Pi00; fun_prop)]
  refine sint_congr fun y => ?_
  rw [Pi00_eq]
  simp [refl]

omit [IsFiniteMeasure νp] [IsFiniteMeasure νm] in
lemma momM_map (k : ℕ) : momM (νp.map refl) (νm.map refl) k = momX νp νm k := by
  unfold momM momX
  rw [sint_map (by fun_prop)]
  exact sint_congr fun x => by simp [X, refl]

omit [IsFiniteMeasure νp] [IsFiniteMeasure νm] in
lemma coerNormM_map : coerNormM (νp.map refl) (νm.map refl) = coerNormX νp νm := by
  unfold coerNormM coerNormX
  simp_rw [momM_map]

lemma map_refl_refl (ν : Measure I01) : (ν.map refl).map refl = ν := by
  rw [Measure.map_map continuous_refl.measurable continuous_refl.measurable,
    show refl ∘ refl = id from funext refl_refl, Measure.map_id]

lemma map_refl_inj {ν ν' : Measure I01} : ν.map refl = ν'.map refl ↔ ν = ν' :=
  ⟨fun h => by rw [← map_refl_refl ν, h, map_refl_refl], fun h => h ▸ rfl⟩

lemma map_add_smul_dirac (ν : Measure I01) (a : NNReal) :
    (ν + a • Measure.dirac xZero).map refl = ν.map refl + a • Measure.dirac sOne := by
  rw [Measure.map_add _ _ continuous_refl.measurable, Measure.map_smul,
    Measure.map_dirac' continuous_refl.measurable, refl_xZero]
  all_goals exact continuous_refl.aemeasurable

/-! ### The theorem of the paper, in the coordinate `x` -/

/-- **Theorem A (coercivity)** of `liu-psd-hypothesis/paper/liu-psd.tex` (`REPORT.md`, Theorem 1): for every
finite signed Borel measure `μ = νp - νm` on `[0,1]` with `M_1 = M_2 = 0`,
`-∫∫ h(I(x,y)) dμ(x) dμ(y) ≥ (49/100) Σ_{k≥3} M_k²/(k(k-1))`. -/
def Coercivity : Prop :=
  ∀ (νp νm : Measure I01) [IsFiniteMeasure νp] [IsFiniteMeasure νm],
    momX νp νm 1 = 0 → momX νp νm 2 = 0 → 49 / 100 * coerNormX νp νm ≤ negFormX νp νm

/-- **Theorem A (strict positivity)**: if moreover `M_0 = 0` and `μ ≠ 0`, the form is `> 0`. -/
def StrictPositivity : Prop :=
  ∀ (νp νm : Measure I01) [IsFiniteMeasure νp] [IsFiniteMeasure νm],
    momX νp νm 0 = 0 → momX νp νm 1 = 0 → momX νp νm 2 = 0 → νp ≠ νm → 0 < negFormX νp νm

/-- **Zero set**: with `M_1 = M_2 = 0`, the form vanishes exactly when `μ = M_0 δ_0`. -/
def ZeroSet : Prop :=
  ∀ (νp νm : Measure I01) [IsFiniteMeasure νp] [IsFiniteMeasure νm],
    momX νp νm 1 = 0 → momX νp νm 2 = 0 →
      (negFormX νp νm = 0 ↔
        νp + (-momX νp νm 0).toNNReal • Measure.dirac xZero =
          νm + (momX νp νm 0).toNNReal • Measure.dirac xZero)

theorem coercivity : Coercivity := by
  intro νp νm _ _ h1 h2
  have := negFormM_coercive (μp := νp.map refl) (μm := νm.map refl)
    (by rw [momM_map]; exact h1) (by rw [momM_map]; exact h2)
  rwa [coerNormM_map, negFormM_map] at this

theorem zeroSet : ZeroSet := by
  intro νp νm _ _ h1 h2
  have := negFormM_eq_zero_iff (μp := νp.map refl) (μm := νm.map refl)
    (by rw [momM_map]; exact h1) (by rw [momM_map]; exact h2)
  rw [negFormM_map, momM_map, ← map_add_smul_dirac, ← map_add_smul_dirac, map_refl_inj] at this
  exact this

theorem strictPositivity : StrictPositivity := by
  intro νp νm _ _ h0 h1 h2 hne
  have := negFormM_pos (μp := νp.map refl) (μm := νm.map refl)
    (by rw [momM_map]; exact h0) (by rw [momM_map]; exact h1) (by rw [momM_map]; exact h2)
    (fun h => hne (map_refl_inj.1 h))
  rwa [negFormM_map] at this

/-- coercivity for a `SignedMeasure`, through its Jordan decomposition -/
theorem coercivity_signed (σ : SignedMeasure I01)
    (h1 : momX σ.toJordanDecomposition.posPart σ.toJordanDecomposition.negPart 1 = 0)
    (h2 : momX σ.toJordanDecomposition.posPart σ.toJordanDecomposition.negPart 2 = 0) :
    49 / 100 * coerNormX σ.toJordanDecomposition.posPart σ.toJordanDecomposition.negPart ≤
      negFormX σ.toJordanDecomposition.posPart σ.toJordanDecomposition.negPart :=
  coercivity _ _ h1 h2

/-- the coercivity series converges, so `coerNormX` is a genuine sum -/
lemma summable_coerNormX :
    Summable fun k : ℕ => momX νp νm (k + 3) ^ 2 / (((k : ℝ) + 3) * ((k : ℝ) + 2)) := by
  have := summable_coerNormM (μp := νp.map refl) (μm := νm.map refl)
  simpa only [momM_map] using this

/-! ### Finitely supported measures, derived from the measure statements -/

variable {ι : Type*} [Fintype ι]

lemma momM_atoms (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (c : ι → ℝ) (k : ℕ) :
    momM (posAtoms s hs c) (posAtoms s hs (-c)) k = ∑ i, c i * (1 - s i) ^ k :=
  sint_atoms s hs c (g := fun t => X t ^ k) (by fun_prop)

/-- **Theorem A for finitely supported `μ = Σ c_i δ_{s_i}`** (Liu's coordinate `s`, `x = 1 - s`) -/
theorem negForm_coercive (s c : ι → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (h1 : ∑ i, c i * (1 - s i) = 0) (h2 : ∑ i, c i * (1 - s i) ^ 2 = 0) :
    49 / 100 * ∑' k : ℕ, (∑ i, c i * (1 - s i) ^ (k + 3)) ^ 2 / (((k : ℝ) + 3) * ((k : ℝ) + 2))
      ≤ negForm s c := by
  have := negFormM_coercive (μp := posAtoms s hs c) (μm := posAtoms s hs (-c))
    (by rw [momM_atoms]; simpa using h1) (by rw [momM_atoms]; exact h2)
  rw [negFormM_atoms] at this
  unfold coerNormM at this
  simpa only [momM_atoms] using this

/-- **strict positivity for finitely supported `μ = Σ c_i δ_{s_i}`**: `μ ≠ 0` means that some
point `t` carries nonzero total weight `Σ_{s_i = t} c_i` (atoms may repeat) -/
theorem negForm_pos [DecidableEq ℝ] (s c : ι → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (h0 : ∑ i, c i = 0) (h1 : ∑ i, c i * (1 - s i) = 0) (h2 : ∑ i, c i * (1 - s i) ^ 2 = 0)
    (hne : ∃ t, ∑ i ∈ univ.filter (fun i => s i = t), c i ≠ 0) : 0 < negForm s c := by
  obtain ⟨t, ht⟩ := hne
  have hne' : posAtoms s hs c ≠ posAtoms s hs (-c) := by
    intro heq
    set P := ∏ j ∈ univ.filter (fun j => s j ≠ t), (t - s j)
    have hP : P ≠ 0 := prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 (by simp at hj; exact Ne.symm hj)
    have hz := sint_atoms s hs c
      (g := fun x : I01 => ∏ j ∈ univ.filter (fun j => s j ≠ t), ((x : ℝ) - s j)) (by fun_prop)
    have h0' : sint (posAtoms s hs c) (posAtoms s hs (-c))
        (fun x : I01 => ∏ j ∈ univ.filter (fun j => s j ≠ t), ((x : ℝ) - s j)) = 0 := by
      unfold sint; rw [heq, sub_self]
    rw [h0'] at hz
    have hsum : ∑ i, c i * ∏ j ∈ univ.filter (fun j => s j ≠ t), (s i - s j) =
        ∑ i ∈ univ.filter (fun i => s i = t), c i * P := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rw [hi]
      · rw [prod_eq_zero (i := i) (by simp [hi]) (sub_self _), mul_zero]
    simp only at hz
    rw [hsum, ← sum_mul] at hz
    exact mul_ne_zero ht hP hz.symm
  have := negFormM_pos (μp := posAtoms s hs c) (μm := posAtoms s hs (-c))
    (by rw [momM_atoms]; simpa using h0) (by rw [momM_atoms]; simpa using h1)
    (by rw [momM_atoms]; exact h2) hne'
  rwa [negFormM_atoms] at this

end

end Liu
