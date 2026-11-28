import Liu.OExpand
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Divergence of Liu's monomial series (paper, Proposition `prop:diverge`)

Paper: "Let `t₀ ≈ -0.5436890` be the real root of `t³ - t² + t + 1`.  For every `ρ > |t₀|`, the
numbers `O_mn ρ^(m+n)` (`m, n ≥ 0`) are unbounded.  In particular the series `Σ O_mn x^m y^n`
diverges at `(x,y) = (ρ,ρ)` for every `ρ ∈ (|t₀|, 1]`."

Here `t₀` is characterized exactly, as a real root of `cubic t = t³ - t² + t + 1` (there is exactly
one, `cubic_root_unique`, and it lies in `(-11/20, -27/50)`, `cubic_root_exists`).  No numerical
value of `t₀` is used.

* `liuO_unbounded`: if `O` is the Taylor array of `Ω` at the origin, `cubic t₀ = 0` and `ρ > |t₀|`,
  then `|O m n| ρ^(m+n)` is unbounded.
* `liuO_not_summable`: under the same hypotheses `Σ_{m,n} O_mn ρ^m ρ^n` is not summable (the double
  series does not converge absolutely; its terms are not even bounded).
* `liuO_diverge_of_gt`: the same for every `ρ > 11/20`, an explicit rational bound.

Proof (real-variable version of the paper's argument).  If `|O_mn| ρ^(m+n) ≤ C`, the diagonal
series `D(t) = Σ_N c_N t^N`, `c_N = Σ_{m+n=N} O_mn`, has radius `≥ ρ' > |t₀|`, so `D` is analytic
on `(-ρ', ρ')`.  It equals `ω(t) = Ω(t,t)` near `0`, and `ω` is analytic on `(t₀, ρ₁)`, so by the
identity theorem `D = ω` on `(t₀, ρ₁)`.  But `D` is differentiable at `t₀`, while the slope of `ω`
at `t₀` contains `u log u / (t - t₀)`, `u = 1 - I(t,t) = (1-t)(t-t₀)Q(t)`, which tends to `-∞`.
-/

namespace Liu
open Real Finset Filter Topology Set

noncomputable section

/-- Liu's diagonal cubic: `I(t,t) - 1 = (t - 1) · cubic t` -/
def cubic (t : ℝ) : ℝ := t ^ 3 - t ^ 2 + t + 1

lemma cubic_sub (a b : ℝ) :
    cubic b - cubic a = (b - a) * (b ^ 2 + a * b + a ^ 2 - a - b + 1) := by
  unfold cubic; ring

lemma cubic_lt {a b : ℝ} (h : a < b) : cubic a < cubic b := by
  have hq : 0 < b ^ 2 + a * b + a ^ 2 - a - b + 1 := by
    nlinarith [sq_nonneg (a + b - 1), sq_nonneg a, sq_nonneg b]
  have := cubic_sub a b
  have := mul_pos (sub_pos.mpr h) hq
  linarith

lemma cubic_root_unique {a b : ℝ} (ha : cubic a = 0) (hb : cubic b = 0) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := cubic_lt h; linarith
  · exact h
  · have := cubic_lt h; linarith

lemma cubic_root_exists : ∃ t₀, cubic t₀ = 0 ∧ -11 / 20 < t₀ ∧ t₀ < -27 / 50 := by
  have hc : ContinuousOn cubic (Icc (-11 / 20) (-27 / 50)) := by
    unfold cubic; fun_prop
  have h0 : (0 : ℝ) ∈ Ioo (cubic (-11 / 20)) (cubic (-27 / 50)) := by
    constructor <;> norm_num [cubic]
  obtain ⟨t, ht, htv⟩ := intermediate_value_Ioo (by norm_num) hc h0
  exact ⟨t, htv, ht.1, ht.2⟩

lemma cubic_root_bounds {t₀ : ℝ} (h : cubic t₀ = 0) : -11 / 20 < t₀ ∧ t₀ < -27 / 50 := by
  obtain ⟨t, ht, h1, h2⟩ := cubic_root_exists
  rw [cubic_root_unique h ht]; exact ⟨h1, h2⟩

/-- `1 - I(t,t)` -/
def uD (t : ℝ) : ℝ := 1 - t * t * (1 + (1 - t) * (1 - t))

lemma uD_eq (t : ℝ) : uD t = (1 - t) * cubic t := by unfold uD cubic; ring

/-- the smooth part of `Ω(t,t)` -/
def BD (t : ℝ) : ℝ := t * t * (1 + (1 - t) * (1 - t)) * log (1 - (t + t - t * t) / 2)

lemma Omega_diag (t : ℝ) : Omega t t = BD t + uD t * log (uD t) := rfl

lemma AD_pos (t : ℝ) : 0 < 1 - (t + t - t * t) / 2 := by nlinarith [sq_nonneg (1 - t)]

lemma analyticAt_BD (t : ℝ) : AnalyticAt ℝ BD t := by
  have h1 : AnalyticAt ℝ (fun t : ℝ => t * t * (1 + (1 - t) * (1 - t))) t := by fun_prop
  have h2 : AnalyticAt ℝ (fun t : ℝ => 1 - (t + t - t * t) / 2) t := by fun_prop
  exact h1.mul (h2.log (AD_pos t))

lemma analyticAt_omega {t : ℝ} (hu : 0 < uD t) : AnalyticAt ℝ (fun t => Omega t t) t := by
  have hfun : (fun t => Omega t t) = fun t => BD t + uD t * log (uD t) := funext Omega_diag
  rw [hfun]
  have hu' : AnalyticAt ℝ uD t := by unfold uD; fun_prop
  exact (analyticAt_BD t).add (hu'.mul (hu'.log hu))

lemma continuous_uD : Continuous uD := by unfold uD; fun_prop

/-- regrouping an unconditional double series by antidiagonals -/
lemma hasSum_antidiag {g : ℕ × ℕ → ℝ} {a : ℝ} (h : HasSum g a) :
    HasSum (fun N => ∑ p ∈ antidiagonal N, g p) a := by
  have h' := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr h
  refine h'.sigma fun N => ?_
  have := hasSum_fintype (fun c : (antidiagonal N) => g c)
  rw [Finset.sum_coe_sort (antidiagonal N) g] at this
  exact this

lemma mem_eball_of_abs_lt {t : ℝ} {s : NNReal} (h : |t| < s) : t ∈ Metric.eball (0 : ℝ) s := by
  simpa using h

/-- **Proposition (divergence).** If `O` is the Taylor array of Liu's integrand at the origin and
`t₀` is the real root of `t³ - t² + t + 1`, then for every `ρ > |t₀|` the numbers
`|O m n| ρ^(m+n)` are unbounded. -/
theorem liuO_unbounded {O : ℕ → ℕ → ℝ} (hO : HasTaylorCoeffs Omega O) {t₀ : ℝ}
    (ht₀ : cubic t₀ = 0) {ρ : ℝ} (hρ : |t₀| < ρ) (C : ℝ) :
    ∃ m n, C < |O m n| * ρ ^ (m + n) := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  obtain ⟨r, hr, H⟩ := hO
  obtain ⟨hb1, hb2⟩ := cubic_root_bounds ht₀
  have ht0neg : t₀ < 0 := by linarith
  have habs : |t₀| = -t₀ := abs_of_neg ht0neg
  have hρpos : 0 < ρ := by linarith
  set ρ' := (-t₀ + ρ) / 2 with hρ'
  have hρ'1 : -t₀ < ρ' := by rw [hρ']; linarith
  have hρ'2 : ρ' < ρ := by rw [hρ']; linarith
  have hρ'pos : 0 < ρ' := by linarith
  clear_value ρ'
  have hC : 0 ≤ C := le_trans (by positivity) (hcon 0 0)
  -- the diagonal coefficients
  set c : ℕ → ℝ := fun N => ∑ p ∈ antidiagonal N, O p.1 p.2 with hcdef
  have hc : ∀ N : ℕ, |c N| * ρ' ^ N ≤ C * (((N : ℝ) + 1) * (ρ' / ρ) ^ N) := by
    intro N
    have hO1 : ∀ p ∈ antidiagonal N, |O p.1 p.2| ≤ C / ρ ^ N := by
      intro p hp
      rw [mem_antidiagonal] at hp
      rw [le_div_iff₀ (pow_pos hρpos N), ← hp]
      exact hcon p.1 p.2
    have h1 : |c N| ≤ ((N : ℝ) + 1) * (C / ρ ^ N) := by
      calc |c N| ≤ ∑ p ∈ antidiagonal N, |O p.1 p.2| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ antidiagonal N, C / ρ ^ N := sum_le_sum hO1
        _ = ((N : ℝ) + 1) * (C / ρ ^ N) := by
          rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; ring
    calc |c N| * ρ' ^ N ≤ ((N : ℝ) + 1) * (C / ρ ^ N) * ρ' ^ N :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C * (((N : ℝ) + 1) * (ρ' / ρ) ^ N) := by rw [div_pow]; field_simp
  -- the diagonal power series and its radius
  set P := FormalMultilinearSeries.ofScalars ℝ c with hP
  set s : NNReal := ⟨ρ', hρ'pos.le⟩ with hs
  have hsr : (s : ℝ) = ρ' := rfl
  have hq0 : 0 ≤ ρ' / ρ := by positivity
  have hq1 : ρ' / ρ < 1 := by rw [div_lt_one hρpos]; exact hρ'2
  have hrad : (s : ENNReal) ≤ P.radius := by
    apply FormalMultilinearSeries.le_radius_of_summable
    have hsum : Summable fun N : ℕ => C * (((N : ℝ) + 1) * (ρ' / ρ) ^ N) := by
      have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
        (show ‖ρ' / ρ‖ < 1 by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)
      have h2 := summable_geometric_of_lt_one hq0 hq1
      refine (h1.add h2).mul_left C |>.congr fun N => ?_
      simp only [pow_one]; ring
    refine Summable.of_nonneg_of_le (fun N => by positivity) (fun N => ?_) hsum
    rw [FormalMultilinearSeries.ofScalars_norm, hsr, Real.norm_eq_abs]
    exact hc N
  have hPpos : 0 < P.radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.mpr (by rw [← NNReal.coe_pos, hsr]; exact hρ'pos)) hrad
  have hAn : AnalyticOnNhd ℝ P.sum (Metric.eball 0 P.radius) :=
    (P.hasFPowerSeriesOnBall hPpos).analyticOnNhd
  have hmemD : ∀ t : ℝ, |t| < ρ' → t ∈ Metric.eball (0 : ℝ) P.radius := fun t ht =>
    Metric.eball_subset_eball hrad (mem_eball_of_abs_lt (by rw [hsr]; exact ht))
  -- `D = ω` near `0`
  have hDeq : ∀ t : ℝ, |t| < r → P.sum t = Omega t t := by
    intro t ht
    have hs2 := hasSum_antidiag (H t t ht ht)
    have e : ∀ N, ∑ p ∈ antidiagonal N, O p.1 p.2 * t ^ p.1 * t ^ p.2 = c N * t ^ N := by
      intro N
      rw [hcdef, sum_mul]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_antidiagonal] at hp
      rw [mul_assoc, ← pow_add, hp]
    simp_rw [e] at hs2
    unfold FormalMultilinearSeries.sum
    simp_rw [hP, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    exact hs2.tsum_eq
  -- the identity theorem on `U = (t₀, ρ₁)`
  set ρ₁ := min (min r ρ') (1 / 4) with hρ₁
  have hρ₁r : ρ₁ ≤ r := le_trans (min_le_left _ _) (min_le_left _ _)
  have hρ₁ρ' : ρ₁ ≤ ρ' := le_trans (min_le_left _ _) (min_le_right _ _)
  have hρ₁q : ρ₁ ≤ 1 / 4 := min_le_right _ _
  have hρ₁pos : 0 < ρ₁ := lt_min (lt_min hr hρ'pos) (by norm_num)
  set U := Ioo t₀ ρ₁ with hU
  have huU : ∀ t ∈ U, 0 < uD t := by
    intro t ht
    rw [uD_eq]
    have := cubic_lt ht.1
    rw [ht₀] at this
    have : 0 < 1 - t := by linarith [ht.2]
    positivity
  have hω : AnalyticOnNhd ℝ (fun t => Omega t t) U := fun t ht => analyticAt_omega (huU t ht)
  have hD : AnalyticOnNhd ℝ P.sum U := fun t ht => hAn t (hmemD t (by
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]))
  have h0U : (0 : ℝ) ∈ U := ⟨ht0neg, hρ₁pos⟩
  have hnear : P.sum =ᶠ[𝓝 0] fun t => Omega t t :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun t ht =>
      hDeq t (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
  have hEq : EqOn P.sum (fun t => Omega t t) U :=
    hD.eqOn_of_preconnected_of_eventuallyEq hω isPreconnected_Ioo h0U hnear
  -- behaviour at `t₀`
  have hDan : AnalyticAt ℝ P.sum t₀ := hAn t₀ (hmemD t₀ (by rw [habs]; linarith))
  have hDdiff := hDan.differentiableAt
  have hBdiff := (analyticAt_BD t₀).differentiableAt
  have hu0 : uD t₀ = 0 := by rw [uD_eq, ht₀, mul_zero]
  have hev : P.sum =ᶠ[𝓝[>] t₀] fun t => Omega t t :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith : t₀ < ρ₁)) fun t ht => hEq ht
  have hωcont : ContinuousAt (fun t => Omega t t) t₀ := by
    have hfun : (fun t => Omega t t) = fun t => BD t + uD t * log (uD t) := funext Omega_diag
    rw [hfun]
    exact hBdiff.continuousAt.add (Real.continuous_mul_log.comp continuous_uD).continuousAt
  have hval : P.sum t₀ = Omega t₀ t₀ :=
    tendsto_nhds_unique ((hDdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
      ((hωcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  have hne : ∀ {t : ℝ}, t ∈ Ioi t₀ → t ∈ ({t₀}ᶜ : Set ℝ) := fun ht => ht.ne'
  have hDs : Tendsto (slope P.sum t₀) (𝓝[>] t₀) (𝓝 (deriv P.sum t₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hDdiff.hasDerivAt).mono_left (nhdsWithin_mono _ fun _ => hne)
  have hBs : Tendsto (slope BD t₀) (𝓝[>] t₀) (𝓝 (deriv BD t₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hBdiff.hasDerivAt).mono_left (nhdsWithin_mono _ fun _ => hne)
  -- the singular part: `u log u / (t - t₀) = (1 - t) Q(t) log u`
  set Q : ℝ → ℝ := fun t => t ^ 2 + (t₀ - 1) * t + (t₀ ^ 2 - t₀ + 1) with hQ
  have hcubQ : ∀ t, cubic t = (t - t₀) * Q t := by
    intro t; have := cubic_sub t₀ t; rw [ht₀, sub_zero] at this; rw [this, hQ]; ring
  have hL : Tendsto (fun t => (1 - t) * Q t * log (uD t)) (𝓝[>] t₀)
      (𝓝 (deriv P.sum t₀ - deriv BD t₀)) := by
    refine (hDs.sub hBs).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev] with t ht hDt
    have htt : t - t₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
    simp only [slope, vsub_eq_sub, smul_eq_mul]
    rw [hDt, hval, Omega_diag, Omega_diag, hu0, zero_mul, add_zero, uD_eq t, hcubQ t]
    field_simp
    ring
  have hQ0 : 0 < (1 - t₀) * Q t₀ := by
    have : 0 < Q t₀ := by rw [hQ]; nlinarith [sq_nonneg t₀]
    have : 0 < 1 - t₀ := by linarith
    positivity
  have hQlim : Tendsto (fun t => (1 - t) * Q t) (𝓝[>] t₀) (𝓝 ((1 - t₀) * Q t₀)) := by
    have : Continuous fun t => (1 - t) * Q t := by rw [hQ]; fun_prop
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun t => log (uD t)) (𝓝[>] t₀)
      (𝓝 ((deriv P.sum t₀ - deriv BD t₀) / ((1 - t₀) * Q t₀))) := by
    refine (hL.div hQlim hQ0.ne').congr' ?_
    have hpos : ∀ᶠ t in 𝓝[>] t₀, (1 - t) * Q t ≠ 0 :=
      hQlim.eventually (eventually_ne_nhds hQ0.ne')
    filter_upwards [hpos] with t ht
    simp only [Pi.div_apply]
    exact mul_div_cancel_left₀ _ ht
  have hbot : Tendsto (fun t => log (uD t)) (𝓝[>] t₀) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := (continuous_uD.continuousAt (x := t₀)).tendsto
      rw [hu0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by linarith : t₀ < ρ₁)] with t ht
      exact huU t ht
  exact not_tendsto_nhds_of_tendsto_atBot hbot _ hlog

/-- **Corollary.** Under the same hypotheses the double series `Σ O_mn ρ^m ρ^n` does not converge
(unconditionally, equivalently absolutely). -/
theorem liuO_not_summable {O : ℕ → ℕ → ℝ} (hO : HasTaylorCoeffs Omega O) {t₀ : ℝ}
    (ht₀ : cubic t₀ = 0) {ρ : ℝ} (hρ : |t₀| < ρ) :
    ¬ Summable (fun p : ℕ × ℕ => O p.1 p.2 * ρ ^ p.1 * ρ ^ p.2) := by
  intro hs
  have hρpos : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) hρ
  obtain ⟨m, n, h⟩ := liuO_unbounded hO ht₀ hρ (∑' p : ℕ × ℕ, |O p.1 p.2 * ρ ^ p.1 * ρ ^ p.2|)
  have hle := hs.abs.le_tsum (m, n) (fun _ _ => abs_nonneg _)
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hρpos, mul_assoc, ← pow_add] at hle
  linarith

/-- **Divergence above an explicit rational bound.** For every `ρ > 11/20` (and `11/20 > |t₀|`),
the numbers `|O m n| ρ^(m+n)` are unbounded and `Σ O_mn ρ^m ρ^n` diverges. -/
theorem liuO_diverge_of_gt {O : ℕ → ℕ → ℝ} (hO : HasTaylorCoeffs Omega O) {ρ : ℝ}
    (hρ : 11 / 20 < ρ) :
    (∀ C : ℝ, ∃ m n, C < |O m n| * ρ ^ (m + n)) ∧
      ¬ Summable (fun p : ℕ × ℕ => O p.1 p.2 * ρ ^ p.1 * ρ ^ p.2) := by
  obtain ⟨t₀, ht₀, h1, h2⟩ := cubic_root_exists
  have : |t₀| < ρ := by rw [abs_of_neg (by linarith)]; linarith
  exact ⟨liuO_unbounded hO ht₀ this, liuO_not_summable hO ht₀ this⟩

end

end Liu
