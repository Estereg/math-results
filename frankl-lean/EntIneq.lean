/-
Binary-entropy inequalities (natural logarithm).  `bin` is `FranklG.bin`, the single
binary-entropy definition of the package; this file proves its basic facts (`bin_zero`, `bin_one`,
`bin_nonneg`) and two things:

1. The concavity of `G a = bin (exp (-a)) / exp (-a)` on `(0, ∞)` (`G_concave`, `G_eq`).  This is
   the part used by the current main chain: `FranklJ` combines it with an arbitrary one-variable
   inequality, and `FranklK` feeds it Boppana's inequality with the golden-ratio constant
   (`Sharp1.one_var_sharp`), giving the union-closed constant `(3 - √5)/2`.
2. An elementary, self-contained two-variable inequality with the weaker constant `25/34`:
   for `x, y ∈ [0,1]`,  `(25/34) * (x * bin y + y * bin x) ≤ bin (x * y)`  (`two_var`).  It gives
   the older union-closed constant `8/25` of `FranklI` and is kept as an independent check; the
   main theorems of `FranklK` do not depend on `one_var` or `two_var`.

Proof outline for the `25/34` inequality.
* one variable: `(25/17) * x * bin x ≤ bin (x^2)` on `(0,1)`, from elementary bounds on `log`;
* `G a = bin (exp (-a)) / exp (-a)` is concave on `(0, ∞)` (its derivative
  `-log (1 - exp (-a)) / exp (-a)` is antitone);
* midpoint concavity at `a = -log x`, `b = -log y`, combined with the one-variable bound at
  `s = sqrt (x * y)`.
-/
import FranklG
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace EntIneq

open FranklG (bin)

theorem bin_zero : bin 0 = 0 := by simp [bin, FranklG.eta]

theorem bin_one : bin 1 = 0 := by simp [bin, FranklG.eta]

theorem bin_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ bin p :=
  add_nonneg (FranklG.eta_nonneg h0 h1) (FranklG.eta_nonneg (by linarith) (by linarith))

/-! ### Elementary bounds on the logarithm -/

theorem cubic_le_neg_log_one_sub (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    x + x ^ 2 / 2 + x ^ 3 / 3 ≤ -Real.log (1 - x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := x)
    (by rw [abs_lt]; constructor <;> linarith)
  have h3 := sum_le_hasSum (Finset.range 3) (fun i _ => by positivity) h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h3
  norm_num at h3
  linarith

theorem one_add_mul_log_le (x : ℝ) (h0 : 0 ≤ x) :
    (1 + x) * Real.log (1 + x) ≤ x + x ^ 2 / 2 := by
  have hd : ∀ y : ℝ, 0 < 1 + y →
      HasDerivAt (fun x : ℝ => x + x ^ 2 / 2 - (1 + x) * Real.log (1 + x))
        (y - Real.log (1 + y)) y := by
    intro y hy
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 y := by
      simpa using (hasDerivAt_id y).const_add 1
    have h3 := h1.mul (h1.log hy.ne')
    have h4 : HasDerivAt (fun x : ℝ => x + x ^ 2 / 2) (1 + y) y := by
      have := (hasDerivAt_id y).add (((hasDerivAt_id y).pow 2).div_const 2)
      convert this using 1
      · ext z; simp
      · simp
    convert h4.sub h3 using 1
    field_simp
    ring
  have hmono : MonotoneOn (fun x : ℝ => x + x ^ 2 / 2 - (1 + x) * Real.log (1 + x))
      (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro y hy
      exact (hd y (by have : (0 : ℝ) ≤ y := hy; linarith)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact (hd y (by have : (0 : ℝ) < y := hy; linarith)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : (0 : ℝ) < y := hy
      rw [(hd y (by linarith)).deriv]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + y by linarith)
      linarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h0) h0
  simp at this
  linarith

/-! ### Step 1: one variable -/

theorem one_var (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    25 / 17 * (x * bin x) ≤ bin (x ^ 2) := by
  have ha : 1 - x ≤ -Real.log x := by
    have := Real.log_le_sub_one_of_pos h0
    linarith
  have hb := cubic_le_neg_log_one_sub x h0.le h1
  have hc := one_add_mul_log_le x h0.le
  have hl1 : Real.log (x ^ 2) = 2 * Real.log x := by
    rw [Real.log_pow]; norm_num
  have hl2 : Real.log (1 - x ^ 2) = Real.log (1 - x) + Real.log (1 + x) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    congr 1; ring
  unfold bin FranklG.eta
  rw [hl1, hl2]
  have t1 : 0 ≤ (9 / 17 * x ^ 2) * (-Real.log x - (1 - x)) :=
    mul_nonneg (by positivity) (by linarith)
  have t2 : 0 ≤ ((1 - x) * (1 - 8 / 17 * x)) *
      (-Real.log (1 - x) - (x + x ^ 2 / 2 + x ^ 3 / 3)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have t3 : 0 ≤ (1 - x) * (x + x ^ 2 / 2 - (1 + x) * Real.log (1 + x)) :=
    mul_nonneg (by linarith) (by linarith)
  have t4 : 0 ≤ x ^ 2 * (1 - x) * (1 - x) * (3 + 8 * x) / 51 := by
    have : 0 ≤ 1 - x := by linarith
    positivity
  linarith

/-! ### Step 2: concavity of `G a = bin (exp (-a)) / exp (-a)` -/

/-- `G a = bin (exp (-a)) / exp (-a)`, written out. -/
noncomputable def G (a : ℝ) : ℝ := a - (Real.exp a - 1) * Real.log (1 - Real.exp (-a))

theorem G_hasDerivAt (a : ℝ) (ha : 0 < a) :
    HasDerivAt G (-(Real.exp a * Real.log (1 - Real.exp (-a)))) a := by
  have he : Real.exp (-a) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hEe : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add]; simp
  have h1 : HasDerivAt (fun a : ℝ => Real.exp a - 1) (Real.exp a) a :=
    (Real.hasDerivAt_exp a).sub_const 1
  have h2 : HasDerivAt (fun a : ℝ => Real.exp (-a)) (Real.exp (-a) * -1) a :=
    (hasDerivAt_neg a).exp
  have h3 : HasDerivAt (fun a : ℝ => 1 - Real.exp (-a)) (-(Real.exp (-a) * -1)) a :=
    h2.const_sub 1
  have h4 := h3.log (by linarith : (1 : ℝ) - Real.exp (-a) ≠ 0)
  have h5 := (hasDerivAt_id a).sub (h1.mul h4)
  have key : (Real.exp a - 1) * (-(Real.exp (-a) * -1) / (1 - Real.exp (-a))) = 1 := by
    rw [mul_div_assoc', div_eq_one_iff_eq (by linarith)]
    linear_combination hEe
  convert h5 using 1
  · rfl
  · linear_combination key

theorem slope_mono (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    s⁻¹ * (-Real.log (1 - s)) ≤ t⁻¹ * (-Real.log (1 - t)) := by
  have htpos : 0 < t := lt_of_lt_of_le hs hst
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 - t) ∈ Set.Ioi (0 : ℝ) from by simp; linarith)
    (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) from by simp)
    (show (0 : ℝ) ≤ s / t from by positivity)
    (show (0 : ℝ) ≤ 1 - s / t from by rw [sub_nonneg, div_le_one htpos]; exact hst)
    (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at hc
  have e : s / t * (1 - t) + (1 - s / t) = 1 - s := by field_simp; ring
  rw [e] at hc
  rw [inv_mul_le_iff₀ hs]
  have : s * (t⁻¹ * -Real.log (1 - t)) = -(s / t * Real.log (1 - t)) := by
    rw [div_eq_mul_inv]; ring
  rw [this]
  linarith

theorem G_concave : ConcaveOn ℝ (Set.Ioi 0) G := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
  · intro a ha
    exact (G_hasDerivAt a ha).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioi] at ha
    exact (G_hasDerivAt a ha).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro a ha b hb hab
    have ha' : (0 : ℝ) < a := ha
    have hb' : (0 : ℝ) < b := hb
    rw [(G_hasDerivAt a ha').deriv, (G_hasDerivAt b hb').deriv]
    have h := slope_mono (Real.exp (-b)) (Real.exp (-a)) (Real.exp_pos _)
      (Real.exp_le_exp.mpr (by linarith)) (by rw [Real.exp_lt_one_iff]; linarith)
    have ea : (Real.exp (-a))⁻¹ = Real.exp a := by rw [Real.exp_neg, inv_inv]
    have eb : (Real.exp (-b))⁻¹ = Real.exp b := by rw [Real.exp_neg, inv_inv]
    rw [ea, eb] at h
    linarith

theorem G_eq (x : ℝ) (h0 : 0 < x) (_h1 : x < 1) : G (-Real.log x) = bin x / x := by
  unfold G bin FranklG.eta
  rw [neg_neg, Real.exp_log h0, Real.exp_neg, Real.exp_log h0]
  field_simp
  ring

/-! ### Step 3: two variables -/

theorem two_var_interior (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    25 / 34 * (x * bin y + y * bin x) ≤ bin (x * y) := by
  have ha : 0 < -Real.log x := by linarith [Real.log_neg hx0 hx1]
  have hb : 0 < -Real.log y := by linarith [Real.log_neg hy0 hy1]
  set m : ℝ := (-Real.log x + -Real.log y) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  set s : ℝ := Real.exp (-m) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s < 1 := by rw [hs, Real.exp_lt_one_iff]; linarith
  have hs2 : s ^ 2 = x * y := by
    have e : -m + -m = Real.log x + Real.log y := by rw [hm]; ring
    rw [hs, sq, ← Real.exp_add, e, Real.exp_add, Real.exp_log hx0, Real.exp_log hy0]
  have hGm : G m = bin s / s := by
    have := G_eq s hs0 hs1
    rw [hs, Real.log_exp, neg_neg] at this
    rw [this]
  have hmid := G_concave.2 (show -Real.log x ∈ Set.Ioi (0 : ℝ) from ha)
    (show -Real.log y ∈ Set.Ioi (0 : ℝ) from hb)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have em : 1 / 2 * -Real.log x + 1 / 2 * -Real.log y = m := by rw [hm]; ring
  rw [em, G_eq x hx0 hx1, G_eq y hy0 hy1, hGm] at hmid
  have h1 := one_var s hs0 hs1
  rw [hs2] at h1
  have e1 : x * bin y + y * bin x = (x * y) * (bin x / x + bin y / y) := by
    field_simp; ring
  have e2 : (x * y) * (bin s / s) = s * bin s := by
    rw [← hs2]; field_simp
  have h2 := mul_le_mul_of_nonneg_left hmid (mul_pos hx0 hy0).le
  rw [e2] at h2
  rw [e1]
  nlinarith [h2, h1]

/-- The two-variable entropy inequality with constant `K = 25/34`. -/
theorem two_var (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    25 / 34 * (x * bin y + y * bin x) ≤ bin (x * y) := by
  rcases hx0.eq_or_lt with rfl | hx0'
  · simp [bin_zero]
  rcases hy0.eq_or_lt with rfl | hy0'
  · simp [bin_zero]
  rcases hx1.eq_or_lt with rfl | hx1'
  · have := bin_nonneg y hy0 hy1
    simp only [bin_one, mul_zero, add_zero, one_mul]
    linarith
  rcases hy1.eq_or_lt with rfl | hy1'
  · have := bin_nonneg x hx0 hx1
    simp only [bin_one, mul_zero, zero_add, one_mul, mul_one]
    linarith
  exact two_var_interior x y hx0' hx1' hy0' hy1'

end EntIneq

#print axioms EntIneq.two_var
