/-
The sharp one-variable binary entropy inequality (Boppana's lemma; Alweiss–Huang–Sellke Claim 3):
for `0 < x < 1`,  `φ * (x * bin x) ≤ bin (x^2)`, with `φ = (1 + √5)/2` (natural logarithm).
"Sharp" refers to this one-variable inequality only (equality at `x = 1/φ`); it is not a claim
about the optimal constant for union-closed families.  `bin` is `FranklG.bin`.

Proof outline.  Put `F x = bin (x^2) / x^2 - φ * (bin x / x)`; the claim is `0 ≤ F x`.
* `F' x = -k x / x^3` on `(0,1)`, where `k x = -2 log (1+x) - (2 - φ x) log (1-x)`.
* `k'' x = q x / ((1+x)^2 (1-x)^2)` with the cubic `q x = φ x^3 + 4 x^2 - 3 φ x + 4 - 2 φ`
  (`q = -p` for Boppana's cubic `p`).  `q` is convex on `[0,∞)`, `q 0 > 0`, `q (1/φ) < 0`,
  `q 1 > 0`, so `q` is `+,-` on `[0,1/φ]` (root `r₁`) and `-,+` on `[1/φ,1]` (root `r₂`).
* `k 0 = k' 0 = 0`, `k (1/φ) = 0`, `k' (1/φ) < 0`.  Hence `k ≥ 0` on `[0,1/φ]`
  (convex on `[0,r₁]`, concave on `[r₁,1/φ]`), so `F` is antitone on `(0,1/φ]` and
  `F ≥ F (1/φ) = 0` there.
* On `[1/φ,r₂]`, `k' ≤ k' (1/φ) < 0`, so `k ≤ 0` and `F` is monotone: `F ≥ F (1/φ) = 0`.
* On `[r₂,1]`, `F` is continuous with `F r₂ ≥ 0`, `F 1 = 0`.  At an interior minimiser `m`,
  `k m = 0`; `k` is convex on `[r₂,m]` with `k r₂ ≤ 0`, so `k ≤ 0` there, `F` is monotone on
  `[r₂,m]` and `F m ≥ F r₂ ≥ 0`.
-/
import EntIneq
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

namespace Sharp1

open Set

/-! ### The golden ratio -/

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_sq : phi ^ 2 = phi + 1 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold phi
  linear_combination h / 4

theorem phi_lb : 1.618 < phi := by
  have : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold phi
  linarith

theorem phi_ub : phi < 1.619 := by
  have : Real.sqrt 5 < (2.238 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold phi
  linarith

/-! ### Generic calculus helpers on a closed interval -/

theorem mono_of_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Icc a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx; rw [(hd x (interior_subset hx)).deriv]; exact hn x (interior_subset hx)

theorem anti_of_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hn : ∀ x ∈ Icc a b, f' x ≤ 0) :
    AntitoneOn f (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
  · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx; rw [(hd x (interior_subset hx)).deriv]; exact hn x (interior_subset hx)

/-- A function with nonnegative second derivative on `[a,b]`, nonpositive at both endpoints,
is nonpositive on `[a,b]`. -/
theorem convex_nonpos {f f' f'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (h2 : ∀ x ∈ Icc a b, 0 ≤ f'' x) (ha : f a ≤ 0) (hb : f b ≤ 0) :
    ∀ x ∈ Icc a b, f x ≤ 0 := by
  have hm : MonotoneOn f' (Icc a b) := mono_of_deriv hd2 h2
  have hc : ConvexOn ℝ (Icc a b) f := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc a b)
    · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx y hy hxy
      rw [(hd x (interior_subset hx)).deriv, (hd y (interior_subset hy)).deriv]
      exact hm (interior_subset hx) (interior_subset hy) hxy
  intro x hx
  have := hc.le_on_segment (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    (by rw [segment_eq_Icc hab]; exact hx : x ∈ segment ℝ a b)
  exact this.trans (max_le ha hb)

/-- A function with nonpositive second derivative on `[a,b]`, nonnegative at both endpoints,
is nonnegative on `[a,b]`. -/
theorem concave_nonneg {f f' f'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (h2 : ∀ x ∈ Icc a b, f'' x ≤ 0) (ha : 0 ≤ f a) (hb : 0 ≤ f b) :
    ∀ x ∈ Icc a b, 0 ≤ f x := by
  have hm : AntitoneOn f' (Icc a b) := anti_of_deriv hd2 h2
  have hc : ConcaveOn ℝ (Icc a b) f := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Icc a b)
    · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx y hy hxy
      rw [(hd x (interior_subset hx)).deriv, (hd y (interior_subset hy)).deriv]
      exact hm (interior_subset hx) (interior_subset hy) hxy
  intro x hx
  have := hc.ge_on_segment (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    (by rw [segment_eq_Icc hab]; exact hx : x ∈ segment ℝ a b)
  exact (le_min ha hb).trans this

/-! ### The cubic `q` -/

noncomputable def q (x : ℝ) : ℝ := phi * x ^ 3 + 4 * x ^ 2 - 3 * phi * x + 4 - 2 * phi

/-- Divided difference of `q`. -/
noncomputable def S (a b : ℝ) : ℝ := phi * (a ^ 2 + a * b + b ^ 2) + 4 * (a + b) - 3 * phi

theorem q_diff (a b : ℝ) : q b - q a = (b - a) * S a b := by
  unfold q S; ring

theorem S_mono {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    S a b ≤ S c d := by
  have hp : 0 < phi := by linarith [phi_lb]
  have e : S c d - S a b =
      phi * ((c - a) * (c + a) + c * (d - b) + b * (c - a) + (d - b) * (d + b))
        + 4 * ((c - a) + (d - b)) := by
    unfold S; ring
  have hc : 0 ≤ c := ha.trans hac
  have hd : 0 ≤ d := hb.trans hbd
  have h1 : 0 ≤ (c - a) * (c + a) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ c * (d - b) := mul_nonneg hc (by linarith)
  have h3 : 0 ≤ b * (c - a) := mul_nonneg hb (by linarith)
  have h4 : 0 ≤ (d - b) * (d + b) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ phi * ((c - a) * (c + a) + c * (d - b) + b * (c - a) + (d - b) * (d + b)) :=
    mul_nonneg hp.le (by linarith)
  linarith

theorem q_zero : 0 < q 0 := by
  unfold q; linarith [phi_ub]

theorem q_psi : q (phi - 1) < 0 := by
  have : q (phi - 1) = 11 - 7 * phi := by
    unfold q; linear_combination (phi ^ 2 - 2 * phi + 3) * phi_sq
  rw [this]; linarith [phi_lb]

theorem q_one : 0 < q 1 := by
  unfold q; linarith [phi_ub]

theorem q_continuous : Continuous q := by
  unfold q; fun_prop

theorem psi_pos : 0 < phi - 1 := by linarith [phi_lb]

theorem psi_lt_one : phi - 1 < 1 := by linarith [phi_ub]

theorem q_sign_left {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ phi - 1) (hqr : q r = 0) :
    (∀ x ∈ Icc 0 r, 0 ≤ q x) ∧ (∀ x ∈ Icc r (phi - 1), q x ≤ 0) := by
  have hS : S r (phi - 1) < 0 := by
    by_contra h
    rw [not_lt] at h
    have := mul_nonneg (sub_nonneg.2 hr) h
    have := q_diff r (phi - 1)
    have := q_psi
    linarith
  constructor
  · rintro x ⟨hx0, hxr⟩
    have h1 : S x r ≤ S r (phi - 1) := S_mono hx0 hr0 hxr hr
    have h2 := q_diff x r
    have h3 : (r - x) * S x r ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  · rintro x ⟨hrx, hx⟩
    have h1 : S r x ≤ S r (phi - 1) := S_mono hr0 (hr0.trans hrx) le_rfl hx
    have h2 := q_diff r x
    have h3 : (x - r) * S r x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith

theorem q_sign_right {r : ℝ} (hr : phi - 1 ≤ r) (hqr : q r = 0) :
    (∀ x ∈ Icc (phi - 1) r, q x ≤ 0) ∧ (∀ x, r ≤ x → 0 ≤ q x) := by
  have hψ := psi_pos
  have hS : 0 < S (phi - 1) r := by
    by_contra h
    rw [not_lt] at h
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hr) h
    have := q_diff (phi - 1) r
    have := q_psi
    linarith
  constructor
  · rintro x ⟨hx, hxr⟩
    have h1 : S (phi - 1) r ≤ S x r := S_mono hψ.le (hψ.le.trans hr) hx le_rfl
    have h2 := q_diff x r
    have h3 : 0 ≤ (r - x) * S x r := mul_nonneg (by linarith) (by linarith)
    linarith
  · intro x hrx
    have h1 : S (phi - 1) r ≤ S r x := S_mono hψ.le (hψ.le.trans hr) hr hrx
    have h2 := q_diff r x
    have h3 : 0 ≤ (x - r) * S r x := mul_nonneg (by linarith) (by linarith)
    linarith

/-! ### The function `k` and its first two derivatives -/

noncomputable def k (x : ℝ) : ℝ :=
  -(2 * Real.log (1 + x)) - (2 - phi * x) * Real.log (1 - x)

noncomputable def k1 (x : ℝ) : ℝ :=
  -(2 / (1 + x)) + phi * Real.log (1 - x) + (2 - phi * x) / (1 - x)

noncomputable def k2 (x : ℝ) : ℝ := q x / ((1 + x) ^ 2 * (1 - x) ^ 2)

theorem k_hasDerivAt (x : ℝ) (h0 : -1 < x) (h1 : x < 1) : HasDerivAt k (k1 x) x := by
  have hp : (1 : ℝ) + x ≠ 0 := by linarith
  have hm : (1 : ℝ) - x ≠ 0 := by linarith
  have d1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have d2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have d3 : HasDerivAt (fun x : ℝ => 2 - phi * x) (-phi) x := by
    simpa using ((hasDerivAt_id x).const_mul phi).const_sub 2
  have d := ((d1.log hp).const_mul 2).neg.sub (d3.mul (d2.log hm))
  refine HasDerivAt.congr_deriv (f := k) d ?_
  unfold k1
  field_simp
  ring

theorem k1_hasDerivAt (x : ℝ) (h0 : -1 < x) (h1 : x < 1) : HasDerivAt k1 (k2 x) x := by
  have hp : (1 : ℝ) + x ≠ 0 := by linarith
  have hm : (1 : ℝ) - x ≠ 0 := by linarith
  have d1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have d2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have d3 : HasDerivAt (fun x : ℝ => 2 - phi * x) (-phi) x := by
    simpa using ((hasDerivAt_id x).const_mul phi).const_sub 2
  have d := (((hasDerivAt_const x (2 : ℝ)).div d1 hp).neg.add ((d2.log hm).const_mul phi)).add
    (d3.div d2 hm)
  refine HasDerivAt.congr_deriv (f := k1) d ?_
  unfold k2 q
  field_simp
  ring

theorem k_zero : k 0 = 0 := by simp [k]

theorem k1_zero : k1 0 = 0 := by simp [k1]

theorem psi_sq : (phi - 1) ^ 2 = 1 - (phi - 1) := by linear_combination phi_sq

theorem k_psi : k (phi - 1) = 0 := by
  have hψ := psi_pos
  have e1 : 1 + (phi - 1) = (phi - 1)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; linear_combination phi_sq
  have e3 : 2 - phi * (phi - 1) = 1 := by linear_combination (-1 : ℝ) * phi_sq
  unfold k
  rw [e1, ← psi_sq, e3, Real.log_inv, Real.log_pow]
  push_cast
  ring

theorem k1_psi : k1 (phi - 1) < 0 := by
  have hψ := psi_pos
  have hp : 0 < phi := by linarith [phi_lb]
  have h2 : phi ^ 2 = phi + 1 := phi_sq
  have h3 : phi ^ 3 = 2 * phi + 1 := by linear_combination (phi + 1) * phi_sq
  have h4 : phi ^ 4 = 3 * phi + 2 := by linear_combination (phi ^ 2 + phi + 2) * phi_sq
  have hlog := EntIneq.cubic_le_neg_log_one_sub (2 - phi) (by linarith [phi_ub])
    (by linarith [phi_lb])
  have e : 1 - (2 - phi) = phi - 1 := by ring
  rw [e] at hlog
  have e1 : 2 / (1 + (phi - 1)) = 2 * (phi - 1) := by
    rw [div_eq_iff (by linarith)]; linear_combination (-2 : ℝ) * phi_sq
  have e2 : (2 - phi * (phi - 1)) / (1 - (phi - 1)) = phi + 1 := by
    rw [div_eq_iff (by linarith [phi_ub])]; ring
  unfold k1
  rw [e1, e2, ← psi_sq, Real.log_pow]
  push_cast
  have hc : phi * ((2 - phi) + (2 - phi) ^ 2 / 2 + (2 - phi) ^ 3 / 3) = (22 * phi - 31) / 6 := by
    ring_nf
    linarith
  have hprod : 0 ≤ phi * (-Real.log (phi - 1)
      - ((2 - phi) + (2 - phi) ^ 2 / 2 + (2 - phi) ^ 3 / 3)) :=
    mul_nonneg hp.le (by linarith)
  have hl := phi_lb
  nlinarith

/-! ### `k ≥ 0` on `[0, 1/φ]` -/

theorem k_nonneg_left : ∀ x ∈ Icc 0 (phi - 1), 0 ≤ k x := by
  have hψ := psi_pos
  have hψ1 := psi_lt_one
  obtain ⟨r, ⟨hr0, hr⟩, hqr⟩ := intermediate_value_Icc' hψ.le q_continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (q (phi - 1)) (q 0) from ⟨q_psi.le, q_zero.le⟩)
  obtain ⟨hq1, hq2⟩ := q_sign_left hr0 hr hqr
  have hden : ∀ x : ℝ, 0 ≤ (1 + x) ^ 2 * (1 - x) ^ 2 := fun x => by positivity
  -- on `[0, r]`
  have hk1m : MonotoneOn k1 (Icc 0 r) :=
    mono_of_deriv (fun x hx => k1_hasDerivAt x (by linarith [hx.1]) (by linarith [hx.2]))
      (fun x hx => div_nonneg (hq1 x hx) (hden x))
  have hk1 : ∀ x ∈ Icc 0 r, 0 ≤ k1 x := fun x hx => by
    have := hk1m (left_mem_Icc.2 hr0) hx hx.1
    rwa [k1_zero] at this
  have hkm : MonotoneOn k (Icc 0 r) :=
    mono_of_deriv (fun x hx => k_hasDerivAt x (by linarith [hx.1]) (by linarith [hx.2])) hk1
  have hkA : ∀ x ∈ Icc 0 r, 0 ≤ k x := fun x hx => by
    have := hkm (left_mem_Icc.2 hr0) hx hx.1
    rwa [k_zero] at this
  -- on `[r, ψ]`
  have hkB : ∀ x ∈ Icc r (phi - 1), 0 ≤ k x :=
    concave_nonneg hr
      (fun x hx => k_hasDerivAt x (by linarith [hx.1]) (by linarith [hx.2]))
      (fun x hx => k1_hasDerivAt x (by linarith [hx.1]) (by linarith [hx.2]))
      (fun x hx => div_nonpos_of_nonpos_of_nonneg (hq2 x hx) (hden x))
      (hkA r (right_mem_Icc.2 hr0)) k_psi.ge
  intro x hx
  rcases le_total x r with h | h
  · exact hkA x ⟨hx.1, h⟩
  · exact hkB x ⟨h, hx.2⟩

/-! ### The function `F` -/

noncomputable def F (x : ℝ) : ℝ := FranklG.bin (x ^ 2) / x ^ 2 - phi * (FranklG.bin x / x)

theorem bin_continuous : Continuous FranklG.bin := by
  have h := Real.continuous_mul_log
  have h' : Continuous fun p : ℝ => (1 - p) * Real.log (1 - p) :=
    h.comp (continuous_const.sub continuous_id)
  unfold FranklG.bin FranklG.eta
  exact h.neg.add h'.neg

theorem bin_symm (p : ℝ) : FranklG.bin (1 - p) = FranklG.bin p := by
  unfold FranklG.bin
  rw [sub_sub_cancel, add_comm]

theorem bin_hasDerivAt (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt FranklG.bin (Real.log (1 - x) - Real.log x) x := by
  have hm : (1 : ℝ) - x ≠ 0 := by linarith
  have d2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have d := (((hasDerivAt_id x).mul (Real.hasDerivAt_log h0.ne')).neg).add
    ((d2.mul (d2.log hm)).neg)
  refine HasDerivAt.congr_deriv (f := FranklG.bin) d ?_
  simp only [id]
  field_simp
  ring

theorem B_hasDerivAt (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun x : ℝ => FranklG.bin x / x) (Real.log (1 - x) / x ^ 2) x := by
  have d := (bin_hasDerivAt x h0 h1).div (hasDerivAt_id x) h0.ne'
  refine HasDerivAt.congr_deriv d ?_
  simp only [id]
  unfold FranklG.bin FranklG.eta
  field_simp
  ring

theorem F_hasDerivAt (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt F (-k x / x ^ 3) x := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hx21 : x ^ 2 < 1 := by nlinarith
  have dB := B_hasDerivAt (x ^ 2) hx2 hx21
  have dsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have dc : HasDerivAt (fun x : ℝ => FranklG.bin (x ^ 2) / x ^ 2)
      (Real.log (1 - x ^ 2) / (x ^ 2) ^ 2 * (2 * x)) x :=
    HasDerivAt.comp (h := fun x : ℝ => x ^ 2) (h₂ := fun y : ℝ => FranklG.bin y / y) x dB dsq
  have d := dc.sub ((B_hasDerivAt x h0 h1).const_mul phi)
  have hl : Real.log (1 - x ^ 2) = Real.log (1 - x) + Real.log (1 + x) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    congr 1; ring
  refine HasDerivAt.congr_deriv (f := F) d ?_
  rw [hl]
  unfold k
  field_simp
  ring

theorem F_continuousOn : ContinuousOn F (Ioi 0) := by
  unfold F
  intro x hx
  have hx0 : x ≠ 0 := (show (0 : ℝ) < x from hx).ne'
  have c1 : ContinuousAt (fun x : ℝ => FranklG.bin (x ^ 2) / x ^ 2) x :=
    (bin_continuous.comp (continuous_pow 2)).continuousAt.div
      (continuous_pow 2).continuousAt (pow_ne_zero 2 hx0)
  have c2 : ContinuousAt (fun x : ℝ => FranklG.bin x / x) x :=
    bin_continuous.continuousAt.div continuousAt_id hx0
  exact (c1.sub (c2.const_mul phi)).continuousWithinAt

theorem F_psi : F (phi - 1) = 0 := by
  have hψ := psi_pos
  have hψ1 := psi_lt_one
  have hp : phi - 1 ≠ 0 := hψ.ne'
  have hq : 1 - (phi - 1) ≠ 0 := by linarith
  have e : (1 : ℝ) / (1 - (phi - 1)) - phi / (phi - 1) = 0 := by
    rw [sub_eq_zero, div_eq_div_iff hq hp]; linear_combination phi_sq
  unfold F
  rw [psi_sq, bin_symm]
  have : FranklG.bin (phi - 1) / (1 - (phi - 1)) - phi * (FranklG.bin (phi - 1) / (phi - 1))
      = FranklG.bin (phi - 1) * (1 / (1 - (phi - 1)) - phi / (phi - 1)) := by ring
  rw [this, e, mul_zero]

theorem F_one : F 1 = 0 := by simp [F, EntIneq.bin_one]

/-! ### `F ≥ 0` on `(0, 1/φ]` -/

theorem F_nonneg_left (x : ℝ) (h0 : 0 < x) (hx : x ≤ phi - 1) : 0 ≤ F x := by
  have hψ1 := psi_lt_one
  have ha : AntitoneOn F (Icc x (phi - 1)) :=
    anti_of_deriv (fun y hy => F_hasDerivAt y (by linarith [hy.1]) (by linarith [hy.2]))
      (fun y hy => by
        have hy0 : 0 < y := by linarith [hy.1]
        have := k_nonneg_left y ⟨hy0.le, hy.2⟩
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have := ha (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx
  rwa [F_psi] at this

/-! ### `F ≥ 0` on `[1/φ, 1]` -/

theorem F_nonneg_right : ∀ x ∈ Icc (phi - 1) 1, 0 ≤ F x := by
  have hψ := psi_pos
  have hψ1 := psi_lt_one
  obtain ⟨r, ⟨hr, hr1'⟩, hqr⟩ := intermediate_value_Icc hψ1.le q_continuous.continuousOn
    (show (0 : ℝ) ∈ Icc (q (phi - 1)) (q 1) from ⟨q_psi.le, q_one.le⟩)
  have hr1 : r < 1 := by
    rcases hr1'.eq_or_lt with h | h
    · rw [h] at hqr; linarith [q_one]
    · exact h
  have hr0 : 0 < r := by linarith
  obtain ⟨hq1, hq2⟩ := q_sign_right hr hqr
  have hden : ∀ x : ℝ, 0 ≤ (1 + x) ^ 2 * (1 - x) ^ 2 := fun x => by positivity
  -- on `[ψ, r]`
  have hk1a : AntitoneOn k1 (Icc (phi - 1) r) :=
    anti_of_deriv (fun x hx => k1_hasDerivAt x (by linarith [hx.1]) (by linarith [hx.2]))
      (fun x hx => div_nonpos_of_nonpos_of_nonneg (hq1 x hx) (hden x))
  have hk1 : ∀ x ∈ Icc (phi - 1) r, k1 x ≤ 0 := fun x hx => by
    have := hk1a (left_mem_Icc.2 hr) hx hx.1
    linarith [k1_psi]
  have hka : AntitoneOn k (Icc (phi - 1) r) :=
    anti_of_deriv (fun x hx => k_hasDerivAt x (by linarith [hx.1]) (by linarith [hx.2])) hk1
  have hk : ∀ x ∈ Icc (phi - 1) r, k x ≤ 0 := fun x hx => by
    have := hka (left_mem_Icc.2 hr) hx hx.1
    rwa [k_psi] at this
  have hFm : MonotoneOn F (Icc (phi - 1) r) :=
    mono_of_deriv (fun y hy => F_hasDerivAt y (by linarith [hy.1]) (by linarith [hy.2]))
      (fun y hy => by
        have hy0 : 0 < y := by linarith [hy.1]
        have := hk y hy
        exact div_nonneg (by linarith) (by positivity))
  have hFA : ∀ x ∈ Icc (phi - 1) r, 0 ≤ F x := fun x hx => by
    have := hFm (left_mem_Icc.2 hr) hx hx.1
    rwa [F_psi] at this
  -- on `[r, 1]`
  have hFB : ∀ x ∈ Icc r 1, 0 ≤ F x := by
    have hcont : ContinuousOn F (Icc r 1) :=
      F_continuousOn.mono (fun y hy => show (0 : ℝ) < y by linarith [hy.1])
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hr1.le) hcont
    suffices h : 0 ≤ F m from fun x hx => h.trans (hmin hx)
    rcases hm.1.eq_or_lt with h | hrm
    · rw [← h]; exact hFA r (right_mem_Icc.2 hr)
    rcases hm.2.eq_or_lt with h | hm1
    · rw [h, F_one]
    have hm0 : 0 < m := by linarith
    have hloc : IsLocalMin F m := hmin.isLocalMin (Icc_mem_nhds hrm hm1)
    have hz : -k m / m ^ 3 = 0 := hloc.hasDerivAt_eq_zero (F_hasDerivAt m hm0 hm1)
    have hkm : k m = 0 := by
      rcases div_eq_zero_iff.1 hz with h | h
      · linarith
      · exact absurd h (pow_ne_zero 3 hm0.ne')
    have hk' : ∀ x ∈ Icc r m, k x ≤ 0 :=
      convex_nonpos hrm.le
        (fun x hx => k_hasDerivAt x (by linarith [hx.1]) (by linarith [hx.2]))
        (fun x hx => k1_hasDerivAt x (by linarith [hx.1]) (by linarith [hx.2]))
        (fun x hx => div_nonneg (hq2 x hx.1) (hden x))
        (hk r (right_mem_Icc.2 hr)) hkm.le
    have hFm' : MonotoneOn F (Icc r m) :=
      mono_of_deriv (fun y hy => F_hasDerivAt y (by linarith [hy.1]) (by linarith [hy.2]))
        (fun y hy => by
          have hy0 : 0 < y := by linarith [hy.1]
          have := hk' y hy
          exact div_nonneg (by linarith) (by positivity))
    have := hFm' (left_mem_Icc.2 hrm.le) (right_mem_Icc.2 hrm.le) hrm.le
    exact (hFA r (right_mem_Icc.2 hr)).trans this
  intro x hx
  rcases le_total x r with h | h
  · exact hFA x ⟨hx.1, h⟩
  · exact hFB x ⟨h, hx.2⟩

/-! ### The sharp one-variable inequality -/

theorem one_var_sharp (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (1 + Real.sqrt 5) / 2 * (x * FranklG.bin x) ≤ FranklG.bin (x ^ 2) := by
  have hF : 0 ≤ F x := by
    rcases le_total x (phi - 1) with h | h
    · exact F_nonneg_left x h0 h
    · exact F_nonneg_right x ⟨h, h1.le⟩
  have e : F x * x ^ 2 = FranklG.bin (x ^ 2) - phi * (x * FranklG.bin x) := by
    unfold F
    field_simp
  have := mul_nonneg hF (sq_nonneg x)
  rw [e] at this
  show phi * (x * FranklG.bin x) ≤ FranklG.bin (x ^ 2)
  linarith

end Sharp1

#print axioms Sharp1.one_var_sharp
