import Liu.Defs
import Liu.Series
import Liu.Tail
import Mathlib.Algebra.BigOperators.Field

/-!
# Liu's positive-semidefiniteness hypothesis (arXiv:2306.08824v1, Section V-A): proof

For `μ = Σ_i c_i δ_{s_i}` in the subspace (48)–(49), write `x_i = 1 - s_i`, `M_k = Σ_i c_i x_i^k`,
`I(x,y) = Π = x y (1 + x̄ ȳ)`.  Then `M_1 = M_2 = 0` and
`-ΣΣ c_i c_j h(I_ij) = ΣΣ c_i c_j x_i x_j φ(x̄_i x̄_j) + ΣΣ c_i c_j G(I_ij)`        (`negForm_split`)
`ΣΣ c_i c_j G(I_ij) ≥ Σ_k M_{k+2}² / ((k+2)(k+1))`                                (`gram_ge`)
`ΣΣ c_i c_j x_i x_j φ(x̄_i x̄_j) = Σ'_m v_m Σ'_n W_{m+2,n+2} v_n`, `v_m = M_{m+3}`  (`phi_part`)
and `Σ' D_{m+2} v_m² + Σ'_m v_m Σ'_n W v_n ≥ 0` (`inf_form_nonneg`).
-/

namespace Liu
open Real Finset

noncomputable section

def Ixy (x y : ℝ) : ℝ := x * y * (1 + (1 - x) * (1 - y))

lemma Pi00_eq (s t : ℝ) : Pi00 s t = Ixy (1 - s) (1 - t) := by
  unfold Pi00 Ixy f; ring

lemma Ixy_nonneg {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ Ixy x y := by
  unfold Ixy
  have : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
  positivity

lemma Ixy_le_one {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : Ixy x y ≤ 1 := by
  unfold Ixy
  have h1 : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
  have h2 : x * y ≤ 1 := by nlinarith
  have h3 : x * y * ((1 - x) * (1 - y)) ≤ (1 - x) * (1 - y) := by
    have := mul_le_mul_of_nonneg_right h2 h1; linarith
  nlinarith

/-- Step 1: the pointwise decomposition of `-h(I)` -/
lemma kernel_identity {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    -h (Ixy x y) = Ixy x y * log x + Ixy x y * log y + f x * f y + x * y * φ ((1 - x) * (1 - y))
      - Ixy x y + G (Ixy x y) := by
  rcases hx0.lt_or_eq with hx | hx
  · rcases hy0.lt_or_eq with hy | hy
    · have hw : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
      have hlog : log (Ixy x y) = log x + log y + log (1 + (1 - x) * (1 - y)) := by
        unfold Ixy
        rw [log_mul (by positivity) (by positivity), log_mul hx.ne' hy.ne']
      unfold h G φ f
      rw [hlog]
      unfold Ixy
      ring
    · subst hy; simp [h, G, f, φ, Ixy]
  · subst hx; simp [h, G, f, φ, Ixy]

variable {ι : Type*} [Fintype ι]

/-- the moments `M_k = Σ c_i x_i^k` -/
def mom (x c : ι → ℝ) (k : ℕ) : ℝ := ∑ i, c i * x i ^ k

lemma mom_abs_le (x c : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (k : ℕ) :
    |mom x c k| ≤ ∑ i, |c i| := by
  unfold mom
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg (hx i).1 k)]
  have := pow_le_one₀ (hx i).1 (hx i).2 (n := k)
  have := abs_nonneg (c i)
  nlinarith

/-- Step 1 integrated: under `M_1 = 0`, `Σ c f(x) = 0` -/
lemma negForm_split (x c : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (h1 : mom x c 1 = 0)
    (hf : ∑ i, c i * f (x i) = 0) :
    -∑ i, ∑ j, c i * c j * h (Ixy (x i) (x j)) =
      ∑ i, ∑ j, c i * c j * (x i * x j * φ ((1 - x i) * (1 - x j))) +
        ∑ i, ∑ j, c i * c j * G (Ixy (x i) (x j)) := by
  have hI : ∀ i, ∑ j, c j * Ixy (x i) (x j) = 0 := by
    intro i
    have e : ∀ j, c j * Ixy (x i) (x j) = x i * (c j * x j) + f (x i) * (c j * f (x j)) := by
      intro j; unfold Ixy f; ring
    simp only [e, sum_add_distrib, ← mul_sum]
    unfold mom at h1; simp only [pow_one] at h1
    rw [h1, hf]; ring
  have hI' : ∀ j, ∑ i, c i * Ixy (x i) (x j) = 0 := by
    intro j
    have e : ∀ i, Ixy (x i) (x j) = Ixy (x j) (x i) := fun i => by unfold Ixy; ring
    simp only [e]; exact hI j
  have T1 : ∑ i, ∑ j, c i * c j * (Ixy (x i) (x j) * log (x i)) = 0 := by
    have : ∀ i, ∑ j, c i * c j * (Ixy (x i) (x j) * log (x i)) =
        c i * log (x i) * ∑ j, c j * Ixy (x i) (x j) := by
      intro i; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp [this, hI]
  have T2 : ∑ i, ∑ j, c i * c j * (Ixy (x i) (x j) * log (x j)) = 0 := by
    rw [sum_comm]
    have : ∀ j, ∑ i, c i * c j * (Ixy (x i) (x j) * log (x j)) =
        c j * log (x j) * ∑ i, c i * Ixy (x i) (x j) := by
      intro j; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp [this, hI']
  have T3 : ∑ i, ∑ j, c i * c j * (f (x i) * f (x j)) = 0 := by
    have : ∀ i, ∑ j, c i * c j * (f (x i) * f (x j)) = c i * f (x i) * ∑ j, c j * f (x j) := by
      intro i; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp [this, hf]
  have T5 : ∑ i, ∑ j, c i * c j * Ixy (x i) (x j) = 0 := by
    have : ∀ i, ∑ j, c i * c j * Ixy (x i) (x j) = c i * ∑ j, c j * Ixy (x i) (x j) := by
      intro i; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp [this, hI]
  have expand : ∀ i j, -(c i * c j * h (Ixy (x i) (x j))) =
      c i * c j * (Ixy (x i) (x j) * log (x i)) + c i * c j * (Ixy (x i) (x j) * log (x j)) +
      c i * c j * (f (x i) * f (x j)) + c i * c j * (x i * x j * φ ((1 - x i) * (1 - x j))) -
      c i * c j * Ixy (x i) (x j) + c i * c j * G (Ixy (x i) (x j)) := by
    intro i j
    have := kernel_identity (hx i).1 (hx i).2 (hx j).1 (hx j).2
    linear_combination (c i * c j) * this
  rw [← sum_neg_distrib]
  simp_rw [← sum_neg_distrib, expand]
  simp only [sum_add_distrib, sum_sub_distrib, T1, T2, T3, T5]
  ring

/-- Step 1, the Gram part: `Σ c_i c_j I_ij^K ≥ M_K²` -/
lemma gram_pow (x c : ι → ℝ) (K : ℕ) :
    mom x c K ^ 2 ≤ ∑ i, ∑ j, c i * c j * Ixy (x i) (x j) ^ K := by
  set a := fun l : ℕ => ∑ i, c i * x i ^ K * (1 - x i) ^ l
  have hexp : ∑ i, ∑ j, c i * c j * Ixy (x i) (x j) ^ K =
      ∑ l ∈ range (K + 1), (K.choose l : ℝ) * a l ^ 2 := by
    have e : ∀ i j, c i * c j * Ixy (x i) (x j) ^ K = ∑ l ∈ range (K + 1),
        (K.choose l : ℝ) * ((c i * x i ^ K * (1 - x i) ^ l) * (c j * x j ^ K * (1 - x j) ^ l)) := by
      intro i j
      unfold Ixy
      rw [mul_pow, add_comm 1, add_pow, mul_sum, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      simp only [one_pow, mul_one, mul_pow]
      ring
    calc ∑ i, ∑ j, c i * c j * Ixy (x i) (x j) ^ K
        = ∑ i, ∑ j, ∑ l ∈ range (K + 1), (K.choose l : ℝ) *
            ((c i * x i ^ K * (1 - x i) ^ l) * (c j * x j ^ K * (1 - x j) ^ l)) :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j
      _ = ∑ i, ∑ l ∈ range (K + 1), ∑ j, (K.choose l : ℝ) *
            ((c i * x i ^ K * (1 - x i) ^ l) * (c j * x j ^ K * (1 - x j) ^ l)) :=
          sum_congr rfl fun i _ => sum_comm
      _ = ∑ l ∈ range (K + 1), ∑ i, ∑ j, (K.choose l : ℝ) *
            ((c i * x i ^ K * (1 - x i) ^ l) * (c j * x j ^ K * (1 - x j) ^ l)) := sum_comm
      _ = ∑ l ∈ range (K + 1), (K.choose l : ℝ) * a l ^ 2 := by
          refine sum_congr rfl fun l _ => ?_
          rw [sq, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
  rw [hexp]
  have h0 : mom x c K ^ 2 = (K.choose 0 : ℝ) * a 0 ^ 2 := by simp [a, mom]
  rw [h0]
  exact single_le_sum (f := fun l => (K.choose l : ℝ) * a l ^ 2)
    (fun l _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by simp)

lemma gram_ge (x c : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∑' k, mom x c (k + 2) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 1)) ≤
      ∑ i, ∑ j, c i * c j * G (Ixy (x i) (x j)) := by
  have hI : ∀ i j, 0 ≤ Ixy (x i) (x j) ∧ Ixy (x i) (x j) ≤ 1 := fun i j =>
    ⟨Ixy_nonneg (hx i).1 (hx i).2 (hx j).1 (hx j).2, Ixy_le_one (hx i).1 (hx i).2 (hx j).1 (hx j).2⟩
  have HS : HasSum (fun k => ∑ i, ∑ j, c i * c j * gterm (Ixy (x i) (x j)) k)
      (∑ i, ∑ j, c i * c j * G (Ixy (x i) (x j))) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => (hasSum_G (hI i j).1 (hI i j).2).mul_left _
  set V := ∑ i, |c i|
  have hR : Summable (fun k => mom x c (k + 2) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (hasSum_G_one.summable.mul_left (V ^ 2))
    have hm := mom_abs_le x c hx (k + 2)
    have hm2 : mom x c (k + 2) ^ 2 ≤ V ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
    simp only [gterm, one_pow]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hm2 (by positivity)
  refine hasSum_le (fun k => ?_) hR.hasSum HS
  have := gram_pow x c (k + 2)
  have hd : (0 : ℝ) < ((k : ℝ) + 2) * ((k : ℝ) + 1) := by positivity
  have e : ∑ i, ∑ j, c i * c j * gterm (Ixy (x i) (x j)) k =
      (∑ i, ∑ j, c i * c j * Ixy (x i) (x j) ^ (k + 2)) / (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
    rw [sum_div]; refine sum_congr rfl fun i _ => ?_
    rw [sum_div]; refine sum_congr rfl fun j _ => ?_
    unfold gterm; ring
  rw [e]
  exact div_le_div_of_nonneg_right this hd.le

/-- Step 2: the `φ`-part as an iterated moment series -/
lemma phi_part (x c : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (h1 : mom x c 1 = 0) (h2 : mom x c 2 = 0) :
    ∑ i, ∑ j, c i * c j * (x i * x j * φ ((1 - x i) * (1 - x j))) =
      ∑' m, mom x c (m + 3) * ∑' n, Wz m n * mom x c (n + 3) := by
  -- inner expansion in `x_i`, for fixed `b = x_j`
  have hinner : ∀ j, HasSum (fun m => Acoef (x j) m * mom x c (m + 3))
      (∑ i, c i * x i * φ ((1 - x i) * (1 - x j))) := by
    intro j
    have H := hasSum_sum (s := univ) fun i (_ : i ∈ univ) =>
      (phi_expand (hx i).1 (hx i).2 (hx j).1 (hx j).2).mul_left (c i * x i)
    convert H using 1
    · funext m
      unfold mom; rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    · have e : ∀ i, c i * x i * (φ ((1 - x i) * (1 - x j)) - ((2 - x j) * log (2 - x j) - (1 - x j)) +
          x i * ((1 - x j) * log (2 - x j))) = c i * x i * φ ((1 - x i) * (1 - x j)) -
          ((2 - x j) * log (2 - x j) - (1 - x j)) * (c i * x i ^ 1) +
          ((1 - x j) * log (2 - x j)) * (c i * x i ^ 2) := fun i => by ring
      simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      unfold mom at h1 h2
      rw [h1, h2]; ring
  -- the coefficient of `M_{m+3}` after summing over `j`
  have hcoef : ∀ m, HasSum (fun n => Wz m n * mom x c (n + 3)) (∑ j, c j * x j * Acoef (x j) m) := by
    intro m
    have H := hasSum_sum (s := univ) fun j (_ : j ∈ univ) =>
      (hasSum_Wfull m (hx j).1 (hx j).2).mul_left (c j * x j)
    have H' : HasSum (fun n => Wfull m n * mom x c (n + 1)) (∑ j, c j * x j * Acoef (x j) m) := by
      convert H using 1
      · funext n; unfold mom; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      · rfl
    rw [← hasSum_nat_add_iff' 2] at H'
    have hz : ∑ i ∈ range 2, Wfull m i * mom x c (i + 1) = 0 := by
      simp [sum_range_succ, h1, h2]
    rw [hz, sub_zero] at H'
    exact H'
  -- assemble
  have HS := hasSum_sum (s := univ) fun j (_ : j ∈ univ) => (hinner j).mul_left (c j * x j)
  have hval : ∑ j, c j * x j * ∑ i, c i * x i * φ ((1 - x i) * (1 - x j)) =
      ∑ i, ∑ j, c i * c j * (x i * x j * φ ((1 - x i) * (1 - x j))) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [← hval, ← HS.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [(hcoef m).tsum_eq, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- the shift `Σ'_k M_{k+2}²/((k+2)(k+1)) = Σ'_m D_{m+2} M_{m+3}²` when `M_2 = 0` -/
lemma R_shift (x c : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (h2 : mom x c 2 = 0) :
    ∑' k, mom x c (k + 2) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 1)) =
      ∑' m, Dz m * mom x c (m + 3) ^ 2 := by
  set V := ∑ i, |c i|
  have hR : Summable (fun k => mom x c (k + 2) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (hasSum_G_one.summable.mul_left (V ^ 2))
    have hm := mom_abs_le x c hx (k + 2)
    have hm2 : mom x c (k + 2) ^ 2 ≤ V ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
    simp only [gterm, one_pow]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hm2 (by positivity)
  rw [hR.tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, zero_add, h2]
  norm_num
  refine tsum_congr fun m => ?_
  unfold Dz
  rw [show m + 1 + 2 = m + 3 by ring]
  field_simp
  ring

/-- **Theorem (Liu's PSD hypothesis, quantitative form in moments)**:
for `x_i ∈ [0,1]` and weights with `M_1 = M_2 = 0` and `Σ c f(x) = 0`,
`-ΣΣ c_i c_j h(I(x_i,x_j)) ≥ 0`. -/
theorem psd_x (x c : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (h1 : mom x c 1 = 0) (h2 : mom x c 2 = 0) :
    0 ≤ -∑ i, ∑ j, c i * c j * h (Ixy (x i) (x j)) := by
  have hf : ∑ i, c i * f (x i) = 0 := by
    have e : ∀ i, c i * f (x i) = c i * x i ^ 1 - c i * x i ^ 2 := fun i => by unfold f; ring
    simp only [e, sum_sub_distrib]
    unfold mom at h1 h2; rw [h1, h2]; ring
  rw [negForm_split x c hx h1 hf, phi_part x c hx h1 h2]
  have hg := gram_ge x c hx
  rw [R_shift x c hx h2] at hg
  have hinf := inf_form_nonneg (fun m => mom x c (m + 3)) (∑ i, |c i|) (fun m => mom_abs_le x c hx _)
  linarith

/-- the form `-∫∫ h(Π) dμ dμ` is `≥ 0` on the subspace (48)–(49) (any index type) -/
theorem negForm_nonneg (s c : ι → ℝ) (hT : IsTangent s c) : 0 ≤ negForm s c := by
  obtain ⟨hs, h0, h1, h2⟩ := hT
  set x := fun i => 1 - s i
  have hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun i => ⟨by simp [x]; linarith [(hs i).2],
    by simp [x]; linarith [(hs i).1]⟩
  have hm1 : mom x c 1 = 0 := by
    unfold mom
    have e : ∀ i, c i * x i ^ 1 = c i - c i * s i := fun i => by simp [x]; ring
    simp only [e, sum_sub_distrib, h0, h1]; ring
  have hm2 : mom x c 2 = 0 := by
    have e : ∀ i, c i * x i ^ 2 = c i * x i ^ 1 - c i * f (1 - s i) := fun i => by
      simp [x, f]; ring
    unfold mom at hm1 ⊢
    simp only [e, sum_sub_distrib, hm1, h2]; ring
  have := psd_x x c hx hm1 hm2
  unfold negForm
  simpa [Pi00_eq] using this

/-- **Liu's positive-semidefiniteness hypothesis** (arXiv:2306.08824v1, Section V-A), for finitely
supported signed measures: proved. -/
theorem psd_hypothesis : PSDHypothesis := fun _ _ s c hT => negForm_nonneg s c hT

/-- the segment identity `Φ((1-t)p + tq) - (1-t)Φ(p) - tΦ(q) = t(1-t) · (-ΣΣ (q-p)(q-p) h(Π))` -/
lemma Phi_segment (s p q : ι → ℝ) (t : ℝ) :
    Phi s (fun i => (1 - t) * p i + t * q i) - ((1 - t) * Phi s p + t * Phi s q) =
      t * (1 - t) * negForm s (fun i => q i - p i) := by
  unfold Phi negForm
  rw [mul_sum, mul_sum, mul_neg, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- **Lemma 11 of Liu at `l = 1`, `p(x) = 1 - x`** (finitely supported form): if `p, q` are weight
vectors on common atoms `s_i ∈ [0,1]` with equal total mass, equal `E S` and equal `E f(S̄)`
(constraints (48)–(49)), then `P ↦ ∫∫ h(Π) dP dP` is concave along the segment from `p` to `q`. -/
theorem lemma11_l1 (s p q : ι → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hm : ∑ i, p i = ∑ i, q i)
    (h1 : ∑ i, p i * s i = ∑ i, q i * s i)
    (h2 : ∑ i, p i * f (1 - s i) = ∑ i, q i * f (1 - s i)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Phi s p + t * Phi s q ≤ Phi s (fun i => (1 - t) * p i + t * q i) := by
  have hT : IsTangent s (fun i => q i - p i) := by
    refine ⟨hs, ?_, ?_, ?_⟩
    · simp [sum_sub_distrib, hm]
    · simp only [sub_mul, sum_sub_distrib, h1, sub_self]
    · simp only [sub_mul, sum_sub_distrib, h2, sub_self]
  have hN := negForm_nonneg s (fun i => q i - p i) hT
  have key := Phi_segment s p q t
  have : 0 ≤ t * (1 - t) * negForm s (fun i => q i - p i) :=
    mul_nonneg (mul_nonneg ht0 (by linarith)) hN
  linarith

end

end Liu
