import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The Taylor coefficients `W_mn` of `φ((1-a)(1-b))` and their decay

`tc k` is the coefficient sequence of `(1-b)^(k+1) / (2-b)^k`; it satisfies
`2 tc(k+1)_n - tc(k+1)_{n-1} = tc(k)_n - tc(k)_{n-1}` (multiply by `2 - b`).

Decay without complex analysis: in the weighted norm `‖s‖² = Σ s_n² ρ^n`, `ρ = r²`, `r = 7/5`,
* `‖(2-b)s‖ ≥ (2-r) ‖s‖`, and
* `‖(1-b)s‖ ≤ κ ‖(2-b)s‖`, `κ = 12/17 = (1+r)/(2+r)`,
proved for finite sections by completing squares.  Hence `tc(k)_n² ρ^n ≤ (15926/225) κ^(2k)` and
`|tc k n| ≤ 9 κ^k (5/7)^n`.
-/

namespace Liu
open Real Finset Filter Topology

noncomputable section

/-- `tc k n = [b^n] (1-b)^(k+1) (2-b)^(-k)` -/
def tc : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else if n = 1 then -1 else 0
  | k + 1, 0 => tc k 0 / 2
  | k + 1, n + 1 => (tc (k + 1) n + tc k (n + 1) - tc k n) / 2

/-- shift: `(sh s)_n = s_{n-1}`, `(sh s)_0 = 0` -/
def sh (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => s n

lemma tc_rec (k n : ℕ) : 2 * tc (k + 1) n - sh (tc (k + 1)) n = tc k n - sh (tc k) n := by
  cases n with
  | zero => simp [tc, sh]; ring
  | succ n => simp only [tc, sh]; ring

def ρ : ℝ := 49 / 25
def κ : ℝ := 12 / 17

/-- `Σ_{n<N} s_n² ρ^n` -/
def S2 (s : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ range N, s n ^ 2 * ρ ^ n
/-- `Σ_{n<N} (2 s_n - s_{n-1})² ρ^n` -/
def E2 (s : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ range N, (2 * s n - sh s n) ^ 2 * ρ ^ n
/-- `Σ_{n<N} (s_n - s_{n-1})² ρ^n` -/
def F2 (s : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ range N, (s n - sh s n) ^ 2 * ρ ^ n

lemma ρ_pos : 0 < ρ := by norm_num [ρ]

lemma S2_nonneg (s : ℕ → ℝ) (N : ℕ) : 0 ≤ S2 s N :=
  sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (pow_pos ρ_pos n).le

lemma S2_mono (s : ℕ → ℝ) (N : ℕ) : S2 s N ≤ S2 s (N + 1) := by
  unfold S2; rw [sum_range_succ]
  have := mul_nonneg (sq_nonneg (s N)) (pow_pos ρ_pos N).le
  linarith

lemma sh_S2_le (s : ℕ → ℝ) (N : ℕ) : S2 (sh s) N ≤ ρ * S2 s N := by
  cases N with
  | zero => simp [S2]
  | succ M =>
    have h : S2 (sh s) (M + 1) = ρ * S2 s M := by
      have e : ∀ n, sh s (n + 1) ^ 2 * ρ ^ (n + 1) = ρ * (s n ^ 2 * ρ ^ n) := by
        intro n; simp only [sh]; ring
      unfold S2
      rw [sum_range_succ', mul_sum]
      simp only [e]
      simp [sh]
    rw [h]
    exact mul_le_mul_of_nonneg_left (S2_mono s M) ρ_pos.le

/-- the cross term `C = Σ s_n s_{n-1} ρ^n` -/
def C2 (s : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ range N, s n * sh s n * ρ ^ n

lemma cross_bound (s : ℕ → ℝ) (N : ℕ) :
    |2 * C2 s N| ≤ 7 / 5 * S2 s N + 5 / 7 * S2 (sh s) N := by
  rw [abs_le]
  unfold C2 S2
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
  constructor
  · apply sum_le_sum; intro n _
    have hp := (pow_pos ρ_pos n).le
    nlinarith [mul_nonneg (sq_nonneg (7 * s n + 5 * sh s n)) hp]
  · apply sum_le_sum; intro n _
    have hp := (pow_pos ρ_pos n).le
    nlinarith [mul_nonneg (sq_nonneg (7 * s n - 5 * sh s n)) hp]

lemma E2_eq (s : ℕ → ℝ) (N : ℕ) : E2 s N = 4 * S2 s N - 4 * C2 s N + S2 (sh s) N := by
  unfold E2 S2 C2
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by ring

lemma F2_eq (s : ℕ → ℝ) (N : ℕ) : F2 s N = S2 s N - 2 * C2 s N + S2 (sh s) N := by
  unfold F2 S2 C2
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by ring

/-- `‖(2-b)s‖² ≥ (2-r)² ‖s‖²` on finite sections -/
lemma S2_le_E2 (s : ℕ → ℝ) (N : ℕ) : 9 / 25 * S2 s N ≤ E2 s N := by
  rw [E2_eq]
  have h1 := cross_bound s N
  have h2 := sh_S2_le s N
  have h3 := S2_nonneg (sh s) N
  rw [abs_le] at h1
  unfold ρ at h2
  nlinarith

/-- `‖(1-b)s‖² ≤ κ² ‖(2-b)s‖²` on finite sections -/
lemma F2_le_E2 (s : ℕ → ℝ) (N : ℕ) : F2 s N ≤ κ ^ 2 * E2 s N := by
  rw [E2_eq, F2_eq]
  have h1 := cross_bound s N
  have h2 := sh_S2_le s N
  rw [abs_le] at h1
  unfold ρ at h2
  unfold κ
  nlinarith

lemma E2_tc_succ (k N : ℕ) : E2 (tc (k + 1)) N = F2 (tc k) N := by
  unfold E2 F2
  exact sum_congr rfl fun n _ => by rw [tc_rec]

lemma E2_tc_zero (N : ℕ) : E2 (tc 0) N ≤ 15926 / 625 := by
  have hg : ∀ n, 3 ≤ n → (2 * tc 0 n - sh (tc 0) n) ^ 2 * ρ ^ n = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [tc, sh]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp
  have hnn : ∀ n, 0 ≤ (2 * tc 0 n - sh (tc 0) n) ^ 2 * ρ ^ n :=
    fun n => mul_nonneg (sq_nonneg _) (pow_pos ρ_pos n).le
  have h3 : E2 (tc 0) 3 = 15926 / 625 := by
    simp [E2, sum_range_succ, tc, sh, ρ]; norm_num
  unfold E2 at h3 ⊢
  rcases le_or_gt N 3 with hN | hN
  · rw [← h3]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hN) (fun n _ _ => hnn n)
  · rw [← sum_range_add_sum_Ico _ hN.le, h3, sum_eq_zero (fun n hn => hg n (mem_Ico.mp hn).1)]
    simp

lemma E2_tc (k N : ℕ) : E2 (tc k) N ≤ κ ^ (2 * k) * (15926 / 625) := by
  induction k with
  | zero => simpa using E2_tc_zero N
  | succ k ih =>
    rw [E2_tc_succ]
    calc F2 (tc k) N ≤ κ ^ 2 * E2 (tc k) N := F2_le_E2 _ _
      _ ≤ κ ^ 2 * (κ ^ (2 * k) * (15926 / 625)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = κ ^ (2 * (k + 1)) * (15926 / 625) := by ring

lemma tc_sq_bound (k n : ℕ) : tc k n ^ 2 * ρ ^ n ≤ κ ^ (2 * k) * (15926 / 225) := by
  have h1 : tc k n ^ 2 * ρ ^ n ≤ S2 (tc k) (n + 1) := by
    unfold S2
    exact single_le_sum (f := fun j => tc k j ^ 2 * ρ ^ j)
      (fun j _ => mul_nonneg (sq_nonneg _) (pow_pos ρ_pos j).le) (self_mem_range_succ n)
  have h2 := S2_le_E2 (tc k) (n + 1)
  have h3 := E2_tc k (n + 1)
  nlinarith

/-- pointwise decay: `|tc k n| ≤ 9 κ^k (5/7)^n` -/
lemma tc_abs_le (k n : ℕ) : |tc k n| ≤ 9 * κ ^ k * (5 / 7) ^ n := by
  have hb : 0 ≤ 9 * κ ^ k * (5 / 7 : ℝ) ^ n := by unfold κ; positivity
  apply abs_le_of_sq_le_sq _ hb
  have h := tc_sq_bound k n
  have hρ : ρ ^ n * ((5 / 7 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]; norm_num [ρ]
  have hκ : 0 ≤ κ ^ (2 * k) := by unfold κ; positivity
  have key : tc k n ^ 2 = tc k n ^ 2 * ρ ^ n * ((5 / 7 : ℝ) ^ n) ^ 2 := by
    rw [mul_assoc, hρ, mul_one]
  rw [key, show (9 * κ ^ k * (5 / 7 : ℝ) ^ n) ^ 2 = 81 * κ ^ (2 * k) * ((5 / 7 : ℝ) ^ n) ^ 2 by ring]
  have hq : 0 ≤ ((5 / 7 : ℝ) ^ n) ^ 2 := sq_nonneg _
  nlinarith

lemma summable_tc_mul (k : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Summable (fun n => tc k n * b ^ n) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5 / 7)
    (by norm_num)).mul_left (9 * κ ^ k)) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hb0 n)]
  have h1 := tc_abs_le k n
  have h2 : b ^ n ≤ 1 := pow_le_one₀ hb0 hb1
  have h3 : 0 ≤ |tc k n| := abs_nonneg _
  calc |tc k n| * b ^ n ≤ |tc k n| * 1 := mul_le_mul_of_nonneg_left h2 h3
    _ ≤ 9 * κ ^ k * (5 / 7) ^ n := by rw [mul_one]; exact h1

lemma hasSum_sh {s : ℕ → ℝ} {b σ : ℝ} (h : HasSum (fun n => s n * b ^ n) σ) :
    HasSum (fun n => sh s n * b ^ n) (b * σ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sh, range_one, sum_singleton, pow_zero, mul_one, sub_zero]
  convert h.mul_left b using 1
  funext n; ring

/-- `Σ_n tc k n b^n = (1-b)^(k+1) / (2-b)^k` for `b ∈ [0,1]` -/
lemma hasSum_tc (k : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    HasSum (fun n => tc k n * b ^ n) ((1 - b) ^ (k + 1) / (2 - b) ^ k) := by
  induction k with
  | zero =>
    have : (1 - b) ^ (0 + 1) / (2 - b) ^ 0 = ∑ n ∈ range 2, tc 0 n * b ^ n := by
      simp [sum_range_succ, tc]; ring
    rw [this]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [mem_range, not_lt] at hn
    simp only [tc]
    rw [if_neg (by omega), if_neg (by omega), zero_mul]
  | succ k ih =>
    have hσ := (summable_tc_mul (k + 1) hb0 hb1).hasSum
    set σ := ∑' n, tc (k + 1) n * b ^ n
    have hL : HasSum (fun n => (2 * tc (k + 1) n - sh (tc (k + 1)) n) * b ^ n) (2 * σ - b * σ) := by
      have := (hσ.mul_left 2).sub (hasSum_sh hσ)
      convert this using 1; funext n; ring
    have hR : HasSum (fun n => (2 * tc (k + 1) n - sh (tc (k + 1)) n) * b ^ n)
        ((1 - b) ^ (k + 1) / (2 - b) ^ k - b * ((1 - b) ^ (k + 1) / (2 - b) ^ k)) := by
      have := ih.sub (hasSum_sh ih)
      convert this using 1; funext n; rw [tc_rec]; ring
    have heq := hL.unique hR
    have h2b : (2 - b) ≠ 0 := by linarith
    have : σ = (1 - b) ^ (k + 1 + 1) / (2 - b) ^ (k + 1) := by
      have hk : (2 - b) ^ k ≠ 0 := pow_ne_zero _ h2b
      field_simp at heq ⊢
      linear_combination heq
    rw [this] at hσ
    exact hσ

/-- Liu-indexed Taylor coefficient `W_{m+2, n}` of `φ((1-a)(1-b))` -/
def Wfull (m n : ℕ) : ℝ := tc (m + 1) n / (((m : ℝ) + 2) * ((m : ℝ) + 1))

/-- `W_{m+2, n+2}` -/
def Wz (m n : ℕ) : ℝ := Wfull m (n + 2)

lemma hasSum_Wfull (m : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    HasSum (fun n => Wfull m n * b ^ n)
      ((1 - b) ^ (m + 2) / (2 - b) ^ (m + 1) / (((m : ℝ) + 2) * ((m : ℝ) + 1))) := by
  have := (hasSum_tc (m + 1) hb0 hb1).div_const (((m : ℝ) + 2) * ((m : ℝ) + 1))
  convert this using 1
  funext n; unfold Wfull; ring

/-- `|W_{m+2,n+2}| ≤ 2 κ^m (5/7)^n` -/
lemma Wz_abs_le (m n : ℕ) : |Wz m n| ≤ 2 * κ ^ m * (5 / 7) ^ n := by
  unfold Wz Wfull
  have hd : (0 : ℝ) < ((m : ℝ) + 2) * ((m : ℝ) + 1) := by positivity
  have hd2 : (2 : ℝ) ≤ ((m : ℝ) + 2) * ((m : ℝ) + 1) := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have h := tc_abs_le (m + 1) (n + 2)
  have hκ : 0 ≤ κ ^ m * (5 / 7 : ℝ) ^ n := by unfold κ; positivity
  calc |tc (m + 1) (n + 2)| ≤ 9 * κ ^ (m + 1) * (5 / 7) ^ (n + 2) := h
    _ = 2700 / 833 * (κ ^ m * (5 / 7) ^ n) := by unfold κ; ring
    _ ≤ 4 * (κ ^ m * (5 / 7) ^ n) := by nlinarith
    _ = 2 * κ ^ m * (5 / 7) ^ n * 2 := by ring
    _ ≤ 2 * κ ^ m * (5 / 7) ^ n * (((m : ℝ) + 2) * ((m : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left hd2; unfold κ; positivity

end

end Liu
