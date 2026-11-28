import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two power series

* `G t = (1-t) log(1-t) + t = Σ_{k≥0} t^(k+2) / ((k+2)(k+1))` on `[0,1]` (including `t = 1`).
* For `a, b ∈ [0,1]`, with `φ(q) = (1+q) log(1+q) - q`:
  `φ((1-a)(1-b)) = α(b) - a (1-b) log(2-b) + Σ_{k≥0} A_k(b) a^(k+2)`,
  `A_k(b) = (1-b)^(k+2) / (2-b)^(k+1) / ((k+2)(k+1))`, `α(b) = (2-b) log(2-b) - (1-b)`.
-/

namespace Liu
open Real Finset Filter Topology

noncomputable section

def G (t : ℝ) : ℝ := (1 - t) * log (1 - t) + t

def gterm (t : ℝ) (k : ℕ) : ℝ := t ^ (k + 2) / (((k : ℝ) + 2) * ((k : ℝ) + 1))

lemma gterm_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ gterm t k := by
  unfold gterm; positivity

lemma hasSum_G_lt {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : HasSum (gterm t) (G t) := by
  have hab : |t| < 1 := by rw [abs_of_nonneg h0]; exact h1
  have A := hasSum_pow_div_log_of_abs_lt_one hab
  have B := A.mul_left t
  have C := (hasSum_nat_add_iff' 1).mpr A
  have D := B.sub C
  convert D using 1
  · funext n
    simp only [gterm]
    push_cast
    field_simp
    ring
  · simp [G]
    ring

lemma hasSum_G_one : HasSum (gterm 1) (G 1) := by
  have hG : G 1 = 1 := by simp [G]
  rw [hG, hasSum_iff_tendsto_nat_of_nonneg (gterm_nonneg zero_le_one)]
  have hps : ∀ n : ℕ, ∑ i ∈ range n, gterm 1 i = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      simp only [gterm, one_pow]
      push_cast
      field_simp
      ring
  simp_rw [hps]
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using this

lemma hasSum_G {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : HasSum (gterm t) (G t) := by
  rcases lt_or_eq_of_le h1 with h | h
  · exact hasSum_G_lt h0 h
  · subst h; exact hasSum_G_one

def φ (q : ℝ) : ℝ := (1 + q) * log (1 + q) - q

def Acoef (b : ℝ) (k : ℕ) : ℝ :=
  (1 - b) ^ (k + 2) / (2 - b) ^ (k + 1) / (((k : ℝ) + 2) * ((k : ℝ) + 1))

/-- the expansion of `φ((1-a)(1-b))` in powers of `a` -/
lemma phi_expand {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    HasSum (fun k => Acoef b k * a ^ (k + 2))
      (φ ((1 - a) * (1 - b)) - ((2 - b) * log (2 - b) - (1 - b)) + a * ((1 - b) * log (2 - b))) := by
  have h2b : 0 < 2 - b := by linarith
  set u := a * ((1 - b) / (2 - b)) with hu
  have hτ0 : 0 ≤ (1 - b) / (2 - b) := div_nonneg (by linarith) h2b.le
  have hτ1 : (1 - b) / (2 - b) ≤ 1 / 2 := by
    rw [div_le_iff₀ h2b]; linarith
  have hu0 : 0 ≤ u := mul_nonneg ha0 hτ0
  have hu1 : u ≤ 1 / 2 := by
    calc u ≤ 1 * (1 / 2) := mul_le_mul ha1 hτ1 hτ0 zero_le_one
      _ = 1 / 2 := by ring
  have HS := (hasSum_G hu0 (by linarith)).mul_left (2 - b)
  -- `1 + q = (2-b)(1-u)`
  have h1u : 0 < 1 - u := by linarith
  have hq : 1 + (1 - a) * (1 - b) = (2 - b) * (1 - u) := by
    rw [hu]; field_simp; ring
  have hlog : log (1 + (1 - a) * (1 - b)) = log (2 - b) + log (1 - u) := by
    rw [hq, log_mul h2b.ne' h1u.ne']
  convert HS using 1
  · funext k
    simp only [Acoef, gterm, hu]
    rw [mul_pow, div_pow]
    field_simp
    ring
  · simp only [φ, G]
    rw [hlog]
    have hau : (2 - b) * u = a * (1 - b) := by rw [hu]; field_simp
    clear_value u
    linear_combination (log (2 - b) + log (1 - u)) * hq - (log (2 - b) + 1) * hau

end

end Liu
