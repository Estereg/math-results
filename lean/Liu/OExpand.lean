import Liu.Main
import Liu.PowSeries2

/-!
# Liu's coefficients `O_mn`: the Taylor expansion of the integrand of (78)

Liu (arXiv:2306.08824v1, Section V-A, equation (78) of the arXiv PDF, `\label{e80}` in the source):
with `x = s̄`, `y = t̄` and `I = x y (1 + x̄ ȳ)`,
"if the integrand in (78) can be expanded as `Σ_{m,n ∈ {0,1,…}} O_mn x^m y^n` then the required
condition is that `[O_mn]_{m,n ≥ 3}` is a positive semidefinite matrix".
The integrand is `Ω(x,y) = x y (1 + x̄ ȳ) log(1 - (x+y-xy)/2) + (1 - I) log(1 - I)` (`Omega`).

This file constructs an explicit array `Ocoef` and proves `HasTaylorCoeffs Omega Ocoef`: the double
series `Σ Ocoef m n x^m y^n` converges unconditionally to `Ω(x,y)` for `|x|, |y| < 1/4`.  With
`taylorCoeffs_unique`, `Ocoef` is therefore Liu's `O`.

The construction follows `Ω = x y φ(x̄ȳ) + [f(x) f(y) - (1 + log 2) I] + G(I)`:
* `Wx` — coefficients of `x y φ((1-x)(1-y))`, from the rows `Wall` of `φ((1-a)(1-b))`
  (rows `m ≥ 2` are the library's `Wfull`, rows `0, 1` come from the series of `log(2-b)`);
* `Pc` — the polynomial `f(x) f(y) - (1 + log 2) I`;
* `Gc` — `G(I) = Σ_K I^K / (K(K-1))` with `I^K = Σ_i C(K,i) x^K(1-x)^i y^K(1-y)^i`.
-/

namespace Liu
open Real Finset Filter Topology

noncomputable section

/-! ### The integrand -/

/-- the integrand of Liu's (78): `xy(1+x̄ȳ) log(1 - (x+y-xy)/2) + (1-I) log(1-I)` -/
def Omega (x y : ℝ) : ℝ :=
  x * y * (1 + (1 - x) * (1 - y)) * log (1 - (x + y - x * y) / 2)
    + (1 - x * y * (1 + (1 - x) * (1 - y))) * log (1 - x * y * (1 + (1 - x) * (1 - y)))

lemma Omega_symm (x y : ℝ) : Omega x y = Omega y x := by
  unfold Omega; ring_nf

lemma one_sub_abs_le {x : ℝ} : |1 - x| ≤ 1 + |x| := by
  have := abs_sub (1 : ℝ) x; simpa using this

lemma Omega_eq {x y : ℝ} (hx : |x| ≤ 1 / 4) (hy : |y| ≤ 1 / 4) :
    Omega x y = x * y * φ ((1 - x) * (1 - y)) + (f x * f y - (1 + log 2) * Ixy x y)
      + G (Ixy x y) := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hw : 0 < 1 + (1 - x) * (1 - y) := by nlinarith
  have hl : log (1 - (x + y - x * y) / 2) = log (1 + (1 - x) * (1 - y)) - log 2 := by
    rw [show 1 - (x + y - x * y) / 2 = (1 + (1 - x) * (1 - y)) / 2 by ring,
      log_div hw.ne' two_ne_zero]
  unfold Omega
  rw [hl]
  simp only [φ, G, f, Ixy]
  ring

/-! ### Generalized one-variable expansions (negative arguments allowed) -/

lemma hasSum_G_abs {t : ℝ} (hab : |t| < 1) : HasSum (gterm t) (G t) := by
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

lemma summable_tc_mul_abs (k : ℕ) {b : ℝ} (hb : |b| ≤ 1) :
    Summable (fun n => tc k n * b ^ n) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5 / 7)
    (by norm_num)).mul_left (9 * κ ^ k)) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have h1 := tc_abs_le k n
  have h2 : |b| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg b) hb
  have h3 : 0 ≤ |tc k n| := abs_nonneg _
  calc |tc k n| * |b| ^ n ≤ |tc k n| * 1 := mul_le_mul_of_nonneg_left h2 h3
    _ ≤ 9 * κ ^ k * (5 / 7) ^ n := by rw [mul_one]; exact h1

lemma hasSum_tc_abs (k : ℕ) {b : ℝ} (hb : |b| ≤ 1) :
    HasSum (fun n => tc k n * b ^ n) ((1 - b) ^ (k + 1) / (2 - b) ^ k) := by
  have hb' := abs_le.mp hb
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
    have hσ := (summable_tc_mul_abs (k + 1) hb).hasSum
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

lemma hasSum_Wfull_abs (m : ℕ) {b : ℝ} (hb : |b| ≤ 1) :
    HasSum (fun n => Wfull m n * b ^ n) (Acoef b m) := by
  have := (hasSum_tc_abs (m + 1) hb).div_const (((m : ℝ) + 2) * ((m : ℝ) + 1))
  convert this using 1
  · funext n; unfold Wfull; ring
  · unfold Acoef; ring

/-- the expansion of `φ((1-a)(1-b))` in powers of `a`, for `|a|, |b| ≤ 1/4` -/
lemma phi_expand_abs {a b : ℝ} (ha : |a| ≤ 1 / 4) (hb : |b| ≤ 1 / 4) :
    HasSum (fun k => Acoef b k * a ^ (k + 2))
      (φ ((1 - a) * (1 - b)) - ((2 - b) * log (2 - b) - (1 - b)) + a * ((1 - b) * log (2 - b))) := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have h2b : 0 < 2 - b := by linarith
  set u := a * ((1 - b) / (2 - b)) with hu
  have hτ0 : 0 ≤ (1 - b) / (2 - b) := div_nonneg (by linarith) h2b.le
  have hτ1 : (1 - b) / (2 - b) ≤ 1 := by
    rw [div_le_iff₀ h2b]; linarith
  have hu1 : |u| ≤ 1 / 4 := by
    rw [hu, abs_mul, abs_of_nonneg hτ0]
    calc |a| * ((1 - b) / (2 - b)) ≤ 1 / 4 * 1 :=
          mul_le_mul ha hτ1 hτ0 (by norm_num)
      _ = 1 / 4 := by ring
  have HS := (hasSum_G_abs (by linarith : |u| < 1)).mul_left (2 - b)
  have h1u : 0 < 1 - u := by have := abs_le.mp hu1; linarith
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

/-! ### The rows `0, 1` of `φ((1-a)(1-b))`: the series of `log(2-b)` -/

/-- `[b^n] log(2-b)` -/
def lc : ℕ → ℝ
  | 0 => log 2
  | n + 1 => -((1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1))

lemma hasSum_lc {b : ℝ} (hb : |b| < 2) : HasSum (fun n => lc n * b ^ n) (log (2 - b)) := by
  have hb2 : |b / 2| < 1 := by rw [abs_div, abs_two]; linarith
  have A := (hasSum_pow_div_log_of_abs_lt_one hb2).neg
  have h12 : 0 < 1 - b / 2 := by have := abs_lt.mp hb; linarith
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, lc, pow_zero, mul_one, neg_neg] at A ⊢
  convert A using 1
  · funext n; push_cast; rw [div_pow, div_pow, one_pow]; ring
  · rw [show (2 : ℝ) - b = 2 * (1 - b / 2) by ring, log_mul two_ne_zero h12.ne']; ring

/-- coefficients of `(2-b) log(2-b) - (1-b)` (the row `a^0` of `φ((1-a)(1-b))`) -/
def alc (n : ℕ) : ℝ := 2 * lc n - sh lc n - tc 0 n
/-- coefficients of `-(1-b) log(2-b)` (the row `a^1`) -/
def blc (n : ℕ) : ℝ := -(lc n - sh lc n)

/-- `Wall m n = [a^m b^n] φ((1-a)(1-b))` for all `m, n ≥ 0` -/
def Wall : ℕ → ℕ → ℝ
  | 0, n => alc n
  | 1, n => blc n
  | m + 2, n => Wfull m n

/-- the row functions: `φ((1-a)(1-b)) = Σ_m Frow b m * a^m` -/
def Frow (b : ℝ) : ℕ → ℝ
  | 0 => (2 - b) * log (2 - b) - (1 - b)
  | 1 => -((1 - b) * log (2 - b))
  | m + 2 => Acoef b m

lemma hasSum_row (m : ℕ) {b : ℝ} (hb : |b| ≤ 1 / 4) :
    HasSum (fun n => Wall m n * b ^ n) (Frow b m) := by
  have hl := hasSum_lc (b := b) (by linarith)
  match m with
  | 0 =>
    have := ((hl.mul_left 2).sub (hasSum_sh hl)).sub (hasSum_tc_abs 0 (b := b) (by linarith))
    convert this using 1
    · funext n; simp only [Wall, alc]; ring
    · simp only [Frow]; ring
  | 1 =>
    have := (hl.sub (hasSum_sh hl)).neg
    convert this using 1
    · funext n; simp only [Wall, blc]; ring
    · simp only [Frow]; ring
  | m + 2 =>
    simpa only [Wall, Frow] using hasSum_Wfull_abs m (b := b) (by linarith)

lemma hasSum_Frow {a b : ℝ} (ha : |a| ≤ 1 / 4) (hb : |b| ≤ 1 / 4) :
    HasSum (fun m => Frow b m * a ^ m) (φ ((1 - a) * (1 - b))) := by
  rw [← hasSum_nat_add_iff' 2]
  convert phi_expand_abs ha hb using 1
  · funext k; simp only [Frow]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Frow]
    ring

lemma lc_abs_le (n : ℕ) : |lc n| ≤ 1 := by
  cases n with
  | zero =>
    simp only [lc]
    rw [abs_of_pos (Real.log_pos one_lt_two)]
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num); linarith
  | succ n =>
    simp only [lc, abs_neg]
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    have h1 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

lemma sh_abs_le {s : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hs : ∀ n, |s n| ≤ B) (n : ℕ) :
    |sh s n| ≤ B := by
  cases n with
  | zero => simp [sh, hB]
  | succ n => simp only [sh]; exact hs n

lemma tc0_abs_le (n : ℕ) : |tc 0 n| ≤ 1 := by
  simp only [tc]; split_ifs <;> simp

lemma Wall_abs_le (m n : ℕ) : |Wall m n| ≤ 9 := by
  match m with
  | 0 =>
    simp only [Wall, alc]
    have h1 := lc_abs_le n
    have h2 := sh_abs_le zero_le_one lc_abs_le n
    have h3 := tc0_abs_le n
    calc |2 * lc n - sh lc n - tc 0 n| ≤ |2 * lc n| + |sh lc n| + |tc 0 n| := by
          have := abs_sub (2 * lc n - sh lc n) (tc 0 n)
          have := abs_sub (2 * lc n) (sh lc n)
          linarith
      _ ≤ 9 := by rw [abs_mul, abs_two]; linarith
  | 1 =>
    simp only [Wall, blc, abs_neg]
    have h1 := lc_abs_le n
    have h2 := sh_abs_le zero_le_one lc_abs_le n
    have := abs_sub (lc n) (sh lc n)
    linarith
  | m + 2 =>
    simp only [Wall, Wfull]
    have hd : (2 : ℝ) ≤ ((m : ℝ) + 2) * ((m : ℝ) + 1) := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hpos : (0 : ℝ) < ((m : ℝ) + 2) * ((m : ℝ) + 1) := by positivity
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have h := tc_abs_le (m + 1) n
    have hk1 : κ ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num [κ]) (by norm_num [κ])
    have hk2 : (5 / 7 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hk : κ ^ (m + 1) * (5 / 7 : ℝ) ^ n ≤ 1 :=
      (mul_le_mul hk1 hk2 (by positivity) zero_le_one).trans_eq (mul_one 1)
    have h9 : |tc (m + 1) n| ≤ 9 := by
      calc |tc (m + 1) n| ≤ 9 * κ ^ (m + 1) * (5 / 7) ^ n := h
        _ = 9 * (κ ^ (m + 1) * (5 / 7) ^ n) := by ring
        _ ≤ 9 * 1 := by gcongr
        _ = 9 := by ring
    nlinarith

/-- summability of a double sequence bounded by `C |x|^m |y|^n` with `|x|, |y| ≤ 1/4` -/
lemma summable_of_bound {g : ℕ × ℕ → ℝ} {C x y : ℝ} (hx : |x| ≤ 1 / 4) (hy : |y| ≤ 1 / 4)
    (hg : ∀ p : ℕ × ℕ, |g p| ≤ C * |x| ^ p.1 * |y| ^ p.2) : Summable g := by
  have s1 : Summable fun m : ℕ => ‖C * (1 / 4 : ℝ) ^ m‖ := by
    simp only [norm_mul, norm_pow, Real.norm_eq_abs]
    exact (summable_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num)).mul_left _ |>.congr
      fun m => by rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  have s2 : Summable fun n : ℕ => ‖(1 / 4 : ℝ) ^ n‖ := by
    simp only [norm_pow, Real.norm_eq_abs]
    exact (summable_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num)).congr
      fun m => by rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  have S := summable_mul_of_summable_norm s1 s2
  refine Summable.of_norm_bounded S fun p => ?_
  rw [Real.norm_eq_abs]
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (by
    have := hg (0, 0); simpa using this)
  calc |g p| ≤ C * |x| ^ p.1 * |y| ^ p.2 := hg p
    _ ≤ C * (1 / 4) ^ p.1 * (1 / 4) ^ p.2 := by
      gcongr

/-- `φ((1-a)(1-b)) = Σ_{m,n} Wall m n a^m b^n`, unconditionally, for `|a|, |b| ≤ 1/4` -/
lemma hasSum_F2 {a b : ℝ} (ha : |a| ≤ 1 / 4) (hb : |b| ≤ 1 / 4) :
    HasSum (fun p : ℕ × ℕ => Wall p.1 p.2 * a ^ p.1 * b ^ p.2) (φ ((1 - a) * (1 - b))) := by
  refine hasSum_of_rows (g := fun m => Frow b m * a ^ m) ?_ (fun m => ?_) (hasSum_Frow ha hb)
  · refine summable_of_bound (C := 9) ha hb fun p => ?_
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    have := Wall_abs_le p.1 p.2
    gcongr
  · have := (hasSum_row m hb).mul_left (a ^ m)
    convert this using 1
    · funext n; ring
    · ring

/-- `[x^m y^n] (x y φ((1-x)(1-y)))` -/
def Wx : ℕ → ℕ → ℝ
  | m + 1, n + 1 => Wall m n
  | _, _ => 0

lemma hasSum_xyF {x y : ℝ} (hx : |x| ≤ 1 / 4) (hy : |y| ≤ 1 / 4) :
    HasSum (fun p : ℕ × ℕ => Wx p.1 p.2 * x ^ p.1 * y ^ p.2) (x * y * φ ((1 - x) * (1 - y))) := by
  set e : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + 1, p.2 + 1) with he
  have hinj : Function.Injective e := by
    intro p q h; simp only [he, Prod.mk.injEq] at h; ext <;> omega
  rw [← hinj.hasSum_iff]
  · have := (hasSum_F2 hx hy).mul_left (x * y)
    convert this using 1
    funext p; simp only [Function.comp, he, Wx]; ring
  · intro p hp
    rcases p with ⟨m, n⟩
    cases m with
    | zero => simp [Wx]
    | succ m =>
      cases n with
      | zero => simp [Wx]
      | succ n => exact absurd ⟨(m, n), rfl⟩ hp

/-! ### The polynomial part `f(x) f(y) - (1 + log 2) I` -/

/-- coefficients of `x - x²` -/
def fq (m : ℕ) : ℝ := if m = 1 then 1 else if m = 2 then -1 else 0
/-- coefficients of `x` -/
def e1 (m : ℕ) : ℝ := if m = 1 then 1 else 0

/-- `[x^m y^n] (f(x) f(y) - (1 + log 2) I)`, using `f(x)f(y) = (x-x²)(y-y²)`,
`I = xy + (x-x²)(y-y²)` -/
def Pc (m n : ℕ) : ℝ := -log 2 * fq m * fq n - (1 + log 2) * e1 m * e1 n

lemma Pc_eq_zero {m n : ℕ} (h : 3 ≤ m) : Pc m n = 0 := by
  simp [Pc, fq, e1, show m ≠ 1 by omega, show m ≠ 2 by omega]

lemma hasSum_Pc (x y : ℝ) :
    HasSum (fun p : ℕ × ℕ => Pc p.1 p.2 * x ^ p.1 * y ^ p.2) (f x * f y - (1 + log 2) * Ixy x y) := by
  have hz : ∀ p ∉ range 3 ×ˢ range 3, Pc p.1 p.2 * x ^ p.1 * y ^ p.2 = 0 := by
    intro p hp
    rw [mem_product, mem_range, mem_range, not_and_or, not_lt, not_lt] at hp
    rcases hp with h | h
    · rw [Pc_eq_zero h]; ring
    · have : Pc p.1 p.2 = 0 := by
        simp [Pc, fq, e1, show p.2 ≠ 1 by omega, show p.2 ≠ 2 by omega]
      rw [this]; ring
  have hv : f x * f y - (1 + log 2) * Ixy x y =
      ∑ p ∈ range 3 ×ˢ range 3, Pc p.1 p.2 * x ^ p.1 * y ^ p.2 := by
    rw [sum_product]
    simp [sum_range_succ, Pc, fq, e1, f, Ixy]
    ring
  rw [hv]
  exact hasSum_sum_of_ne_finset_zero hz

/-! ### The part `G(I)` -/

/-- `[x^m] x^K (1 + s x)^i` -/
def γs (s : ℝ) (K i m : ℕ) : ℝ := if K ≤ m then s ^ (m - K) * (i.choose (m - K) : ℝ) else 0

/-- `1 / (K (K-1))` for `K ≥ 2`, else `0` -/
def gw (K : ℕ) : ℝ := if 2 ≤ K then 1 / ((K : ℝ) * ((K : ℝ) - 1)) else 0

/-- `[x^m y^n] G(I) = Σ_K Σ_{i ≤ K} C(K,i)/(K(K-1)) [x^m] x^K(1-x)^i · [y^n] y^K(1-y)^i` -/
def Gc (m n : ℕ) : ℝ :=
  ∑ K ∈ range (m + 1), ∑ i ∈ range (K + 1),
    gw K * (K.choose i : ℝ) * γs (-1) K i m * γs (-1) K i n

lemma gw_nonneg (K : ℕ) : 0 ≤ gw K := by
  unfold gw; split_ifs with h
  · have : (2 : ℝ) ≤ K := by exact_mod_cast h
    have : 0 < (K : ℝ) * ((K : ℝ) - 1) := by nlinarith
    positivity
  · exact le_rfl

lemma gw_le_one (K : ℕ) : gw K ≤ 1 := by
  unfold gw; split_ifs with h
  · have : (2 : ℝ) ≤ K := by exact_mod_cast h
    rw [div_le_one (by nlinarith)]; nlinarith
  · norm_num

lemma γs_of_lt {s : ℝ} {K i m : ℕ} (h : m < K) : γs s K i m = 0 := by
  simp [γs, show ¬ K ≤ m by omega]

lemma γs_of_gt {s : ℝ} {K i m : ℕ} (h : K + i < m) : γs s K i m = 0 := by
  simp [γs, show K ≤ m by omega, Nat.choose_eq_zero_of_lt (show i < m - K by omega)]

lemma abs_γs (K i m : ℕ) : |γs (-1) K i m| = γs 1 K i m := by
  unfold γs; split_ifs
  · simp [abs_mul, abs_pow]
  · simp

lemma γs_one_nonneg (K i m : ℕ) : 0 ≤ γs 1 K i m := by
  unfold γs; split_ifs <;> positivity

lemma sum_choose_pow (i N : ℕ) (hN : i < N) (w : ℝ) :
    ∑ j ∈ range N, (i.choose j : ℝ) * w ^ j = (1 + w) ^ i := by
  obtain ⟨d, rfl⟩ : ∃ d, N = i + 1 + d := ⟨N - (i + 1), by omega⟩
  rw [sum_range_add]
  have htail : ∑ j ∈ range d, ((i.choose (i + 1 + j) : ℕ) : ℝ) * w ^ (i + 1 + j) = 0 := by
    apply sum_eq_zero; intro j _
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [htail, add_zero, add_comm (1 : ℝ) w, add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, mul_comm]

lemma sum_γs (s z : ℝ) (K i M : ℕ) (hM : K + i < M) :
    ∑ m ∈ range M, γs s K i m * z ^ m = z ^ K * (1 + s * z) ^ i := by
  obtain ⟨d, rfl⟩ : ∃ d, M = K + d := ⟨M - K, by omega⟩
  rw [sum_range_add]
  have hhead : ∑ m ∈ range K, γs s K i m * z ^ m = 0 :=
    sum_eq_zero fun m hm => by rw [γs_of_lt (mem_range.mp hm), zero_mul]
  rw [hhead, zero_add, ← sum_choose_pow i d (by omega) (s * z), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [γs, if_pos (Nat.le_add_right K j), Nat.add_sub_cancel_left]
  ring

/-- the `K`-th homogeneous block of the `G(I)` expansion, as a function of `(m, n)` -/
def gf (s x y : ℝ) (K : ℕ) (p : ℕ × ℕ) : ℝ :=
  ∑ i ∈ range (K + 1), gw K * (K.choose i : ℝ) * γs s K i p.1 * γs s K i p.2 * x ^ p.1 * y ^ p.2

lemma gf_zero_out (s x y : ℝ) (K : ℕ) (p : ℕ × ℕ) (hp : p ∉ range (2 * K + 1) ×ˢ range (2 * K + 1)) :
    gf s x y K p = 0 := by
  rw [mem_product, mem_range, mem_range, not_and_or, not_lt, not_lt] at hp
  apply sum_eq_zero; intro i hi
  have hi := mem_range.mp hi
  rcases hp with h | h
  · rw [γs_of_gt (show K + i < p.1 by omega)]; ring
  · rw [γs_of_gt (show K + i < p.2 by omega)]; ring

lemma sum_gf (s x y : ℝ) (K : ℕ) :
    ∑ p ∈ range (2 * K + 1) ×ˢ range (2 * K + 1), gf s x y K p
      = gw K * (x * y) ^ K * (1 + (1 + s * x) * (1 + s * y)) ^ K := by
  rw [sum_product]
  unfold gf
  set R := range (2 * K + 1)
  set T : ℕ → ℕ → ℕ → ℝ := fun m n i =>
    gw K * (K.choose i : ℝ) * γs s K i m * γs s K i n * x ^ m * y ^ n with hT
  have hswap : ∑ m ∈ R, ∑ n ∈ R, ∑ i ∈ range (K + 1), T m n i
      = ∑ i ∈ range (K + 1), ∑ m ∈ R, ∑ n ∈ R, T m n i := by
    rw [sum_congr rfl fun m _ => sum_comm]
    exact sum_comm
  simp only [hT] at hswap
  rw [hswap]
  have : ∀ i ∈ range (K + 1), ∑ m ∈ R, ∑ n ∈ R,
      gw K * (K.choose i : ℝ) * γs s K i m * γs s K i n * x ^ m * y ^ n
      = gw K * (K.choose i : ℝ) * (x ^ K * (1 + s * x) ^ i) * (y ^ K * (1 + s * y) ^ i) := by
    intro i hi
    have hi := mem_range.mp hi
    rw [← sum_γs s x K i (2 * K + 1) (by omega), ← sum_γs s y K i (2 * K + 1) (by omega),
      mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    ring
  rw [sum_congr rfl this]
  have h2 := sum_choose_pow K (K + 1) (by omega) ((1 + s * x) * (1 + s * y))
  calc ∑ i ∈ range (K + 1), gw K * (K.choose i : ℝ) * (x ^ K * (1 + s * x) ^ i) *
          (y ^ K * (1 + s * y) ^ i)
        = gw K * (x * y) ^ K * ∑ i ∈ range (K + 1),
            (K.choose i : ℝ) * ((1 + s * x) * (1 + s * y)) ^ i := by
          rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; rw [mul_pow (1 + s * x) (1 + s * y)]; ring
    _ = _ := by rw [h2]

lemma hasSum_gf (s x y : ℝ) (K : ℕ) :
    HasSum (gf s x y K) (gw K * (x * y) ^ K * (1 + (1 + s * x) * (1 + s * y)) ^ K) := by
  rw [← sum_gf]
  exact hasSum_sum_of_ne_finset_zero (gf_zero_out s x y K)

lemma abs_gf_le (x y : ℝ) (K : ℕ) (p : ℕ × ℕ) : |gf (-1) x y K p| ≤ gf 1 |x| |y| K p := by
  unfold gf
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_γs, abs_γs, abs_pow, abs_pow,
    abs_of_nonneg (gw_nonneg K), Nat.abs_cast]

lemma gf_one_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (K : ℕ) (p : ℕ × ℕ) :
    0 ≤ gf 1 x y K p := by
  unfold gf
  refine sum_nonneg fun i _ => ?_
  have := gw_nonneg K
  have := γs_one_nonneg K i p.1
  have := γs_one_nonneg K i p.2
  positivity

lemma hasSum_gw (t : ℝ) (ht : |t| < 1) : HasSum (fun K => gw K * t ^ K) (G t) := by
  rw [← hasSum_nat_add_iff' 2]
  have h01 : ∑ i ∈ range 2, gw i * t ^ i = 0 := by simp [sum_range_succ, gw]
  rw [h01, sub_zero]
  convert hasSum_G_abs ht using 1
  funext k
  have hk : gw (k + 2) = 1 / (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
    simp only [gw, if_pos (show 2 ≤ k + 2 by omega)]; push_cast; ring
  rw [hk, gterm]; ring

lemma abs_Ixy_le {x y : ℝ} (hx : |x| ≤ 1 / 4) (hy : |y| ≤ 1 / 4) :
    |x| * |y| * (1 + (1 + |x|) * (1 + |y|)) ≤ 41 / 256 ∧ |Ixy x y| ≤ |x| * |y| * (1 + (1 + |x|) * (1 + |y|)) := by
  have h0x := abs_nonneg x
  have h0y := abs_nonneg y
  constructor
  · have h1 : (1 + |x|) * (1 + |y|) ≤ 25 / 16 := by nlinarith
    have h2 : |x| * |y| ≤ 1 / 16 := by nlinarith
    calc |x| * |y| * (1 + (1 + |x|) * (1 + |y|)) ≤ 1 / 16 * (1 + 25 / 16) :=
          mul_le_mul h2 (by linarith) (by positivity) (by norm_num)
      _ = 41 / 256 := by norm_num
  · unfold Ixy
    rw [abs_mul, abs_mul]
    gcongr
    calc |1 + (1 - x) * (1 - y)| ≤ |1| + |(1 - x) * (1 - y)| := abs_add_le _ _
      _ = 1 + |1 - x| * |1 - y| := by rw [abs_one, abs_mul]
      _ ≤ 1 + (1 + |x|) * (1 + |y|) := by
          gcongr
          · exact one_sub_abs_le
          · exact one_sub_abs_le

/-- `G(I(x,y)) = Σ_{m,n} Gc m n x^m y^n`, unconditionally, for `|x|, |y| ≤ 1/4` -/
lemma hasSum_GI {x y : ℝ} (hx : |x| ≤ 1 / 4) (hy : |y| ≤ 1 / 4) :
    HasSum (fun p : ℕ × ℕ => Gc p.1 p.2 * x ^ p.1 * y ^ p.2) (G (Ixy x y)) := by
  obtain ⟨hq, hI⟩ := abs_Ixy_le hx hy
  set q := |x| * |y| * (1 + (1 + |x|) * (1 + |y|)) with hqdef
  have hq0 : 0 ≤ q := by positivity
  -- absolute summability over `K × (m, n)`
  set u : ℕ × (ℕ × ℕ) → ℝ := fun z => gf 1 |x| |y| z.1 z.2 with hu
  have hu0 : 0 ≤ u := fun z => gf_one_nonneg _ _ (abs_nonneg x) (abs_nonneg y) _ _
  have hus : Summable u := by
    rw [summable_prod_of_nonneg hu0]
    refine ⟨fun K => (hasSum_gf 1 |x| |y| K).summable, ?_⟩
    have : (fun K => ∑' p, u (K, p)) = fun K => gw K * (|x| * |y|) ^ K *
        (1 + (1 + 1 * |x|) * (1 + 1 * |y|)) ^ K := by
      funext K; exact (hasSum_gf 1 |x| |y| K).tsum_eq
    rw [this]
    refine Summable.of_nonneg_of_le (fun K => ?_) (fun K => ?_)
      (summable_geometric_of_lt_one hq0 (by linarith))
    · have := gw_nonneg K; positivity
    · rw [one_mul, one_mul, hqdef, mul_pow (|x| * |y|) (1 + (1 + |x|) * (1 + |y|)) K, mul_assoc]
      exact mul_le_of_le_one_left (by positivity) (gw_le_one K)
  set F3 : ℕ × (ℕ × ℕ) → ℝ := fun z => gf (-1) x y z.1 z.2 with hF3
  have hFs : Summable F3 :=
    Summable.of_norm_bounded hus fun z => by
      rw [Real.norm_eq_abs]; exact abs_gf_le x y z.1 z.2
  have hIl : |Ixy x y| < 1 := by linarith
  have hF : HasSum F3 (G (Ixy x y)) := by
    refine hasSum_of_rows hFs (g := fun K => gw K * Ixy x y ^ K) (fun K => ?_) (hasSum_gw _ hIl)
    have := hasSum_gf (-1) x y K
    convert this using 1
    rw [Ixy, mul_pow]; ring
  -- regroup by `(m, n)`
  have hF' := (Equiv.prodComm (ℕ × ℕ) ℕ).hasSum_iff.mpr hF
  refine hF'.prod_fiberwise fun p => ?_
  have hz : ∀ K ∉ range (p.1 + 1), F3 (Equiv.prodComm (ℕ × ℕ) ℕ (p, K)) = 0 := by
    intro K hK
    rw [mem_range, not_lt] at hK
    simp only [hF3, Equiv.prodComm_apply, Prod.swap_prod_mk, gf]
    exact sum_eq_zero fun i _ => by rw [γs_of_lt (show p.1 < K by omega)]; ring
  have hval : Gc p.1 p.2 * x ^ p.1 * y ^ p.2 =
      ∑ K ∈ range (p.1 + 1), F3 (Equiv.prodComm (ℕ × ℕ) ℕ (p, K)) := by
    simp only [hF3, Equiv.prodComm_apply, Prod.swap_prod_mk, gf, Gc, sum_mul]
  rw [hval]
  exact hasSum_sum_of_ne_finset_zero hz

/-! ### Liu's `O_mn` -/

/-- the explicit Taylor array of `Ω`: `Ocoef m n = [x^m y^n] Ω` -/
def Ocoef (m n : ℕ) : ℝ := Wx m n + Pc m n + Gc m n

/-- **`Ocoef` is the Taylor array of Liu's integrand at the origin** (radius `1/4`) -/
theorem hasTaylorCoeffs_Omega : HasTaylorCoeffs Omega Ocoef := by
  refine ⟨1 / 4, by norm_num, fun x y hx hy => ?_⟩
  have hx' := hx.le
  have hy' := hy.le
  rw [Omega_eq hx' hy']
  convert ((hasSum_xyF hx' hy').add (hasSum_Pc x y)).add (hasSum_GI hx' hy') using 1
  funext p; simp only [Ocoef]; ring

/-- any Taylor array of `Ω` at the origin is `Ocoef` -/
theorem taylorCoeffs_Omega_eq {O : ℕ → ℕ → ℝ} (h : HasTaylorCoeffs Omega O) : O = Ocoef :=
  taylorCoeffs_unique h hasTaylorCoeffs_Omega

lemma Ocoef_symm (m n : ℕ) : Ocoef m n = Ocoef n m :=
  taylorCoeffs_symm hasTaylorCoeffs_Omega Omega_symm m n

end

end Liu
