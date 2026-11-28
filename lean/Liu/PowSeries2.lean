import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Taylor coefficients of a function of two real variables at the origin

`HasTaylorCoeffs F O` says that the double power series `Σ_{m,n} O m n x^m y^n` converges
(unconditionally, i.e. absolutely, over `ℕ × ℕ`) to `F x y` on a square `|x|, |y| < r`, `r > 0`.
By `taylorCoeffs_unique` the array `O` is then determined by `F`: it is *the* array of Taylor
coefficients of `F` at the origin.
-/

namespace Liu
open Real Finset Filter Topology

noncomputable section

/-- `O` is the array of Taylor coefficients of `F` at the origin: `F x y = Σ_{m,n} O m n x^m y^n`
on a neighbourhood `|x|, |y| < r` of `(0,0)`, the double series converging unconditionally. -/
def HasTaylorCoeffs (F : ℝ → ℝ → ℝ) (O : ℕ → ℕ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x y : ℝ, |x| < r → |y| < r →
    HasSum (fun p : ℕ × ℕ => O p.1 p.2 * x ^ p.1 * y ^ p.2) (F x y)

/-- one-variable uniqueness: a power series summing to `0` on `(-r, r)` has zero coefficients -/
lemma powser_eq_zero {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ x : ℝ, |x| < r → HasSum (fun n => c n * x ^ n) 0) : c = 0 := by
  have hr2 : 0 < r / 2 := by positivity
  set s : NNReal := ⟨r / 2, hr2.le⟩ with hs
  have hsr : (s : ℝ) = r / 2 := rfl
  have hsum := h (r / 2) (by rw [abs_of_pos hr2]; linarith)
  have hrad : (s : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := by
    apply FormalMultilinearSeries.le_radius_of_summable
    have := hsum.summable.abs
    refine this.congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, hsr, Real.norm_eq_abs, abs_mul,
      abs_of_pos (pow_pos hr2 n)]
  have hball : HasFPowerSeriesOnBall (fun _ : ℝ => (0 : ℝ))
      (FormalMultilinearSeries.ofScalars ℝ c) 0 s := by
    have hs0 : (0 : NNReal) < s := by rw [← NNReal.coe_pos, hsr]; exact hr2
    refine ⟨hrad, ENNReal.coe_pos.mpr hs0, fun {y} hy => ?_⟩
    rw [FormalMultilinearSeries.ofScalars_apply_eq']
    have hy' : |y| < r := by
      have : |y| < (s : ℝ) := by simpa using hy
      rw [hsr] at this
      linarith
    simpa [smul_eq_mul] using h y hy'
  have := hball.hasFPowerSeriesAt.eq_zero
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℝ)).mp this

/-- two-variable uniqueness of Taylor coefficients -/
theorem taylorCoeffs_unique {F : ℝ → ℝ → ℝ} {O O' : ℕ → ℕ → ℝ}
    (h : HasTaylorCoeffs F O) (h' : HasTaylorCoeffs F O') : O = O' := by
  obtain ⟨r, hr, H⟩ := h
  obtain ⟨r', hr', H'⟩ := h'
  set R := min r r' with hR
  have hR0 : 0 < R := lt_min hr hr'
  set d : ℕ → ℕ → ℝ := fun m n => O m n - O' m n with hd
  have D : ∀ x y, |x| < R → |y| < R →
      HasSum (fun p : ℕ × ℕ => d p.1 p.2 * x ^ p.1 * y ^ p.2) 0 := by
    intro x y hx hy
    have := (H x y (lt_of_lt_of_le hx (min_le_left _ _)) (lt_of_lt_of_le hy (min_le_left _ _))).sub
      (H' x y (lt_of_lt_of_le hx (min_le_right _ _)) (lt_of_lt_of_le hy (min_le_right _ _)))
    rw [sub_self] at this
    convert this using 1
    funext p; simp only [hd]; ring
  have hR2 : |R / 2| < R := by rw [abs_of_pos (by positivity)]; linarith
  have hR2ne : (R / 2 : ℝ) ≠ 0 := by positivity
  -- each row is summable
  have rowS : ∀ y, |y| < R → ∀ m, Summable (fun n => d m n * y ^ n) := by
    intro y hy m
    have hs := ((D (R / 2) y hR2 hy).summable.prod_factor m).div_const ((R / 2) ^ m)
    refine hs.congr fun n => ?_
    field_simp
  -- row sums vanish
  have rows0 : ∀ y, |y| < R → ∀ m, HasSum (fun n => d m n * y ^ n) 0 := by
    intro y hy
    have hc : (fun m => ∑' n, d m n * y ^ n) = 0 := by
      apply powser_eq_zero hR0
      intro x hx
      have := (D x y hx hy).prod_fiberwise (g := fun m => x ^ m * ∑' n, d m n * y ^ n) fun m => by
        have := (rowS y hy m).hasSum.mul_left (x ^ m)
        convert this using 1
        funext n; simp only; ring
      convert this using 1
      funext m; ring
    intro m
    have := (rowS y hy m).hasSum
    rwa [show (∑' n, d m n * y ^ n) = 0 from congrFun hc m] at this
  funext m n
  have := congrFun (powser_eq_zero hR0 fun y hy => rows0 y hy m) n
  simpa [hd, sub_eq_zero] using this

/-- an unconditionally summable double series sums to its iterated (row-by-row) sum -/
lemma hasSum_of_rows {β γ : Type*} {f : β × γ → ℝ} (hs : Summable f) {g : β → ℝ} {a : ℝ}
    (hrow : ∀ m, HasSum (fun n => f (m, n)) (g m)) (hg : HasSum g a) : HasSum f a := by
  have := hs.hasSum.prod_fiberwise hrow
  rw [hg.unique this]
  exact hs.hasSum

/-- transposing the coefficient array transposes the function -/
lemma hasTaylorCoeffs_swap {F : ℝ → ℝ → ℝ} {O : ℕ → ℕ → ℝ} (h : HasTaylorCoeffs F O) :
    HasTaylorCoeffs (fun x y => F y x) (fun m n => O n m) := by
  obtain ⟨r, hr, H⟩ := h
  refine ⟨r, hr, fun x y hx hy => ?_⟩
  have := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (H y x hy hx)
  convert this using 1
  funext p; simp only [Function.comp, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring

/-- a function symmetric in its two arguments has a symmetric Taylor array -/
lemma taylorCoeffs_symm {F : ℝ → ℝ → ℝ} {O : ℕ → ℕ → ℝ} (h : HasTaylorCoeffs F O)
    (hF : ∀ x y, F x y = F y x) (m n : ℕ) : O m n = O n m := by
  have h2 := hasTaylorCoeffs_swap h
  have hF' : (fun x y => F y x) = F := by funext x y; exact (hF x y).symm
  rw [hF'] at h2
  exact congrFun (congrFun (taylorCoeffs_unique h h2) m) n

end

end Liu
