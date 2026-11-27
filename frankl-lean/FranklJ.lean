/-
Parametric version of the chain of `FranklI`: a one-variable binary-entropy inequality
`lam * (x * bin x) ≤ bin (x ^ 2)` on `(0,1)` with constant `0 ≤ lam ≤ 2` gives the two-variable
inequality with constant `lam / 2` (midpoint concavity of `EntIneq.G`), hence the weighted
union-closed theorem with any constant `c ≤ 1` such that `1 ≤ lam * (1 - c)`.

For the golden ratio `lam = φ = (1 + √5)/2` this gives `c = (3 - √5)/2 = 1 - 1/φ`.  In this file
the one-variable inequality `OneVar φ` is a hypothesis of the `_golden` theorems; it is proved in
`Sharp1.lean` (`Sharp1.one_var_sharp`, Boppana's inequality) and discharged in `FranklK.lean`,
which states the unconditional theorems.

"Golden" refers to the constant only.  `φ` is the optimal constant in the one-variable inequality,
but `(3 - √5)/2` is not claimed to be optimal for union-closed families (the conjectured value
is 1/2).

`bin` is `FranklG.bin`, the binary entropy shared by all files of the chain.
-/
import FranklH
import EntIneq

open Finset

namespace FranklJ

/-- One-variable inequality with constant `lam`. -/
def OneVar (lam : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 → lam * (x * FranklG.bin x) ≤ FranklG.bin (x ^ 2)

open EntIneq FranklG in
theorem two_var_interior {lam : ℝ} (h0 : 0 ≤ lam) (h : OneVar lam) (x y : ℝ)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    lam / 2 * (x * bin y + y * bin x) ≤ bin (x * y) := by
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
  have h1 := h s hs0 hs1
  rw [hs2] at h1
  have e1 : x * bin y + y * bin x = (x * y) * (bin x / x + bin y / y) := by
    field_simp; ring
  have e2 : (x * y) * (bin s / s) = s * bin s := by
    rw [← hs2]; field_simp
  have h2 := mul_le_mul_of_nonneg_left hmid (mul_pos hx0 hy0).le
  rw [e2] at h2
  rw [e1]
  calc lam / 2 * (x * y * (bin x / x + bin y / y))
      = lam * (x * y * (1 / 2 * (bin x / x) + 1 / 2 * (bin y / y))) := by ring
    _ ≤ lam * (s * bin s) := mul_le_mul_of_nonneg_left h2 h0
    _ ≤ bin (x * y) := h1

open EntIneq FranklG in
/-- Two-variable inequality with constant `lam / 2`, on the closed square. -/
theorem two_var {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) (h : OneVar lam) (x y : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    lam / 2 * (x * bin y + y * bin x) ≤ bin (x * y) := by
  rcases hx0.eq_or_lt with rfl | hx0'
  · simp [bin_zero]
  rcases hy0.eq_or_lt with rfl | hy0'
  · simp [bin_zero]
  rcases hx1.eq_or_lt with rfl | hx1'
  · have := bin_nonneg y hy0 hy1
    simp only [bin_one, mul_zero, add_zero, one_mul]
    nlinarith
  rcases hy1.eq_or_lt with rfl | hy1'
  · have := bin_nonneg x hx0 hx1
    simp only [bin_one, mul_zero, zero_add, one_mul, mul_one]
    nlinarith
  exact two_var_interior h0 h x y hx0' hx1' hy0' hy1'

theorem twoVar_of_oneVar {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) (h : OneVar lam) :
    FranklH.TwoVar (lam / 2) :=
  fun x y hx0 hx1 hy0 hy1 => two_var h0 h2 h x y hx0 hx1 hy0 hy1

variable (α : Type) [Fintype α] [DecidableEq α]

/-- General parametric form: `OneVar lam` with `0 ≤ lam ≤ 2` gives `W c` whenever
`1 ≤ lam * (1 - c)` and `c ≤ 1`. -/
theorem W_of_oneVar {lam c : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) (h : OneVar lam)
    (hc : 1 ≤ lam * (1 - c)) (hc1 : c ≤ 1) : FranklG.W α c :=
  FranklH.weighted_of_twoVar (K := lam / 2) (by linarith) (twoVar_of_oneVar h0 h2 h)
    (by linarith) hc1

/-! ### Sanity check: the 8/25 result of `FranklI` through the parametric lemma -/

theorem oneVar_25_17 : OneVar (25 / 17) := fun x h0 h1 => EntIneq.one_var x h0 h1

theorem W_8_25 : FranklG.W α (8 / 25) :=
  W_of_oneVar α (lam := 25 / 17) (by norm_num) (by norm_num) oneVar_25_17 (by norm_num)
    (by norm_num)

/-! ### Golden-ratio constant (conditional on the one-variable inequality `OneVar φ`) -/

theorem W_golden (h : OneVar ((1 + Real.sqrt 5) / 2)) : FranklG.W α ((3 - Real.sqrt 5) / 2) := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs1 : 1 ≤ Real.sqrt 5 := by nlinarith
  have hs3 : Real.sqrt 5 ≤ 3 := by nlinarith
  refine W_of_oneVar α (lam := (1 + Real.sqrt 5) / 2) (by linarith) (by linarith) h ?_
    (by linarith)
  have e : (1 + Real.sqrt 5) / 2 * (1 - (3 - Real.sqrt 5) / 2) = 1 := by
    linear_combination (1 / 4) * hs
  exact e.ge

/-- **Weighted union-closed theorem with constant `(3 - √5)/2`**, conditional on the
one-variable entropy inequality `OneVar φ`; conclusion stated without auxiliary definitions.
The unconditional version is `FranklK.union_closed_weighted`. -/
theorem union_closed_weighted_golden (h : OneVar ((1 + Real.sqrt 5) / 2))
    (F : Finset (Finset α)) (hUC : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (ω : Finset α → ℝ) (hω : ∀ A ∈ F, 0 ≤ ω A) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B)
    (hpos : ∃ A ∈ F, A.Nonempty ∧ 0 < ω A) :
    ∃ x : α, (3 - Real.sqrt 5) / 2 * ∑ A ∈ F, ω A ≤ ∑ A ∈ F.filter (fun A => x ∈ A), ω A :=
  W_golden α h F hUC ω hω hmono hpos

/-- Unweighted corollary, conditional on `OneVar φ`: some element lies in at least `(3 - √5)/2`
of the members.  The unconditional version is `FranklK.union_closed_freq`. -/
theorem union_closed_freq_golden (h : OneVar ((1 + Real.sqrt 5) / 2))
    (F : Finset (Finset α)) (hUC : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, (3 - Real.sqrt 5) / 2 * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ) :=
  FranklG.W_imp_freq α ((3 - Real.sqrt 5) / 2) (W_golden α h) F hUC hne

end FranklJ

#print axioms FranklJ.twoVar_of_oneVar
#print axioms FranklJ.W_8_25
#print axioms FranklJ.union_closed_freq_golden
#print axioms FranklJ.union_closed_weighted_golden
