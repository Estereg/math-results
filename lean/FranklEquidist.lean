/-
The equidistribution step of the written Lemma 3 of PROOF.md, proved as written (Fourier analysis
on `ZMod q`, `q` prime).

The Lean proof of Theorem A does not use this file: it replaces the written Lemma 3 by the finitary
contraction of `FranklB.lean` (`q = 2 ^ (n+1)`, a unit exponent at the top member), and the
conclusion of Lemma 3 is `FranklA.lemma3_explicit` / `FranklA.lemma3_approx` in
`FranklTransfer.lean`.  This file checks the one step of the written argument that the formal
proof does not share.

Main results:
* `FranklA.dft_convPow` : the Fourier transform of the `m`-fold convolution power is the `m`-th
  power of the Fourier transform.
* `FranklA.norm_dft_lt_one` : if `q` is prime and the probability vector `ν` charges two distinct
  residues, then `‖𝓕 ν t‖ < 1` for every `t ≠ 0` ("the numbers `e^{2πi t a(B)/q}` are not all
  equal on the support").
* `FranklA.convPow_tendsto` : under the same hypotheses, `Pr[S_m ≡ r] → 1/q` for every residue
  `r`, where `S_m` is a sum of `m` independent copies of a variable with law `ν`.
* `FranklA.convPow_eq_sum_tuples` : `convPow ν m r` is the law of `S_m`:
  `∑_{x : Fin m → ZMod q, ∑ xᵢ = r} ∏ ν (xᵢ)`.
* `FranklA.expect_tendsto` : `E[h(c + S_m)] → (1/q) ∑_r h r` for every `h : ZMod q → ℝ` and offset
  `c`; with `h(s) = 2^{-(s mod q)/q}` this is the limit `E[h(a(A) + S_{k-1})] → h̄` of the proof.
-/
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin

open Finset Filter Topology ZMod

namespace FranklA

variable {q : ℕ} [NeZero q]

/-- The `m`-fold convolution power of `ν` on `ZMod q` (the law of a sum of `m` i.i.d. copies). -/
noncomputable def convPow (ν : ZMod q → ℝ) : ℕ → ZMod q → ℝ
  | 0 => fun r => if r = 0 then 1 else 0
  | m + 1 => fun r => ∑ s, convPow ν m (r - s) * ν s

/-- `convPow ν m r` is the probability that `x₁ + ⋯ + x_m = r` for i.i.d. `xᵢ ∼ ν`. -/
theorem convPow_eq_sum_tuples (ν : ZMod q → ℝ) (m : ℕ) (r : ZMod q) :
    convPow ν m r = ∑ x : Fin m → ZMod q, if ∑ i, x i = r then ∏ i, ν (x i) else 0 := by
  induction m generalizing r with
  | zero =>
    simp only [convPow, univ_unique, Finset.univ_eq_empty, sum_empty, prod_empty,
      sum_singleton]
    by_cases h : r = 0
    · simp [h]
    · simp [h, eq_comm]
  | succ m ih =>
    simp only [convPow]
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod q)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [ih, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    by_cases h : ∑ i, y i = r - s
    · have h' : s + ∑ i, y i = r := by rw [h]; ring
      rw [if_pos h, if_pos h']
      ring
    · have h' : ¬ s + ∑ i, y i = r := fun e => h (by rw [← e]; ring)
      rw [if_neg h, if_neg h', zero_mul]

theorem dft_convPow (ν : ZMod q → ℝ) (m : ℕ) (t : ZMod q) :
    𝓕 (fun r => (convPow ν m r : ℂ)) t = (𝓕 (fun r => (ν r : ℂ)) t) ^ m := by
  induction m with
  | zero =>
    rw [dft_apply, pow_zero]
    simp only [convPow, smul_eq_mul]
    rw [sum_eq_single (0 : ZMod q)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  | succ m ih =>
    rw [pow_succ, ← ih, dft_apply, dft_apply, dft_apply, sum_mul_sum]
    simp only [convPow, smul_eq_mul]
    push_cast
    simp only [mul_sum]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    refine Fintype.sum_equiv (Equiv.subRight s) _ _ fun j => ?_
    simp only [Equiv.subRight_apply]
    have e : stdAddChar (-(j * t)) = stdAddChar (-((j - s) * t)) * stdAddChar (-(s * t)) := by
      rw [← AddChar.map_add_eq_mul]
      ring_nf
    rw [e]
    ring

theorem norm_stdAddChar (j : ZMod q) : ‖(stdAddChar j : ℂ)‖ = 1 := by
  rw [stdAddChar_apply]
  exact Circle.norm_coe _

/-- **The strict bound of the written proof.** -/
theorem norm_dft_lt_one (hq : q.Prime) (ν : ZMod q → ℝ) (hν0 : ∀ r, 0 ≤ ν r)
    (hν1 : ∑ r, ν r = 1) {r₁ r₂ : ZMod q} (hne : r₁ ≠ r₂) (h₁ : 0 < ν r₁) (h₂ : 0 < ν r₂)
    {t : ZMod q} (ht : t ≠ 0) : ‖𝓕 (fun r => (ν r : ℂ)) t‖ < 1 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [dft_apply]
  set f : ZMod q → ℂ := fun j => stdAddChar (-(j * t)) • (ν j : ℂ) with hf
  have hfn : ∀ j, ‖f j‖ = ν j := by
    intro j
    simp only [hf, smul_eq_mul, norm_mul, norm_stdAddChar, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hν0 j)]
  have hreal : ∀ j, f j = (ν j) • (stdAddChar (-(j * t)) : ℂ) := by
    intro j
    simp only [hf, smul_eq_mul, Complex.real_smul]
    ring
  -- the two charged residues point in different directions
  have hnot : ¬ SameRay ℝ (f r₁) (f r₂) := by
    intro hs
    rw [hreal, hreal] at hs
    have hs' : SameRay ℝ (stdAddChar (-(r₁ * t)) : ℂ) (stdAddChar (-(r₂ * t)) : ℂ) := by
      have := (hs.pos_smul_left (inv_pos.2 h₁)).pos_smul_right (inv_pos.2 h₂)
      rwa [smul_smul, smul_smul, inv_mul_cancel₀ h₁.ne', inv_mul_cancel₀ h₂.ne', one_smul,
        one_smul] at this
    have heq := (sameRay_iff_of_norm_eq (by rw [norm_stdAddChar, norm_stdAddChar])).1 hs'
    have h' := injective_stdAddChar heq
    have : (r₁ - r₂) * t = 0 := by linear_combination -h'
    rcases mul_eq_zero.1 this with h | h
    · exact hne (sub_eq_zero.1 h)
    · exact ht h
  have h12 : ‖f r₁ + f r₂‖ < ν r₁ + ν r₂ := by
    have := norm_add_lt_of_not_sameRay hnot
    rwa [hfn, hfn] at this
  have hsplit : ∑ j, f j = (f r₁ + f r₂) + ∑ j ∈ (univ.erase r₁).erase r₂, f j := by
    rw [← add_sum_erase _ _ (mem_univ r₁), ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ r₂⟩)]
    ring
  have hsplitν : ∑ j, ν j = (ν r₁ + ν r₂) + ∑ j ∈ (univ.erase r₁).erase r₂, ν j := by
    rw [← add_sum_erase _ _ (mem_univ r₁), ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ r₂⟩)]
    ring
  have hrest : ‖∑ j ∈ (univ.erase r₁).erase r₂, f j‖ ≤ ∑ j ∈ (univ.erase r₁).erase r₂, ν j := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact sum_congr rfl fun j _ => hfn j
  calc ‖∑ j, f j‖ ≤ ‖f r₁ + f r₂‖ + ‖∑ j ∈ (univ.erase r₁).erase r₂, f j‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ < (ν r₁ + ν r₂) + ∑ j ∈ (univ.erase r₁).erase r₂, ν j := by linarith
    _ = 1 := by rw [← hsplitν, hν1]

/-- Fourier inversion for the convolution power. -/
theorem convPow_eq_inv (ν : ZMod q → ℝ) (m : ℕ) (r : ZMod q) :
    (convPow ν m r : ℂ) =
      (q : ℂ)⁻¹ * ∑ t : ZMod q, stdAddChar (t * r) * (𝓕 (fun r => (ν r : ℂ)) t) ^ m := by
  have h := congrFun (LinearEquiv.symm_apply_apply (dft (N := q) (E := ℂ))
    (fun r => (convPow ν m r : ℂ))) r
  rw [← h, invDFT_apply, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [smul_eq_mul, dft_convPow]

/-- **Equidistribution (the written Lemma 3).** If `q` is prime and `ν` is a probability vector on
`ZMod q` charging two distinct residues, then `Pr[S_m ≡ r] → 1/q` for every `r`. -/
theorem convPow_tendsto (hq : q.Prime) (ν : ZMod q → ℝ) (hν0 : ∀ r, 0 ≤ ν r)
    (hν1 : ∑ r, ν r = 1) {r₁ r₂ : ZMod q} (hne : r₁ ≠ r₂) (h₁ : 0 < ν r₁) (h₂ : 0 < ν r₂)
    (r : ZMod q) : Tendsto (fun m => convPow ν m r) atTop (𝓝 (1 / q)) := by
  have hφ0 : 𝓕 (fun r => (ν r : ℂ)) 0 = 1 := by
    rw [dft_apply_zero]
    exact_mod_cast hν1
  have hterm : ∀ t : ZMod q, Tendsto
      (fun m => stdAddChar (t * r) * (𝓕 (fun r => (ν r : ℂ)) t) ^ m) atTop
      (𝓝 (if t = 0 then 1 else 0)) := by
    intro t
    by_cases ht : t = 0
    · subst ht
      simp only [hφ0, one_pow, mul_one, zero_mul, AddChar.map_zero_eq_one, if_true]
      exact tendsto_const_nhds
    · rw [if_neg ht]
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (norm_dft_lt_one hq ν hν0 hν1 hne h₁ h₂ ht)).const_mul (stdAddChar (t * r) : ℂ)
      rwa [mul_zero] at this
  have hsum := (tendsto_finsetSum univ fun t _ => hterm t).const_mul ((q : ℂ)⁻¹)
  rw [sum_ite_eq' univ (0 : ZMod q), if_pos (mem_univ _), mul_one] at hsum
  have hC : Tendsto (fun m => (convPow ν m r : ℂ)) atTop (𝓝 ((q : ℂ)⁻¹)) := by
    refine hsum.congr fun m => ?_
    rw [convPow_eq_inv]
  have hre := (Complex.continuous_re.tendsto _).comp hC
  have e : ((q : ℂ)⁻¹).re = 1 / (q : ℝ) := by
    rw [one_div, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [e] at hre
  refine hre.congr fun m => ?_
  simp

/-- **The limit used in the written proof.** `E[h(c + S_m)] → (1/q) ∑_r h r`. -/
theorem expect_tendsto (hq : q.Prime) (ν : ZMod q → ℝ) (hν0 : ∀ r, 0 ≤ ν r)
    (hν1 : ∑ r, ν r = 1) {r₁ r₂ : ZMod q} (hne : r₁ ≠ r₂) (h₁ : 0 < ν r₁) (h₂ : 0 < ν r₂)
    (h : ZMod q → ℝ) (c : ZMod q) :
    Tendsto (fun m => ∑ s, convPow ν m s * h (c + s)) atTop (𝓝 ((1 / q) * ∑ s, h s)) := by
  have := tendsto_finsetSum univ fun s _ =>
    (convPow_tendsto hq ν hν0 hν1 hne h₁ h₂ s).mul_const (h (c + s))
  have e : ∑ s, h (c + s) = ∑ s, h s := Fintype.sum_equiv (Equiv.addLeft c) _ _ fun s => rfl
  rw [← mul_sum, e] at this
  exact this

end FranklA
