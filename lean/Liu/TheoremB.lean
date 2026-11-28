import Liu.OExpand
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Theorem B: every finite section of Liu's matrix `[O_mn]_{m,n ≥ 3}` is positive definite

Paper (`liu-psd-hypothesis/paper/liu-psd.tex`), Theorem B: "Let `O_mn` be the Taylor coefficient of `x^m y^n` at
the origin of the integrand of [Liu, (78)].  Then for every `L ≥ 3` the matrix `[O_mn]_{3≤m,n≤L}`
is positive definite."  REPORT.md, Theorem 2, is the same statement.

* `Ocoef_shift`: for `m, n ≥ 3`, `O_mn = E_{m-1,n-1} + P_mn`, where `E = (D_m δ_mn + W_mn)_{m,n≥2}`
  is the matrix of `section_coercive` (`Dz i = D_{i+2}`, `Wz i j = W_{i+2,j+2}`) and `P = Pgram` is
  the Gram part of `G(I)` (the terms `i ≥ 1`).
* `Ocoef_section_coercive`: `Σ_{i,j<N} v_i O_{i+3,j+3} v_j ≥ (49/100) Σ_{i<N} D_{i+2} v_i²` for
  every `N` and every `v`.
* `theoremB`: for every array `O` with `HasTaylorCoeffs Omega O` and every `L ≥ 3`, the matrix
  `(O (i+3) (j+3))_{i,j < L-2}` is `Matrix.PosDef`.  `theoremB_principal` extends this to every
  finite principal submatrix with indices `≥ 3`.
-/

namespace Liu
open Real Finset
open scoped Matrix

noncomputable section

/-- the Gram part of `[x^m y^n] G(I)`: the terms `i ≥ 1` -/
def Pgram (m n : ℕ) : ℝ :=
  ∑ K ∈ range (m + 1), ∑ i ∈ range K,
    gw K * (K.choose (i + 1) : ℝ) * γs (-1) K (i + 1) m * γs (-1) K (i + 1) n

lemma γs_zero_right (s : ℝ) (K m : ℕ) : γs s K 0 m = if K = m then 1 else 0 := by
  unfold γs
  by_cases h : K = m
  · subst h; simp
  · by_cases h' : K ≤ m
    · rw [if_pos h', if_neg h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rw [if_neg h', if_neg h]

lemma Gc_split (m n : ℕ) : Gc m n = (if m = n then gw m else 0) + Pgram m n := by
  unfold Gc Pgram
  rw [sum_congr rfl fun K _ => sum_range_succ' _ K, sum_add_distrib, add_comm]
  congr 1
  simp only [γs_zero_right, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [sum_eq_single m]
  · by_cases h : m = n
    · subst h; simp
    · simp [h]
  · intro K _ hK; simp [hK]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self m)) h

lemma gw_shift (i : ℕ) : gw (i + 3) = Dz i := by
  simp only [gw, if_pos (show 2 ≤ i + 3 by omega), Dz]
  push_cast; ring

/-- **The relation `O = E + P`** (paper, proof of Theorem B):
`O_{i+3,j+3} = D_{i+2} δ_ij + W_{i+2,j+2} + P_{i+3,j+3}`, i.e. `O_mn = E_{m-1,n-1} + P_mn` -/
theorem Ocoef_shift (i j : ℕ) :
    Ocoef (i + 3) (j + 3) = (if i = j then Dz i else 0) + Wz i j + Pgram (i + 3) (j + 3) := by
  unfold Ocoef
  rw [Pc_eq_zero (by omega), Gc_split]
  have hW : Wx (i + 3) (j + 3) = Wz i j := rfl
  rw [hW]
  by_cases h : i = j
  · subst h; rw [if_pos rfl, if_pos rfl, gw_shift]; ring
  · rw [if_neg (by omega), if_neg h]; ring

lemma Pgram_eq_range (m n R : ℕ) (hR : m < R) :
    Pgram m n = ∑ K ∈ range R, ∑ i ∈ range K,
      gw K * (K.choose (i + 1) : ℝ) * γs (-1) K (i + 1) m * γs (-1) K (i + 1) n := by
  unfold Pgram
  apply sum_subset (range_subset_range.mpr (by omega))
  intro K _ hK
  rw [mem_range, not_lt] at hK
  exact sum_eq_zero fun i _ => by rw [γs_of_lt (show m < K by omega)]; ring

/-- a quadratic form with a Gram matrix `Σ_k c_k g_k g_kᵀ` is a weighted sum of squares -/
lemma qf_gram {ι : Type*} (N : ℕ) (S : Finset ι) (c : ι → ℝ) (g : ι → ℕ → ℝ) (v : ℕ → ℝ) :
    ∑ a ∈ range N, ∑ b ∈ range N, v a * (∑ k ∈ S, c k * g k a * g k b) * v b
      = ∑ k ∈ S, c k * (∑ a ∈ range N, v a * g k a) ^ 2 := by
  have lhs : ∀ a b, v a * (∑ k ∈ S, c k * g k a * g k b) * v b
      = ∑ k ∈ S, c k * (v a * g k a) * (v b * g k b) := by
    intro a b; rw [mul_sum, sum_mul]; refine sum_congr rfl fun k _ => ?_; ring
  simp_rw [lhs]
  have rhs : ∀ k, c k * (∑ a ∈ range N, v a * g k a) ^ 2
      = ∑ a ∈ range N, ∑ b ∈ range N, c k * (v a * g k a) * (v b * g k b) := by
    intro k; rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_; rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_; ring
  simp_rw [rhs]
  rw [sum_congr rfl fun a _ => sum_comm]
  exact sum_comm

lemma Pgram_qf_nonneg (N : ℕ) (v : ℕ → ℝ) :
    0 ≤ ∑ a ∈ range N, ∑ b ∈ range N, v a * Pgram (a + 3) (b + 3) * v b := by
  set S := (range (N + 3)).sigma fun K => range K
  set c : (Σ _ : ℕ, ℕ) → ℝ := fun z => gw z.1 * (z.1.choose (z.2 + 1) : ℝ)
  set g : (Σ _ : ℕ, ℕ) → ℕ → ℝ := fun z a => γs (-1) z.1 (z.2 + 1) (a + 3)
  have hP : ∀ a ∈ range N, ∀ b, Pgram (a + 3) (b + 3) = ∑ z ∈ S, c z * g z a * g z b := by
    intro a ha b
    rw [Pgram_eq_range (a + 3) (b + 3) (N + 3) (by have := mem_range.mp ha; omega), sum_sigma]
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b _ => by rw [hP a ha b], qf_gram]
  exact sum_nonneg fun z _ => mul_nonneg (mul_nonneg (gw_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)

/-- `section_coercive` for every size `N` (pad `v` by zeros up to `N + 38`) -/
lemma E_section_coercive (N : ℕ) (v : ℕ → ℝ) :
    49 / 100 * ∑ i ∈ range N, Dz i * v i ^ 2 ≤
      ∑ i ∈ range N, Dz i * v i ^ 2 + ∑ i ∈ range N, ∑ j ∈ range N, v i * Wz i j * v j := by
  set w : ℕ → ℝ := fun i => if i < N then v i else 0 with hw
  have h := section_coercive (N + 38) (by omega) w
  have hsub : range N ⊆ range (N + 38) := range_subset_range.mpr (by omega)
  have e1 : ∑ i ∈ range (N + 38), Dz i * w i ^ 2 = ∑ i ∈ range N, Dz i * v i ^ 2 := by
    rw [← sum_subset hsub fun i _ hi => by
      rw [mem_range, not_lt] at hi; simp [hw, show ¬ i < N by omega]]
    exact sum_congr rfl fun i hi => by simp [hw, mem_range.mp hi]
  have e2 : ∑ i ∈ range (N + 38), ∑ j ∈ range (N + 38), w i * Wz i j * w j
      = ∑ i ∈ range N, ∑ j ∈ range N, v i * Wz i j * v j := by
    rw [← sum_subset hsub fun i _ hi => by
      rw [mem_range, not_lt] at hi
      exact sum_eq_zero fun j _ => by simp [hw, show ¬ i < N by omega]]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_subset hsub fun j _ hj => by
      rw [mem_range, not_lt] at hj; simp [hw, show ¬ j < N by omega]]
    exact sum_congr rfl fun j hj => by simp [hw, mem_range.mp hi, mem_range.mp hj]
  rw [e1, e2] at h
  exact h

/-- **Coercivity of every section of `[O_mn]_{m,n ≥ 3}`** -/
theorem Ocoef_section_coercive (N : ℕ) (v : ℕ → ℝ) :
    49 / 100 * ∑ i ∈ range N, Dz i * v i ^ 2 ≤
      ∑ i ∈ range N, ∑ j ∈ range N, v i * Ocoef (i + 3) (j + 3) * v j := by
  have split : ∀ i j, v i * Ocoef (i + 3) (j + 3) * v j
      = (if i = j then Dz i * v i ^ 2 else 0) + v i * Wz i j * v j
        + v i * Pgram (i + 3) (j + 3) * v j := by
    intro i j; rw [Ocoef_shift]; split_ifs with h
    · subst h; ring
    · ring
  simp_rw [split, sum_add_distrib]
  have hdiag : ∑ i ∈ range N, ∑ j ∈ range N, (if i = j then Dz i * v i ^ 2 else 0)
      = ∑ i ∈ range N, Dz i * v i ^ 2 :=
    sum_congr rfl fun i hi => by rw [sum_ite_eq, if_pos hi]
  rw [hdiag]
  linarith [E_section_coercive N v, Pgram_qf_nonneg N v]

/-- the quadratic form of every section is strictly positive at nonzero vectors -/
theorem Ocoef_section_pos (N : ℕ) (v : ℕ → ℝ) (hv : ∃ i < N, v i ≠ 0) :
    0 < ∑ i ∈ range N, ∑ j ∈ range N, v i * Ocoef (i + 3) (j + 3) * v j := by
  obtain ⟨i, hi, hvi⟩ := hv
  have hD : 0 < ∑ i ∈ range N, Dz i * v i ^ 2 := by
    refine sum_pos' (fun j _ => by unfold Dz; positivity) ⟨i, mem_range.mpr hi, ?_⟩
    have : 0 < Dz i := by unfold Dz; positivity
    positivity
  linarith [Ocoef_section_coercive N v]

/-- the section `[O_mn]_{3 ≤ m,n ≤ L}`, as a matrix indexed by `Fin (L - 2)` (`m = i + 3`) -/
def liuSection (O : ℕ → ℕ → ℝ) (L : ℕ) : Matrix (Fin (L - 2)) (Fin (L - 2)) ℝ :=
  Matrix.of fun i j => O (i + 3) (j + 3)

/-- **Theorem B.** If `O` is the array of Taylor coefficients at the origin of the integrand of
Liu's (78), then for every `L ≥ 3` the matrix `[O_mn]_{3 ≤ m,n ≤ L}` is positive definite. -/
theorem theoremB {O : ℕ → ℕ → ℝ} (hO : HasTaylorCoeffs Omega O) (L : ℕ) (_hL : 3 ≤ L) :
    (liuSection O L).PosDef := by
  rw [taylorCoeffs_Omega_eq hO]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp [liuSection, Matrix.conjTranspose_apply, Ocoef_symm]
  · set v : ℕ → ℝ := fun k => if h : k < L - 2 then x ⟨k, h⟩ else 0 with hv
    have hxv : ∀ i : Fin (L - 2), x i = v i := fun i => by simp [hv, i.isLt]
    have inner : ∀ i : ℕ, ∑ j : Fin (L - 2), Ocoef (i + 3) (↑j + 3) * v ↑j
        = ∑ j ∈ range (L - 2), Ocoef (i + 3) (j + 3) * v j :=
      fun i => Fin.sum_univ_eq_sum_range (fun j => Ocoef (i + 3) (j + 3) * v j) (L - 2)
    have hq : star x ⬝ᵥ (liuSection Ocoef L *ᵥ x)
        = ∑ i ∈ range (L - 2), ∑ j ∈ range (L - 2), v i * Ocoef (i + 3) (j + 3) * v j := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, liuSection, Matrix.of_apply, hxv]
      simp only [inner]
      rw [Fin.sum_univ_eq_sum_range
        (fun i => v i * ∑ j ∈ range (L - 2), Ocoef (i + 3) (j + 3) * v j) (L - 2)]
      exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [hq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Ocoef_section_pos (L - 2) v ⟨i, i.isLt, by rw [← hxv]; exact hi⟩

/-- **Theorem B, principal submatrices.** For every finite set `S` of indices `≥ 3`, the principal
submatrix `[O_mn]_{m,n ∈ S}` is positive definite. -/
theorem theoremB_principal {O : ℕ → ℕ → ℝ} (hO : HasTaylorCoeffs Omega O) (S : Finset ℕ)
    (hS : ∀ m ∈ S, 3 ≤ m) : (Matrix.of fun i j : S => O i j).PosDef := by
  set L := S.sup id + 3
  have hmem : ∀ m : S, (m : ℕ) - 3 < L - 2 := by
    intro m
    have := Finset.le_sup (f := id) m.2
    simp only [id] at this
    omega
  set e : S → Fin (L - 2) := fun m => ⟨(m : ℕ) - 3, hmem m⟩
  have he : Function.Injective e := by
    intro a b hab
    have h := congrArg Fin.val hab
    simp only [e] at h
    have := hS a a.2; have := hS b b.2
    exact Subtype.ext (by omega)
  have hsub : (liuSection O L).submatrix e e = Matrix.of fun i j : S => O i j := by
    ext a b
    simp only [Matrix.submatrix_apply, liuSection, Matrix.of_apply, e]
    have := hS a a.2; have := hS b b.2
    congr 1 <;> omega
  rw [← hsub]
  exact (theoremB hO L (by omega)).submatrix he

end

end Liu
