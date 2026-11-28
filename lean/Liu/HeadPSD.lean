import Liu.Head

/-!
# Head positive semidefiniteness, from `LiuHead.head_pd`

Indices are shifted: `i ↦ m = i + 2`.  `Dz i = D_{i+2} = 1/((i+2)(i+3))`, `Wz i j = W_{i+2,j+2}`.
-/

namespace Liu
open Real Finset

noncomputable section

def Dz (i : ℕ) : ℝ := 1 / (((i : ℝ) + 2) * ((i : ℝ) + 3))

/-- `c_m = m(m-1)(m+1) 2^m` at `m = i + 2` -/
def cc (i : ℕ) : ℝ := ((i : ℝ) + 2) * ((i : ℝ) + 1) * ((i : ℝ) + 3) * 2 ^ (i + 2)

lemma cc_pos (i : ℕ) : 0 < cc i := by unfold cc; positivity

/-- LiuHead's closed sum equals `2^(m+n-1) [b^n] (1-b)^m (2-b)^(1-m)` on the head range -/
lemma Nmn_eq_tc : ∀ k, k ≤ 38 → ∀ n, n ≤ 39 → (Nmn (k + 1) n : ℝ) = 2 ^ (k + n) * tc k n := by
  intro k
  induction k with
  | zero =>
    intro _ n hn
    rw [nmn_init n (by omega)]
    match n with
    | 0 => simp [tc]
    | 1 => simp [tc]
    | m + 2 => simp [tc]
  | succ k ih =>
    intro hk n
    induction n with
    | zero =>
      intro _
      rw [show k + 1 + 1 = k + 2 by ring, nmn_col0 k (by omega), ih (by omega) 0 (by omega)]
      simp only [tc]; ring
    | succ n ihn =>
      intro hn
      rw [show k + 1 + 1 = k + 2 by ring, nmn_rec k (by omega) n (by omega)]
      push_cast
      rw [show k + 2 = k + 1 + 1 by ring, ihn (by omega), ih (by omega) (n + 1) (by omega),
        ih (by omega) n (by omega)]
      simp only [tc]
      ring

lemma B_eq (i j : ℕ) (hi : i < 38) (hj : j < 38) :
    (B (i + 2) (j + 2) : ℝ) = cc i * cc j * ((if i = j then Dz i / 2 else 0) + Wz i j) := by
  have hN := Nmn_eq_tc (i + 1) (by omega) (j + 2) (by omega)
  simp only [B]
  rw [show j + 2 - 1 = j + 1 by omega, show i + 2 - 1 = i + 1 by omega,
    show 2 * (i + 2) - 1 = 2 * i + 3 by omega]
  simp only [add_left_inj]
  unfold Wz Wfull Dz cc
  push_cast
  rw [hN]
  split_ifs with h
  · subst h
    field_simp
    ring
  · field_simp
    ring

lemma ent_mat (i j : ℕ) (hi : i < 38) (hj : j < 38) : ent (mat 40) i j = (B (i + 2) (j + 2) : ℝ) := by
  simp [ent, mat, List.getElem?_range hi, List.getElem?_range hj]

lemma mat_sq : IsSq 38 (mat 40) := by
  refine ⟨by simp [mat], ?_⟩
  intro row h
  simp only [mat, List.mem_map] at h
  obtain ⟨i, _, rfl⟩ := h
  simp

lemma mat_sym : IsSym 38 (mat 40) := by
  intro i j hi hj
  rw [ent_mat i j hi hj, ent_mat j i hj hi]
  have h := List.all_eq_true.mp (List.all_eq_true.mp head_symm i (List.mem_range.mpr hi)) j
    (List.mem_range.mpr hj)
  simp only [beq_iff_eq] at h
  exact_mod_cast h

/-- **Head**: `((1/2) D_m δ_mn + W_mn)_{2 ≤ m,n < 40}` is positive semidefinite -/
theorem head_psd (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range 38, ∑ j ∈ range 38, v i * ((if i = j then Dz i / 2 else 0) + Wz i j) * v j := by
  have h := elim_psd 39 1 (mat 40) 38 one_pos mat_sq mat_sym head_pd (fun i => v i / cc i)
  unfold qf at h
  convert h using 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [ent_mat i j (mem_range.mp hi) (mem_range.mp hj), B_eq i j (mem_range.mp hi) (mem_range.mp hj)]
  have := cc_pos i
  have := cc_pos j
  field_simp

end

end Liu
