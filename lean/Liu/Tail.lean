import Liu.HeadPSD
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Tail estimate and gluing

* `section_coercive`: for every `N ≥ 38` and every `v`,
  `Σ_{i<N} D_{i+2} v_i² + Σ_{i,j<N} W_{i+2,j+2} v_i v_j ≥ (49/100) Σ_{i<N} D_{i+2} v_i²`
  (head from `head_psd`, which keeps `1/2` of the head diagonal; all other entries are absorbed by
  `1/100` of the head diagonal and `51/100` of the tail diagonal via
  `|W_{i+2,j+2}| ≤ 2 κ^i (5/7)^j` and `2|xy| ≤ x² + y²`).  `section_psd` is the case `≥ 0`.
* `tendsto_sections`: for bounded `v`, the sections converge to the infinite form
  `Σ' D_{i+2} v_i² + Σ'_i v_i Σ'_j W_{i+2,j+2} v_j`.
* `inf_form_nonneg`, `inf_form_coercive`: the infinite form is `≥ 0`, and
  `≥ (49/100) Σ' D_{i+2} v_i²`.
-/

namespace Liu
open Real Finset Filter Topology

noncomputable section

/-- off-head indicator -/
def out (i j : ℕ) : Prop := ¬(i < 38 ∧ j < 38)

instance (i j : ℕ) : Decidable (out i j) := by unfold out; infer_instance

def rowS (N i : ℕ) : ℝ := ∑ j ∈ range N, if out i j then |Wz i j| else 0
def colS (N j : ℕ) : ℝ := ∑ i ∈ range N, if out i j then |Wz i j| else 0

lemma geom_b (N : ℕ) : ∑ j ∈ range N, (5 / 7 : ℝ) ^ j ≤ 7 / 2 := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) (x := (5 / 7 : ℝ)) (by norm_num) (by norm_num)
  rw [← range_eq_Ico] at this; norm_num at this ⊢; linarith

lemma geom_κ (N : ℕ) : ∑ j ∈ range N, κ ^ j ≤ 17 / 5 := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) (x := κ) (by norm_num [κ]) (by norm_num [κ])
  rw [← range_eq_Ico] at this; norm_num [κ] at this ⊢; linarith

lemma sum_ite_ge (N : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ j ∈ range N, (if 38 ≤ j then f j else 0) ≤ ∑ j ∈ Ico 38 N, f j := by
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hf j)
  intro j hj; simp at hj ⊢; omega

lemma rowS_le (N i : ℕ) :
    rowS N i ≤ if i < 38 then 7 * κ ^ i * (5 / 7 : ℝ) ^ 38 else 7 * κ ^ i := by
  unfold rowS
  have hκ : 0 ≤ κ ^ i := by unfold κ; positivity
  split_ifs with hi
  · calc ∑ j ∈ range N, (if out i j then |Wz i j| else 0)
        ≤ ∑ j ∈ range N, (if 38 ≤ j then 2 * κ ^ i * (5 / 7 : ℝ) ^ j else 0) := by
          apply sum_le_sum; intro j _
          by_cases hj : 38 ≤ j
          · rw [if_pos (by unfold out; omega), if_pos hj]
            exact Wz_abs_le i j
          · rw [if_neg (by unfold out; omega), if_neg hj]
      _ ≤ ∑ j ∈ Ico 38 N, 2 * κ ^ i * (5 / 7 : ℝ) ^ j := sum_ite_ge N _ (fun j => by positivity)
      _ ≤ 2 * κ ^ i * ((5 / 7 : ℝ) ^ 38 / (1 - 5 / 7)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num))
            (by positivity)
      _ = 7 * κ ^ i * (5 / 7 : ℝ) ^ 38 := by ring
  · calc ∑ j ∈ range N, (if out i j then |Wz i j| else 0)
        ≤ ∑ j ∈ range N, 2 * κ ^ i * (5 / 7 : ℝ) ^ j := by
          apply sum_le_sum; intro j _
          rw [if_pos (by unfold out; omega)]
          exact Wz_abs_le i j
      _ ≤ 7 * κ ^ i := by
          rw [← mul_sum]
          have := geom_b N
          nlinarith

lemma colS_le (N j : ℕ) :
    colS N j ≤ if j < 38 then 34 / 5 * κ ^ 38 * (5 / 7 : ℝ) ^ j else 34 / 5 * (5 / 7 : ℝ) ^ j := by
  unfold colS
  have hb : 0 ≤ (5 / 7 : ℝ) ^ j := by positivity
  split_ifs with hj
  · calc ∑ i ∈ range N, (if out i j then |Wz i j| else 0)
        ≤ ∑ i ∈ range N, (if 38 ≤ i then 2 * (5 / 7 : ℝ) ^ j * κ ^ i else 0) := by
          apply sum_le_sum; intro i _
          by_cases hi : 38 ≤ i
          · rw [if_pos (by unfold out; omega), if_pos hi]
            have := Wz_abs_le i j; linarith
          · rw [if_neg (by unfold out; omega), if_neg hi]
      _ ≤ ∑ i ∈ Ico 38 N, 2 * (5 / 7 : ℝ) ^ j * κ ^ i :=
          sum_ite_ge N _ (fun i => by unfold κ; positivity)
      _ ≤ 2 * (5 / 7 : ℝ) ^ j * (κ ^ 38 / (1 - κ)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (geom_sum_Ico_le_of_lt_one (by norm_num [κ]) (by norm_num [κ])) (by positivity)
      _ = 34 / 5 * κ ^ 38 * (5 / 7 : ℝ) ^ j := by unfold κ; ring
  · calc ∑ i ∈ range N, (if out i j then |Wz i j| else 0)
        ≤ ∑ i ∈ range N, 2 * (5 / 7 : ℝ) ^ j * κ ^ i := by
          apply sum_le_sum; intro i _
          rw [if_pos (by unfold out; omega)]
          have := Wz_abs_le i j; linarith
      _ ≤ 34 / 5 * (5 / 7 : ℝ) ^ j := by
          rw [← mul_sum]
          have := geom_κ N
          nlinarith

lemma mono_κ (d : ℕ) :
    (((38 + d : ℕ) : ℝ) + 2) * (((38 + d : ℕ) : ℝ) + 3) * κ ^ (38 + d) ≤ 1640 * κ ^ 38 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hκ : 0 ≤ κ ^ (38 + d) := by unfold κ; positivity
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc (((38 + (d + 1) : ℕ) : ℝ) + 2) * (((38 + (d + 1) : ℕ) : ℝ) + 3) * κ ^ (38 + (d + 1))
        = ((d : ℝ) + 41) * ((d : ℝ) + 42) * (12 / 17) * κ ^ (38 + d) := by
          push_cast; rw [show 38 + (d + 1) = 38 + d + 1 by ring, pow_succ]; unfold κ; ring
      _ ≤ ((d : ℝ) + 40) * ((d : ℝ) + 41) * κ ^ (38 + d) := by
          apply mul_le_mul_of_nonneg_right _ hκ; nlinarith
      _ = (((38 + d : ℕ) : ℝ) + 2) * (((38 + d : ℕ) : ℝ) + 3) * κ ^ (38 + d) := by push_cast; ring
      _ ≤ 1640 * κ ^ 38 := ih

lemma mono_b (d : ℕ) :
    (((38 + d : ℕ) : ℝ) + 2) * (((38 + d : ℕ) : ℝ) + 3) * (5 / 7 : ℝ) ^ (38 + d) ≤
      1640 * (5 / 7 : ℝ) ^ 38 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hb : 0 ≤ (5 / 7 : ℝ) ^ (38 + d) := by positivity
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc (((38 + (d + 1) : ℕ) : ℝ) + 2) * (((38 + (d + 1) : ℕ) : ℝ) + 3) * (5 / 7 : ℝ) ^ (38 + (d + 1))
        = ((d : ℝ) + 41) * ((d : ℝ) + 42) * (5 / 7) * (5 / 7 : ℝ) ^ (38 + d) := by
          push_cast; rw [show 38 + (d + 1) = 38 + d + 1 by ring, pow_succ]; ring
      _ ≤ ((d : ℝ) + 40) * ((d : ℝ) + 41) * (5 / 7 : ℝ) ^ (38 + d) := by
          apply mul_le_mul_of_nonneg_right _ hb; nlinarith
      _ = (((38 + d : ℕ) : ℝ) + 2) * (((38 + d : ℕ) : ℝ) + 3) * (5 / 7 : ℝ) ^ (38 + d) := by
          push_cast; ring
      _ ≤ 1640 * (5 / 7 : ℝ) ^ 38 := ih

/-- the head rows of the refined bounds, checked index by index -/
lemma head_row_num (i : ℕ) (hi : i < 38) :
    ((i : ℝ) + 2) * ((i : ℝ) + 3) * (7 * κ ^ i * (5 / 7 : ℝ) ^ 38 + 34 / 5 * κ ^ 38 * (5 / 7 : ℝ) ^ i)
      ≤ 1 / 50 := by
  interval_cases i <;> norm_num [κ]

/-- the row/column sums are absorbed by the diagonal: by `1/50` of it on the head rows, by all of
it on the tail rows -/
lemma absorb (N i : ℕ) :
    rowS N i + colS N i ≤ if i < 38 then Dz i / 50 else Dz i := by
  have hr := rowS_le N i
  have hc := colS_le N i
  unfold Dz
  split_ifs at hr hc ⊢ with hi
  · have hpos : (0 : ℝ) < ((i : ℝ) + 2) * ((i : ℝ) + 3) := by positivity
    have hnum := head_row_num i hi
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith
  · obtain ⟨d, rfl⟩ : ∃ d, i = 38 + d := ⟨i - 38, by omega⟩
    have h1 := mono_κ d
    have h2 := mono_b d
    have hpos : (0 : ℝ) < (((38 + d : ℕ) : ℝ) + 2) * (((38 + d : ℕ) : ℝ) + 3) := by positivity
    rw [le_div_iff₀ hpos]
    have hnum : 1640 * (7 * κ ^ 38 + 34 / 5 * (5 / 7 : ℝ) ^ 38) ≤ 1 := by norm_num [κ]
    nlinarith

lemma amgm (w x y : ℝ) : -(|w| * ((x ^ 2 + y ^ 2) / 2)) ≤ x * w * y := by
  have h1 : |x| * |y| ≤ (x ^ 2 + y ^ 2) / 2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have h2 := neg_abs_le (x * w * y)
  rw [abs_mul, abs_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg w)
  nlinarith [abs_nonneg w, abs_nonneg x, abs_nonneg y]

lemma sum_range_ite_lt (N : ℕ) (hN : 38 ≤ N) (g : ℕ → ℝ) :
    ∑ i ∈ range N, (if i < 38 then g i else 0) = ∑ i ∈ range 38, g i := by
  rw [← sum_filter]
  congr 1
  ext i; simp; omega

/-- **coercive finite sections**: every section `N ≥ 38` of `(D_m δ_mn + W_mn)_{m,n ≥ 2}` is
bounded below by `49/100` of its diagonal -/
theorem section_coercive (N : ℕ) (hN : 38 ≤ N) (v : ℕ → ℝ) :
    49 / 100 * ∑ i ∈ range N, Dz i * v i ^ 2 ≤
      ∑ i ∈ range N, Dz i * v i ^ 2 + ∑ i ∈ range N, ∑ j ∈ range N, v i * Wz i j * v j := by
  -- split the double sum into head and off-head parts
  have hsplit : ∑ i ∈ range N, ∑ j ∈ range N, v i * Wz i j * v j =
      ∑ i ∈ range 38, ∑ j ∈ range 38, v i * Wz i j * v j +
        ∑ i ∈ range N, ∑ j ∈ range N, (if out i j then v i * Wz i j * v j else 0) := by
    have e : ∀ i j, v i * Wz i j * v j = (if i < 38 then (if j < 38 then v i * Wz i j * v j else 0) else 0)
        + (if out i j then v i * Wz i j * v j else 0) := by
      intro i j; unfold out; split_ifs <;> simp_all
    rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j]
    simp only [sum_add_distrib]
    congr 1
    have inner : ∀ i, ∑ j ∈ range N, (if i < 38 then (if j < 38 then v i * Wz i j * v j else 0) else 0)
        = if i < 38 then ∑ j ∈ range 38, v i * Wz i j * v j else 0 := by
      intro i
      split_ifs
      · exact sum_range_ite_lt N hN _
      · simp
    rw [sum_congr rfl fun i _ => inner i, sum_range_ite_lt N hN]
  -- head
  have hhead := head_psd v
  have hdiag : ∑ i ∈ range 38, ∑ j ∈ range 38, v i * ((if i = j then Dz i / 2 else 0) + Wz i j) * v j =
      ∑ i ∈ range 38, Dz i / 2 * v i ^ 2 + ∑ i ∈ range 38, ∑ j ∈ range 38, v i * Wz i j * v j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e : ∀ j, v i * ((if i = j then Dz i / 2 else 0) + Wz i j) * v j =
        (if i = j then v i * (Dz i / 2) * v j else 0) + v i * Wz i j * v j := by
      intro j; split_ifs <;> ring
    rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_ite_eq, if_pos hi]
    ring
  rw [hdiag] at hhead
  -- off-head part
  have hoff : -(∑ i ∈ range N, v i ^ 2 * ((rowS N i + colS N i) / 2)) ≤
      ∑ i ∈ range N, ∑ j ∈ range N, (if out i j then v i * Wz i j * v j else 0) := by
    have hlow : ∀ i j, (if out i j then -(|Wz i j| * ((v i ^ 2 + v j ^ 2) / 2)) else 0) ≤
        (if out i j then v i * Wz i j * v j else 0) := by
      intro i j; split_ifs
      · exact amgm _ _ _
      · exact le_refl _
    refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => sum_le_sum fun j _ => hlow i j)
    have e : ∀ i j, (if out i j then -(|Wz i j| * ((v i ^ 2 + v j ^ 2) / 2)) else (0 : ℝ)) =
        -(v i ^ 2 / 2 * (if out i j then |Wz i j| else 0)) -
          v j ^ 2 / 2 * (if out i j then |Wz i j| else 0) := by
      intro i j; split_ifs <;> ring
    simp_rw [e, sum_sub_distrib, sum_neg_distrib]
    rw [sum_comm (f := fun i j => v j ^ 2 / 2 * (if out i j then |Wz i j| else 0))]
    simp_rw [← mul_sum]
    have e2 : ∀ x, v x ^ 2 * ((rowS N x + colS N x) / 2) =
        v x ^ 2 / 2 * rowS N x + v x ^ 2 / 2 * colS N x := fun x => by ring
    rw [sum_congr rfl fun x _ => e2 x, sum_add_distrib]
    unfold rowS colS
    ring
  -- absorb
  have habs : ∑ i ∈ range N, v i ^ 2 * ((rowS N i + colS N i) / 2) ≤
      51 / 100 * ∑ i ∈ range N, Dz i * v i ^ 2 - ∑ i ∈ range 38, Dz i / 2 * v i ^ 2 := by
    rw [← sum_range_ite_lt N hN, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum; intro i _
    have h := absorb N i
    have hv := sq_nonneg (v i)
    have hDz : 0 ≤ Dz i := by unfold Dz; positivity
    split_ifs at h ⊢
    · nlinarith
    · nlinarith
  rw [hsplit]
  linarith

/-- **finite sections**: every section `N ≥ 38` of `(D_m δ_mn + W_mn)_{m,n ≥ 2}` is PSD -/
theorem section_psd (N : ℕ) (hN : 38 ≤ N) (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range N, Dz i * v i ^ 2 + ∑ i ∈ range N, ∑ j ∈ range N, v i * Wz i j * v j := by
  have hD : 0 ≤ ∑ i ∈ range N, Dz i * v i ^ 2 :=
    sum_nonneg fun i _ => by unfold Dz; positivity
  linarith [section_coercive N hN v]

lemma Dz_summable : Summable Dz := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine Summable.of_nonneg_of_le (fun i => by unfold Dz; positivity) (fun i => ?_) h
  unfold Dz
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  nlinarith

lemma geom_hasSum_b : HasSum (fun j : ℕ => (5 / 7 : ℝ) ^ j) (7 / 2) := by
  have := hasSum_geometric_of_lt_one (r := (5 / 7 : ℝ)) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

lemma summable_Dz_sq (v : ℕ → ℝ) (V : ℝ) (hv : ∀ i, |v i| ≤ V) :
    Summable (fun i => Dz i * v i ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => by unfold Dz; positivity) (fun i => ?_)
    (Dz_summable.mul_right (V ^ 2))
  have : 0 ≤ Dz i := by unfold Dz; positivity
  have hsq : v i ^ 2 ≤ V ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  exact mul_le_mul_of_nonneg_left hsq this

/-- for bounded `v`, the sections converge to the infinite form
`Σ' D_{i+2} v_i² + Σ'_i v_i Σ'_j W_{i+2,j+2} v_j` -/
theorem tendsto_sections (v : ℕ → ℝ) (V : ℝ) (hv : ∀ i, |v i| ≤ V) :
    Tendsto (fun N => ∑ i ∈ range N, Dz i * v i ^ 2 +
        ∑ i ∈ range N, ∑ j ∈ range N, v i * Wz i j * v j) atTop
      (𝓝 (∑' i, Dz i * v i ^ 2 + ∑' i, v i * ∑' j, Wz i j * v j)) := by
  have hV : 0 ≤ V := (abs_nonneg _).trans (hv 0)
  have hD := summable_Dz_sq v V hv
  have hWv : ∀ i j, |Wz i j * v j| ≤ 2 * κ ^ i * V * (5 / 7 : ℝ) ^ j := by
    intro i j
    rw [abs_mul]
    have h1 := Wz_abs_le i j
    have h2 := hv j
    have : 0 ≤ (5 / 7 : ℝ) ^ j := by positivity
    have : 0 ≤ κ ^ i := by unfold κ; positivity
    calc |Wz i j| * |v j| ≤ (2 * κ ^ i * (5 / 7) ^ j) * V :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 2 * κ ^ i * V * (5 / 7 : ℝ) ^ j := by ring
  have hin : ∀ i, Summable (fun j => Wz i j * v j) := fun i =>
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 7)
      (by norm_num)).mul_left (2 * κ ^ i * V)) fun j => by rw [Real.norm_eq_abs]; exact hWv i j
  set u := fun i => ∑' j, Wz i j * v j with hu_def
  have hu : ∀ i, |u i| ≤ 7 * V * κ ^ i := by
    intro i
    have := tsum_of_norm_bounded (geom_hasSum_b.mul_left (2 * κ ^ i * V))
      (fun j => by rw [Real.norm_eq_abs]; exact hWv i j)
    rw [Real.norm_eq_abs] at this
    linarith
  have hvu : Summable (fun i => v i * u i) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num [κ] : (0 : ℝ) ≤ κ)
      (by norm_num [κ])).mul_left (7 * V * V)) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |v i| * |u i| ≤ V * (7 * V * κ ^ i) := mul_le_mul (hv i) (hu i) (abs_nonneg _) hV
      _ = 7 * V * V * κ ^ i := by ring
  -- tail of the inner sums
  have htail : ∀ i N, |u i - ∑ j ∈ range N, Wz i j * v j| ≤ 7 * V * κ ^ i * (5 / 7 : ℝ) ^ N := by
    intro i N
    have e := (hin i).sum_add_tsum_nat_add N
    have : u i - ∑ j ∈ range N, Wz i j * v j = ∑' j, Wz i (j + N) * v (j + N) := by
      rw [hu_def]; simp only; linarith
    rw [this]
    have hb := tsum_of_norm_bounded (geom_hasSum_b.mul_left (2 * κ ^ i * V * (5 / 7 : ℝ) ^ N))
      (fun j => by
        rw [Real.norm_eq_abs]
        calc |Wz i (j + N) * v (j + N)| ≤ 2 * κ ^ i * V * (5 / 7 : ℝ) ^ (j + N) := hWv i (j + N)
          _ = 2 * κ ^ i * V * (5 / 7 : ℝ) ^ N * (5 / 7 : ℝ) ^ j := by rw [pow_add]; ring)
    rw [Real.norm_eq_abs] at hb
    linarith
  -- the sections and their limit
  set err := fun N => ∑ i ∈ range N, v i * (u i - ∑ j ∈ range N, Wz i j * v j) with herr
  have hQ : ∀ N, ∑ i ∈ range N, Dz i * v i ^ 2 + ∑ i ∈ range N, ∑ j ∈ range N, v i * Wz i j * v j =
      ∑ i ∈ range N, Dz i * v i ^ 2 + ∑ i ∈ range N, v i * u i - err N := by
    intro N
    rw [herr]; simp only
    rw [add_sub_assoc, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sub, mul_sum, sub_sub_cancel]
    exact sum_congr rfl fun j _ => by ring
  have herr_le : ∀ N, |err N| ≤ 119 / 5 * V ^ 2 * (5 / 7 : ℝ) ^ N := by
    intro N
    rw [herr]; simp only
    calc |∑ i ∈ range N, v i * (u i - ∑ j ∈ range N, Wz i j * v j)|
        ≤ ∑ i ∈ range N, |v i * (u i - ∑ j ∈ range N, Wz i j * v j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range N, 7 * V ^ 2 * (5 / 7 : ℝ) ^ N * κ ^ i := by
          apply sum_le_sum; intro i _
          rw [abs_mul]
          calc |v i| * |u i - ∑ j ∈ range N, Wz i j * v j|
              ≤ V * (7 * V * κ ^ i * (5 / 7 : ℝ) ^ N) :=
                mul_le_mul (hv i) (htail i N) (abs_nonneg _) hV
            _ = 7 * V ^ 2 * (5 / 7 : ℝ) ^ N * κ ^ i := by ring
      _ = 7 * V ^ 2 * (5 / 7 : ℝ) ^ N * ∑ i ∈ range N, κ ^ i := by rw [mul_sum]
      _ ≤ 7 * V ^ 2 * (5 / 7 : ℝ) ^ N * (17 / 5) :=
          mul_le_mul_of_nonneg_left (geom_κ N) (by positivity)
      _ = 119 / 5 * V ^ 2 * (5 / 7 : ℝ) ^ N := by ring
  have herr0 : Tendsto err atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 7)
      (by norm_num)).const_mul (119 / 5 * V ^ 2)
    rw [mul_zero] at this
    exact squeeze_zero_norm (fun N => (Real.norm_eq_abs _).le.trans (herr_le N)) this
  have hlim : Tendsto (fun N => ∑ i ∈ range N, Dz i * v i ^ 2 + ∑ i ∈ range N, v i * u i - err N)
      atTop (𝓝 (∑' i, Dz i * v i ^ 2 + ∑' i, v i * u i - 0)) :=
    (hD.tendsto_sum_tsum_nat.add hvu.tendsto_sum_tsum_nat).sub herr0
  rw [sub_zero] at hlim
  exact hlim.congr fun N => (hQ N).symm

/-- **the infinite form**: for every bounded `v`,
`Σ' D_{i+2} v_i² + Σ'_i v_i Σ'_j W_{i+2,j+2} v_j ≥ 0` -/
theorem inf_form_nonneg (v : ℕ → ℝ) (V : ℝ) (hv : ∀ i, |v i| ≤ V) :
    0 ≤ ∑' i, Dz i * v i ^ 2 + ∑' i, v i * ∑' j, Wz i j * v j :=
  ge_of_tendsto (tendsto_sections v V hv) (eventually_atTop.2 ⟨38, fun N hN => section_psd N hN v⟩)

/-- **the infinite form is coercive**: for every bounded `v`,
`Σ' D_{i+2} v_i² + Σ'_i v_i Σ'_j W_{i+2,j+2} v_j ≥ (49/100) Σ' D_{i+2} v_i²` -/
theorem inf_form_coercive (v : ℕ → ℝ) (V : ℝ) (hv : ∀ i, |v i| ≤ V) :
    49 / 100 * ∑' i, Dz i * v i ^ 2 ≤ ∑' i, Dz i * v i ^ 2 + ∑' i, v i * ∑' j, Wz i j * v j :=
  le_of_tendsto_of_tendsto ((summable_Dz_sq v V hv).tendsto_sum_tsum_nat.const_mul (49 / 100))
    (tendsto_sections v V hv) (eventually_atTop.2 ⟨38, fun N hN => section_coercive N hN v⟩)

end

end Liu
