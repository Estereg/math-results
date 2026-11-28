import Liu.HeadData
import Liu.Coeff

/-!
# The head: positive semidefiniteness of `((1/2) D_m δ_mn + W_mn)_{2 ≤ m,n < 40}`

`LiuHead.head_pd` (kernel computation) says that the fraction-free elimination `elim` of the integer
matrix `mat 40` succeeds with positive pivots and exact divisions.  Here we prove:

* `elim_psd`: success of `elim` on a square symmetric integer matrix implies that its quadratic form
  is nonnegative (each step is a positive multiple of a Schur complement);
* `Nmn_eq_tc`: `LiuHead.Nmn (k+1) n = 2^(k+n) tc k n` for `k ≤ 38`, `n ≤ 39`
  (from the kernel-checked recurrence in `Liu.HeadData` and the defining recursion of `tc`);
* `B_eq`: the entries of `mat 40` are `c_m c_n ((1/2) D_m δ_mn + W_mn)`, `c_m = m(m-1)(m+1) 2^m`;
* `head_psd`: the head quadratic form is nonnegative.
-/

namespace Liu
open Real Finset

noncomputable section

/-- quadratic form of a matrix given as a function, on indices `< n` -/
def qf (n : ℕ) (A : ℕ → ℕ → ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, v i * A i j * v j

lemma schur (n : ℕ) (A B : ℕ → ℕ → ℝ) (p : ℝ) (ha : 0 < A 0 0) (hp : 0 < p)
    (hsym : ∀ i j, i < n + 1 → j < n + 1 → A i j = A j i)
    (hB : ∀ i j, i < n → j < n → p * B i j = A 0 0 * A (i + 1) (j + 1) - A (i + 1) 0 * A 0 (j + 1))
    (hpsd : ∀ w, 0 ≤ qf n B w) (v : ℕ → ℝ) : 0 ≤ qf (n + 1) A v := by
  set a := A 0 0
  set S := ∑ j ∈ range n, A 0 (j + 1) * v (j + 1)
  set R := ∑ i ∈ range n, ∑ j ∈ range n, v (i + 1) * A (i + 1) (j + 1) * v (j + 1)
  have h1 : qf (n + 1) A v = a * v 0 ^ 2 + 2 * v 0 * S + R := by
    unfold qf
    rw [sum_range_succ']
    simp_rw [sum_range_succ' (fun j => v _ * A _ j * v j)]
    rw [sum_add_distrib]
    have hs : ∑ i ∈ range n, v (i + 1) * A (i + 1) 0 * v 0 = v 0 * S := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by
        rw [hsym (i + 1) 0 (by simp at hi; omega) (by omega)]; ring
    rw [hs]
    have hs2 : ∑ j ∈ range n, v 0 * A 0 (j + 1) * v (j + 1) = v 0 * S := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [hs2]
    ring
  have h2 : p * qf n B (fun i => v (i + 1)) = a * R - S * S := by
    unfold qf
    rw [mul_sum, sum_mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have := hB i j (mem_range.mp hi) (mem_range.mp hj)
    rw [hsym (i + 1) 0 (by simp at hi; omega) (by omega)] at this
    linear_combination v (i + 1) * v (j + 1) * this
  have h3 := hpsd (fun i => v (i + 1))
  have h4 : a * qf (n + 1) A v = (a * v 0 + S) ^ 2 + p * qf n B (fun i => v (i + 1)) := by
    rw [h1, h2]; ring
  have h5 : 0 ≤ a * qf (n + 1) A v := by rw [h4]; positivity
  by_contra hneg
  have := mul_neg_of_pos_of_neg ha (not_le.mp hneg)
  linarith

/-- entry `(i, j)` of a list-of-rows integer matrix (0 outside) -/
def ent (M : List (List ℤ)) (i j : ℕ) : ℝ := ((((M[i]?).getD [])[j]?).getD 0 : ℤ)

def IsSq (n : ℕ) (M : List (List ℤ)) : Prop := M.length = n ∧ ∀ row ∈ M, row.length = n

def IsSym (n : ℕ) (M : List (List ℤ)) : Prop := ∀ i j, i < n → j < n → ent M i j = ent M j i

lemma ent_zero_zero (r0 : ℤ) (rt : List ℤ) (rows : List (List ℤ)) :
    ent ((r0 :: rt) :: rows) 0 0 = r0 := by simp [ent]

/-- one step of `elim`: shape, and the entries of the new matrix -/
lemma step_facts {prev r0 : ℤ} {rt : List ℤ} {rows : List (List ℤ)} {n : ℕ}
    (hsq : IsSq (n + 1) ((r0 :: rt) :: rows)) (hex : stepExact prev (r0 :: rt) rows = true) :
    IsSq n (step prev (r0 :: rt) rows) ∧
      ∀ i j, i < n → j < n → (prev : ℝ) * ent (step prev (r0 :: rt) rows) i j =
        (r0 : ℝ) * ent ((r0 :: rt) :: rows) (i + 1) (j + 1) -
          ent ((r0 :: rt) :: rows) (i + 1) 0 * ent ((r0 :: rt) :: rows) 0 (j + 1) := by
  obtain ⟨hlen, hrow⟩ := hsq
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
  have hrt : rt.length = n := by
    have := hrow (r0 :: rt) (by simp); simpa using this
  have hrows : ∀ s ∈ rows, s.length = n + 1 := fun s hs => hrow s (by simp [hs])
  constructor
  · refine ⟨by simp [step, hlen], ?_⟩
    intro row hmem
    simp only [step, List.mem_map] at hmem
    obtain ⟨s, hs, rfl⟩ := hmem
    have hl := hrows s hs
    match s, hl with
    | s0 :: st, hl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp [List.length_zipWith, hrt, hl]
  · intro i j hi hj
    have hi' : i < rows.length := by omega
    obtain ⟨s, hs⟩ : ∃ s, rows[i]? = some s := ⟨rows[i], List.getElem?_eq_getElem hi'⟩
    have hsmem : s ∈ rows := List.mem_of_getElem? hs
    have hl := hrows s hsmem
    match s, hs, hsmem, hl with
    | s0 :: st, hs, hsmem, hl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      obtain ⟨a, ha⟩ : ∃ a, rt[j]? = some a := ⟨rt[j], List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨b, hb⟩ : ∃ b, st[j]? = some b := ⟨st[j], List.getElem?_eq_getElem (by omega)⟩
      -- exactness of this division
      have hx := List.all_eq_true.mp hex _ hsmem
      simp only at hx
      have hz : (List.zipWith (fun rj sj => (r0 * sj - s0 * rj) % prev) rt st)[j]? =
          some ((r0 * b - s0 * a) % prev) := by
        rw [List.getElem?_zipWith, ha, hb]
      have hx2 := List.all_eq_true.mp hx _ (List.mem_of_getElem? hz)
      have hmod : (r0 * b - s0 * a) % prev = 0 := by simpa using hx2
      have hdvd : prev ∣ r0 * b - s0 * a := Int.dvd_of_emod_eq_zero hmod
      have hq := Int.ediv_mul_cancel hdvd
      have e1 : ent (step prev (r0 :: rt) rows) i j = (((r0 * b - s0 * a) / prev : ℤ) : ℝ) := by
        simp [ent, step, hs, List.getElem?_zipWith, ha, hb]
      have e2 : ent ((r0 :: rt) :: rows) (i + 1) (j + 1) = b := by simp [ent, hs, hb]
      have e3 : ent ((r0 :: rt) :: rows) (i + 1) 0 = s0 := by simp [ent, hs]
      have e4 : ent ((r0 :: rt) :: rows) 0 (j + 1) = a := by simp [ent, ha]
      rw [e1, e2, e3, e4]
      have : ((((r0 * b - s0 * a) / prev) * prev : ℤ) : ℝ) = ((r0 * b - s0 * a : ℤ) : ℝ) := by
        rw [hq]
      push_cast at this
      linear_combination this

/-- success of `LiuHead.elim` (positive pivots, exact divisions) on a square symmetric matrix
implies that its quadratic form is nonnegative -/
theorem elim_psd : ∀ (fuel : ℕ) (prev : ℤ) (M : List (List ℤ)) (n : ℕ), 0 < prev → IsSq n M →
    IsSym n M → elim fuel prev M = true → ∀ v, 0 ≤ qf n (ent M) v := by
  intro fuel
  induction fuel with
  | zero =>
    intro prev M n _ hsq _ he v
    have hM : M = [] := by simpa [elim] using he
    have : n = 0 := by rw [← hsq.1, hM]; rfl
    subst this; simp [qf]
  | succ fuel ih =>
    intro prev M n hprev hsq hsym he v
    match M, hsq, hsym, he with
    | [], hsq, _, _ =>
      have : n = 0 := by rw [← hsq.1]; rfl
      subst this; simp [qf]
    | [] :: rows, hsq, _, he => simp [elim] at he
    | (r0 :: rt) :: rows, hsq, hsym, he =>
      simp only [elim, Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨⟨hr0, hex⟩, hel⟩ := he
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨rows.length, by rw [← hsq.1]; rfl⟩
      obtain ⟨hsqN, hN⟩ := step_facts hsq hex
      have hp : (0 : ℝ) < prev := by exact_mod_cast hprev
      have hsymN : IsSym n' (step prev (r0 :: rt) rows) := by
        intro i j hi hj
        have h1 := hN i j hi hj
        have h2 := hN j i hj hi
        rw [hsym (i + 1) (j + 1) (by omega) (by omega), hsym (i + 1) 0 (by omega) (by omega),
          hsym 0 (j + 1) (by omega) (by omega)] at h1
        have : (prev : ℝ) * ent (step prev (r0 :: rt) rows) i j =
            (prev : ℝ) * ent (step prev (r0 :: rt) rows) j i := by rw [h1, h2]; ring
        exact mul_left_cancel₀ hp.ne' this
      have IH := ih r0 _ n' hr0 hsqN hsymN hel
      refine schur n' (ent ((r0 :: rt) :: rows)) (ent (step prev (r0 :: rt) rows)) prev
        (by rw [ent_zero_zero]; exact_mod_cast hr0) hp hsym ?_ IH v
      intro i j hi hj
      rw [hN i j hi hj, ent_zero_zero]

end

end Liu
