/-
Transfer principle for union-closed families with monotone weights.

For a finite type `α`, hypothesis `E α c` says that every non-degenerate probability law on
`2^α` whose marginals are all below `c` can be coupled with itself so that the union has strictly
larger entropy.  `transfer` shows that `E α c` (with `c ≤ 1`) forces the monotone-weighted
union-closed statement `W α c`.  The file also fixes the entropy vocabulary of the chain
(`eta`, `bin`, `ent`, `marg`, `unionLaw`) and proves Gibbs' inequality.

This file does not import any other file of the package.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset

namespace FranklG

/-! ### The functions `η` and `h` -/

/-- `η x = -x log x`, the entropy contribution of an atom of mass `x` (and `η 0 = 0`). -/
noncomputable def eta (x : ℝ) : ℝ := -(x * Real.log x)

/-- `η` is nonnegative on `[0, 1]`. -/
theorem eta_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ eta x :=
  neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1))

/-- Binary entropy (natural logarithm) `h p = η p + η (1 - p)`; `bin 0 = bin 1 = 0`.
This is the single definition of binary entropy used by every file of the chain. -/
noncomputable def bin (p : ℝ) : ℝ := eta p + eta (1 - p)

/-- `η` is positive on `(0, 1)`. -/
theorem eta_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < eta x :=
  neg_pos.2 (mul_neg_of_pos_of_neg h0 (Real.log_neg h0 h1))

/-! ### Gibbs' inequality -/

/-- Pointwise form of Gibbs' inequality: `η q + q log p ≤ p - q`, from `log t ≤ t - 1` at
`t = p / q`.  The hypothesis `0 < q → 0 < p` is absolute continuity at one point. -/
theorem eta_add_mul_log_le {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hqp : 0 < q → 0 < p) :
    eta q + q * Real.log p ≤ p - q := by
  rcases hq.eq_or_lt with rfl | hq'
  · simpa [eta] using hp
  · have hp' : 0 < p := hqp hq'
    have hlog : Real.log p - Real.log q ≤ p / q - 1 := by
      rw [← Real.log_div hp'.ne' hq'.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hp' hq')
    have hmul : q * (Real.log p - Real.log q) ≤ q * (p / q - 1) :=
      mul_le_mul_of_nonneg_left hlog hq
    have hcancel : q * (p / q - 1) = p - q := by field_simp
    unfold eta
    linarith

/-- **Gibbs' inequality.**  If `Q` and `P` are nonnegative, `P` has total mass at most that of
`Q` and `P` is positive wherever `Q` is, then `∑ η(Q i) ≤ -∑ Q i log (P i)`. -/
theorem gibbs {ι : Type} [Fintype ι] (Q P : ι → ℝ) (hQ : ∀ i, 0 ≤ Q i) (hP : ∀ i, 0 ≤ P i)
    (hs : ∑ i, P i ≤ ∑ i, Q i) (hpos : ∀ i, 0 < Q i → 0 < P i) :
    ∑ i, eta (Q i) ≤ - ∑ i, Q i * Real.log (P i) := by
  have h : ∑ i, (eta (Q i) + Q i * Real.log (P i)) ≤ ∑ i, (P i - Q i) :=
    sum_le_sum fun i _ => eta_add_mul_log_le (hQ i) (hP i) (hpos i)
  rw [sum_add_distrib, sum_sub_distrib] at h
  linarith

/-! ### Laws on `2^α` -/

variable (α : Type) [Fintype α] [DecidableEq α]

/-- Shannon entropy `∑ η(P S)` of a function on `2^α` (meaningful for probability laws). -/
noncomputable def ent (P : Finset α → ℝ) : ℝ := ∑ S, eta (P S)

/-- `P` is a probability law on `2^α`: nonnegative with total mass `1`. -/
def IsDist (P : Finset α → ℝ) : Prop := (∀ S, 0 ≤ P S) ∧ ∑ S, P S = 1

/-- Probability that the random set contains `x`. -/
noncomputable def marg (P : Finset α → ℝ) (x : α) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset α => x ∈ S), P S

/-- Law of `A ∪ B` when `(A, B)` has joint law `π`. -/
noncomputable def unionLaw (π : Finset α × Finset α → ℝ) (T : Finset α) : ℝ :=
  ∑ ab ∈ univ.filter (fun ab : Finset α × Finset α => ab.1 ∪ ab.2 = T), π ab

/-- The family `F` is closed under pairwise unions. -/
def UnionClosed (F : Finset (Finset α)) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- Hypothesis `E c`: every law on `2^α` with positive entropy whose marginals are all `< c`
admits a coupling with itself for which the union has strictly larger entropy. -/
def E (c : ℝ) : Prop :=
  ∀ P : Finset α → ℝ, IsDist α P → 0 < ent α P → (∀ x, marg α P x < c) →
    ∃ π : Finset α × Finset α → ℝ, (∀ ab, 0 ≤ π ab) ∧ (∀ A, ∑ B, π (A, B) = P A) ∧
      (∀ B, ∑ A, π (A, B) = P B) ∧ ent α P < ent α (unionLaw α π)

/-- Monotone-weighted union-closed statement with constant `c`: for every union-closed family
`F` and every weight `ω` that is nonnegative and monotone on `F` and positive on some nonempty
member, some element carries at least the fraction `c` of the total weight. -/
def W (c : ℝ) : Prop :=
  ∀ F : Finset (Finset α), UnionClosed α F → ∀ ω : Finset α → ℝ,
    (∀ A ∈ F, 0 ≤ ω A) → (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
    (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) →
    ∃ x, c * ∑ A ∈ F, ω A ≤ ∑ A ∈ F.filter (fun A => x ∈ A), ω A

omit [DecidableEq α] in
variable {α} in
/-- Every atom of a probability law has mass at most `1`. -/
theorem IsDist.le_one {P : Finset α → ℝ} (hP : IsDist α P) (S : Finset α) : P S ≤ 1 :=
  hP.2 ▸ single_le_sum (fun T _ => hP.1 T) (mem_univ S)

omit [DecidableEq α] in
/-- The entropy of a probability law is nonnegative. -/
theorem ent_nonneg {P : Finset α → ℝ} (hP : IsDist α P) : 0 ≤ ent α P :=
  sum_nonneg fun S _ => eta_nonneg (hP.1 S) (hP.le_one S)

/-- Integration against the law of the union: `∑_T (unionLaw π T) g(T) = ∑_{(A,B)} π(A,B) g(A ∪ B)`
for every test function `g`. -/
theorem sum_unionLaw_mul (π : Finset α × Finset α → ℝ) (g : Finset α → ℝ) :
    ∑ T, unionLaw α π T * g T = ∑ ab : Finset α × Finset α, π ab * g (ab.1 ∪ ab.2) := by
  rw [← sum_fiberwise univ (fun ab : Finset α × Finset α => ab.1 ∪ ab.2)
    (fun ab => π ab * g (ab.1 ∪ ab.2))]
  refine sum_congr rfl fun T _ => ?_
  rw [unionLaw, sum_mul]
  refine sum_congr rfl fun ab hab => ?_
  rw [(mem_filter.1 hab).2]

/-- **Entropy cannot increase along a monotone coupling.**  Let `π ≥ 0` have first marginal `P`
and assume `P A ≤ P (A ∪ B)` whenever `π (A, B) > 0`.  Then `H(A ∪ B) ≤ H(A)`.

Gibbs' inequality bounds `H(A ∪ B)` by the cross-entropy `-𝔼 log P(A ∪ B)`, and monotonicity
bounds that by `-𝔼 log P(A) = H(A)`. -/
theorem ent_unionLaw_le {P : Finset α → ℝ} {π : Finset α × Finset α → ℝ}
    (hP : ∀ S, 0 ≤ P S) (hπ : ∀ ab, 0 ≤ π ab) (hmarg : ∀ A, ∑ B, π (A, B) = P A)
    (hmono : ∀ A B, 0 < π (A, B) → P A ≤ P (A ∪ B)) :
    ent α (unionLaw α π) ≤ ent α P := by
  have hle : ∀ A B, π (A, B) ≤ P A := fun A B =>
    hmarg A ▸ single_le_sum (fun B' _ => hπ (A, B')) (mem_univ B)
  have hU : ∀ T, 0 ≤ unionLaw α π T := fun T => sum_nonneg fun ab _ => hπ ab
  have hmass : ∑ T, unionLaw α π T = ∑ S, P S := by
    have h := sum_unionLaw_mul α π (fun _ => 1)
    simp only [mul_one] at h
    rw [h, Fintype.sum_prod_type]
    exact sum_congr rfl fun A _ => hmarg A
  have hac : ∀ T, 0 < unionLaw α π T → 0 < P T := by
    intro T hT
    obtain ⟨⟨A, B⟩, hab, hpos⟩ : ∃ ab ∈ univ.filter
        (fun ab : Finset α × Finset α => ab.1 ∪ ab.2 = T), 0 < π ab := by
      by_contra h
      simp only [not_exists, not_and, not_lt] at h
      exact absurd hT (not_lt.2 (sum_nonpos h))
    have hT' : A ∪ B = T := (mem_filter.1 hab).2
    exact hT' ▸ lt_of_lt_of_le (lt_of_lt_of_le hpos (hle A B)) (hmono A B hpos)
  calc ent α (unionLaw α π)
      ≤ -∑ T, unionLaw α π T * Real.log (P T) := gibbs _ _ hU hP hmass.ge hac
    _ = -∑ ab : Finset α × Finset α, π ab * Real.log (P (ab.1 ∪ ab.2)) := by
        rw [sum_unionLaw_mul]
    _ ≤ -∑ ab : Finset α × Finset α, π ab * Real.log (P ab.1) := by
        refine neg_le_neg (sum_le_sum fun ab _ => ?_)
        rcases (hπ ab).eq_or_lt with h | h
        · simp [← h]
        · exact mul_le_mul_of_nonneg_left (Real.log_le_log
            (lt_of_lt_of_le h (hle ab.1 ab.2)) (hmono ab.1 ab.2 h)) h.le
    _ = ent α P := by
        rw [Fintype.sum_prod_type, ent, ← sum_neg_distrib]
        refine sum_congr rfl fun A _ => ?_
        dsimp only
        rw [← sum_mul, hmarg A, eta]

/-! ### From weights to laws -/

/-- The law on `2^α` proportional to `ω` on `F` and zero outside `F`. -/
noncomputable def weightLaw (F : Finset (Finset α)) (ω : Finset α → ℝ) (S : Finset α) : ℝ :=
  if S ∈ F then ω S / ∑ A ∈ F, ω A else 0

omit [Fintype α] in
/-- Mass given by `weightLaw F ω` to a set `t` of subsets. -/
theorem sum_weightLaw (F : Finset (Finset α)) (ω : Finset α → ℝ) (t : Finset (Finset α)) :
    ∑ S ∈ t, weightLaw α F ω S = (∑ S ∈ t ∩ F, ω S) / ∑ A ∈ F, ω A := by
  unfold weightLaw
  rw [sum_ite_mem, sum_div]

/-- **Transfer principle.**  `E c` implies `W c` (for `c ≤ 1`).

If every element carried less than `c` of the weight, the normalised weight `P = ω / Z` would be
a law with marginals `< c` and positive entropy, so `E c` would give a self-coupling `π` with
`H(A ∪ B) > H(A)`.  But `π` lives on `F × F`, and `P` is monotone there, which contradicts
`ent_unionLaw_le`. -/
theorem transfer (c : ℝ) (hc : c ≤ 1) (hE : E α c) : W α c := by
  intro F hUC ω hω hmono ⟨A₀, hA₀, ⟨x₀, hx₀⟩, hpos⟩
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hZ : 0 < ∑ A ∈ F, ω A :=
    lt_of_lt_of_le hpos (single_le_sum (fun A hA => hω A hA) hA₀)
  have hval : ∀ S ∈ F, weightLaw α F ω S = ω S / ∑ A ∈ F, ω A := fun S hS => by
    simp [weightLaw, hS]
  have hsupp : ∀ S, 0 < weightLaw α F ω S → S ∈ F := by
    intro S hS
    by_contra h
    simp [weightLaw, h] at hS
  have hP : IsDist α (weightLaw α F ω) := by
    refine ⟨fun S => ?_, ?_⟩
    · by_cases h : S ∈ F
      · exact hval S h ▸ div_nonneg (hω S h) hZ.le
      · simp [weightLaw, h]
    · rw [sum_weightLaw, univ_inter, div_self hZ.ne']
  have hmargs : ∀ x, marg α (weightLaw α F ω) x < c := by
    intro x
    rw [marg, sum_weightLaw, filter_inter, univ_inter]
    exact (div_lt_iff₀ hZ).2 (hcon x)
  have hent : 0 < ent α (weightLaw α F ω) := by
    have h0 : 0 < weightLaw α F ω A₀ := hval A₀ hA₀ ▸ div_pos hpos hZ
    have h1 : weightLaw α F ω A₀ < 1 := by
      rw [hval A₀ hA₀, div_lt_one hZ]
      calc ω A₀ ≤ ∑ A ∈ F.filter (fun A => x₀ ∈ A), ω A :=
            single_le_sum (f := ω) (fun A hA => hω A (mem_filter.1 hA).1)
              (mem_filter.2 ⟨hA₀, hx₀⟩)
        _ < c * ∑ A ∈ F, ω A := hcon x₀
        _ ≤ ∑ A ∈ F, ω A := mul_le_of_le_one_left hZ.le hc
    exact lt_of_lt_of_le (eta_pos h0 h1)
      (single_le_sum (fun S _ => eta_nonneg (hP.1 S) (hP.le_one S)) (mem_univ A₀))
  obtain ⟨π, hπ, hπ₁, hπ₂, hlt⟩ := hE _ hP hent hmargs
  refine absurd (ent_unionLaw_le α hP.1 hπ hπ₁ fun A B hAB => ?_) (not_le.2 hlt)
  have hA : A ∈ F := hsupp A (lt_of_lt_of_le hAB
    (hπ₁ A ▸ single_le_sum (fun B' _ => hπ (A, B')) (mem_univ B)))
  have hB : B ∈ F := hsupp B (lt_of_lt_of_le hAB
    (hπ₂ B ▸ single_le_sum (fun A' _ => hπ (A', B)) (mem_univ A)))
  have hAB' : A ∪ B ∈ F := hUC A hA B hB
  rw [hval A hA, hval _ hAB']
  exact div_le_div_of_nonneg_right (hmono A hA _ hAB' subset_union_left) hZ.le

omit [Fintype α] in
/-- With constant weights, `W c` is the usual frequency statement with constant `c`. -/
theorem W_imp_freq (c : ℝ) (hW : W α c) (F : Finset (Finset α)) (hUC : UnionClosed α F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x, c * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ) := by
  obtain ⟨A, hA, hAne⟩ := hne
  obtain ⟨x, hx⟩ := hW F hUC (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ _ _ _ => le_rfl)
    ⟨A, hA, hAne, zero_lt_one⟩
  exact ⟨x, by simpa using hx⟩

end FranklG
