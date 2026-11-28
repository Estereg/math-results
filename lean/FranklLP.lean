/-
Ville's theorem of the alternative over an arbitrary linearly ordered field, by Fourier-Motzkin
elimination.  This is `FranklA.LP` of `FranklF.lean` with `ℚ` replaced by a field `𝕜`; it is used
with `𝕜 = ℝ` in `FranklDual.lean`.
-/
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset

namespace FranklA
namespace LPF

set_option linter.unusedSectionVars false

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {J : Type} [Fintype J] [DecidableEq J]

/-- A linear inequality `a · x ≤ b`. -/
abbrev Row (𝕜 J : Type) := (J → 𝕜) × 𝕜

def dot (a x : J → 𝕜) : 𝕜 := ∑ j, a j * x j

/-- Nonnegative combinations of rows. -/
inductive Cone (S : Set (Row 𝕜 J)) : Row 𝕜 J → Prop
  | mem {p : Row 𝕜 J} : p ∈ S → Cone S p
  | zero : Cone S 0
  | add {p q : Row 𝕜 J} : Cone S p → Cone S q → Cone S (p + q)
  | smul {c : 𝕜} {p : Row 𝕜 J} : 0 ≤ c → Cone S p → Cone S (c • p)

theorem Cone.bind {S S' : Set (Row 𝕜 J)} (h : ∀ r ∈ S', Cone S r) {p : Row 𝕜 J}
    (hp : Cone S' p) : Cone S p := by
  induction hp with
  | mem hm => exact h _ hm
  | zero => exact Cone.zero
  | add _ _ ih1 ih2 => exact Cone.add ih1 ih2
  | smul hc _ ih => exact Cone.smul hc ih

theorem dot_update (a x : J → 𝕜) (k : J) (t : 𝕜) :
    dot a (Function.update x k t) = dot a x + a k * (t - x k) := by
  have : ∀ j, a j * Function.update x k t j =
      a j * x j + (if j = k then a k * (t - x k) else 0) := by
    intro j
    by_cases h : j = k
    · subst h; simp only [Function.update_self, ite_true]; ring
    · simp [h]
  unfold dot
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
  simp

theorem dot_add (a b x : J → 𝕜) : dot (a + b) x = dot a x + dot b x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_smul (c : 𝕜) (a x : J → 𝕜) : dot (c • a) x = c * dot a x := by
  simp [dot, Finset.mul_sum, mul_assoc]

theorem exists_between (A B : Finset 𝕜) (h : ∀ l ∈ A, ∀ u ∈ B, l ≤ u) :
    ∃ δ, (∀ l ∈ A, l ≤ δ) ∧ ∀ u ∈ B, δ ≤ u := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨B.min' hB, by simp, fun u hu => B.min'_le u hu⟩
  · exact ⟨A.max' hA, fun l hl => A.le_max' l hl,
      fun u hu => A.max'_le hA u (fun l hl => h l hl u hu)⟩

/-- Fourier-Motzkin: a finite system is solvable or a nonnegative combination gives `0 ≤ c < 0`. -/
theorem fm (T : Finset J) : ∀ S : Finset (Row 𝕜 J), (∀ r ∈ S, ∀ j, j ∉ T → r.1 j = 0) →
    (∃ x : J → 𝕜, ∀ r ∈ S, dot r.1 x ≤ r.2) ∨
      ∃ c : 𝕜, c < 0 ∧ Cone (S : Set (Row 𝕜 J)) (0, c) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro S hS
    by_cases h : ∀ r ∈ S, 0 ≤ r.2
    · left
      refine ⟨0, fun r hr => ?_⟩
      have : r.1 = 0 := funext fun j => hS r hr j (by simp)
      simp [dot, this, h r hr]
    · right
      push Not at h
      obtain ⟨r, hr, hr2⟩ := h
      have h1 : r.1 = 0 := funext fun j => hS r hr j (by simp)
      refine ⟨r.2, hr2, ?_⟩
      have := Cone.mem (S := (S : Set (Row 𝕜 J))) (p := r) hr
      have e : r = (0, r.2) := Prod.ext h1 rfl
      rwa [e] at this
  | insert k T hk ih =>
    intro S hS
    let Sp := S.filter (fun r => 0 < r.1 k)
    let Sn := S.filter (fun r => r.1 k < 0)
    let Sz := S.filter (fun r => r.1 k = 0)
    let comb : Row 𝕜 J × Row 𝕜 J → Row 𝕜 J := fun pq => (-pq.2.1 k) • pq.1 + pq.1.1 k • pq.2
    let S' := Sz ∪ (Sp ×ˢ Sn).image comb
    have hS' : ∀ r ∈ S', ∀ j, j ∉ T → r.1 j = 0 := by
      intro r hr j hj
      rcases mem_union.1 hr with h | h
      · obtain ⟨hrS, hrk⟩ := mem_filter.1 h
        by_cases hjk : j = k
        · subst hjk; exact hrk
        · exact hS r hrS j (by simp [hjk, hj])
      · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 h
        obtain ⟨hp, hq⟩ := mem_product.1 hpq
        obtain ⟨hpS, hpk⟩ := mem_filter.1 hp
        obtain ⟨hqS, hqk⟩ := mem_filter.1 hq
        by_cases hjk : j = k
        · subst hjk; simp [comb]; ring
        · have h1 := hS p hpS j (by simp [hjk, hj])
          have h2 := hS q hqS j (by simp [hjk, hj])
          simp [comb, h1, h2]
    rcases ih S' hS' with ⟨x', hx'⟩ | ⟨c, hc, hcone⟩
    · left
      have hmemz : ∀ r ∈ Sz, r ∈ S' := fun r hr => mem_union_left _ hr
      have hmemc : ∀ p ∈ Sp, ∀ q ∈ Sn, comb (p, q) ∈ S' := fun p hp q hq =>
        mem_union_right _ (mem_image.2 ⟨(p, q), mem_product.2 ⟨hp, hq⟩, rfl⟩)
      obtain ⟨δ, hδ1, hδ2⟩ := exists_between
        (Sn.image fun r => (r.2 - dot r.1 x') / r.1 k)
        (Sp.image fun r => (r.2 - dot r.1 x') / r.1 k) (by
          intro l hl u hu
          obtain ⟨q, hq, rfl⟩ := mem_image.1 hl
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hu
          have hcq : q.1 k < 0 := (mem_filter.1 hq).2
          have hcp : 0 < p.1 k := (mem_filter.1 hp).2
          have h := hx' _ (hmemc p hp q hq)
          simp only [comb, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
            dot_add, dot_smul] at h
          rw [div_le_iff_of_neg hcq]
          set u := (p.2 - dot p.1 x') / p.1 k with hu
          have hu' : p.2 - dot p.1 x' = u * p.1 k := by rw [hu]; field_simp
          have h3 : 0 ≤ p.1 k * (q.2 - dot q.1 x' - u * q.1 k) := by nlinarith
          have := (mul_nonneg_iff_of_pos_left hcp).1 h3
          linarith)
      refine ⟨Function.update x' k (x' k + δ), fun r hr => ?_⟩
      rw [dot_update, add_sub_cancel_left]
      rcases lt_trichotomy (r.1 k) 0 with h | h | h
      · have := hδ1 _ (mem_image.2 ⟨r, mem_filter.2 ⟨hr, h⟩, rfl⟩)
        rw [div_le_iff_of_neg h] at this
        nlinarith
      · have := hx' r (hmemz r (mem_filter.2 ⟨hr, h⟩))
        rw [h]; linarith
      · have := hδ2 _ (mem_image.2 ⟨r, mem_filter.2 ⟨hr, h⟩, rfl⟩)
        rw [le_div_iff₀ h] at this
        nlinarith
    · right
      refine ⟨c, hc, Cone.bind ?_ hcone⟩
      intro r hr
      have hr' : r ∈ S' := by exact_mod_cast hr
      rcases mem_union.1 hr' with h | h
      · exact Cone.mem (mem_filter.1 h).1
      · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 h
        obtain ⟨hp, hq⟩ := mem_product.1 hpq
        obtain ⟨hpS, hpk⟩ := mem_filter.1 hp
        obtain ⟨hqS, hqk⟩ := mem_filter.1 hq
        exact Cone.add (Cone.smul (by linarith) (Cone.mem hpS))
          (Cone.smul hpk.le (Cone.mem hqS))


theorem Cone.exists_coeffs {ι : Type} [Fintype ι] (f : ι → Row 𝕜 J) {p : Row 𝕜 J}
    (hp : Cone (Set.range f) p) :
    ∃ y : ι → 𝕜, (∀ i, 0 ≤ y i) ∧ p = ∑ i, y i • f i := by
  classical
  induction hp with
  | mem hm =>
    obtain ⟨i, rfl⟩ := hm
    exact ⟨fun i' => if i' = i then 1 else 0, fun _ => by dsimp only; split_ifs <;> norm_num, by simp [ite_smul]⟩
  | zero => exact ⟨0, fun _ => le_refl _, by simp⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨y1, h1, e1⟩ := ih1
    obtain ⟨y2, h2, e2⟩ := ih2
    exact ⟨y1 + y2, fun i => add_nonneg (h1 i) (h2 i), by
      rw [e1, e2, ← Finset.sum_add_distrib]; simp [add_smul]⟩
  | smul hc _ ih =>
    obtain ⟨y1, h1, e1⟩ := ih
    exact ⟨fun i => _ * y1 i, fun i => mul_nonneg hc (h1 i), by
      rw [e1, smul_sum]; simp [mul_smul]⟩

/-- The rows encoding `w ≥ 0`, `∑ w = 1`, `M w ≥ 0`. -/
def rows {I : Type} (M : I → J → 𝕜) : J ⊕ (Bool ⊕ I) → Row 𝕜 J
  | .inl j => (fun j' => if j' = j then -1 else 0, 0)
  | .inr (.inl true) => (fun _ => -1, -1)
  | .inr (.inl false) => (fun _ => 1, 1)
  | .inr (.inr i) => (fun j => - M i j, 0)

/-- Ville's theorem of the alternative over `𝕜`. -/
theorem ville {I : Type} [Fintype I] (M : I → J → 𝕜) :
    (∃ w : J → 𝕜, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∀ i, 0 ≤ ∑ j, M i j * w j) ∨
    (∃ l : I → 𝕜, (∀ i, 0 ≤ l i) ∧ ∀ j, ∑ i, l i * M i j < 0) := by
  classical
  have key := fm (Finset.univ : Finset J) (Finset.univ.image (rows M)) (by simp)
  rcases key with ⟨x, hx⟩ | ⟨c, hc, hcone⟩
  · left
    have h1 : ∀ j, 0 ≤ x j := by
      intro j
      have := hx (rows M (.inl j)) (mem_image_of_mem _ (mem_univ _))
      simpa [rows, dot] using this
    have h2 := hx (rows M (.inr (.inl false))) (mem_image_of_mem _ (mem_univ _))
    have h3 := hx (rows M (.inr (.inl true))) (mem_image_of_mem _ (mem_univ _))
    simp [rows, dot] at h2 h3
    refine ⟨x, h1, le_antisymm h2 h3, fun i => ?_⟩
    have := hx (rows M (.inr (.inr i))) (mem_image_of_mem _ (mem_univ _))
    simpa [rows, dot, Finset.sum_neg_distrib] using this
  · right
    have hr : (↑(Finset.univ.image (rows M)) : Set (Row 𝕜 J)) = Set.range (rows M) := by
      ext; simp
    rw [hr] at hcone
    obtain ⟨y, hy, e⟩ := hcone.exists_coeffs
    have e1 := congrArg Prod.snd e
    rw [Prod.snd_sum] at e1
    simp [rows, Fintype.sum_sum_type] at e1
    refine ⟨fun i => y (.inr (.inr i)), fun i => hy _, fun j => ?_⟩
    have e2 := congrFun (congrArg Prod.fst e) j
    rw [Prod.fst_sum, Finset.sum_apply] at e2
    simp [rows, Fintype.sum_sum_type] at e2
    have := hy (.inl j)
    have := hy (.inr (.inl false))
    have := hy (.inr (.inl true))
    linarith


/-- Ville's theorem for finsets of indices. -/
theorem ville_finset {ι κ : Type} [DecidableEq κ] (I : Finset ι) (J : Finset κ) (M : ι → κ → 𝕜) :
    (∃ w : κ → 𝕜, (∀ j ∈ J, 0 ≤ w j) ∧ ∑ j ∈ J, w j = 1 ∧
      ∀ i ∈ I, 0 ≤ ∑ j ∈ J, M i j * w j) ∨
    (∃ l : ι → 𝕜, (∀ i ∈ I, 0 ≤ l i) ∧ ∀ j ∈ J, ∑ i ∈ I, l i * M i j < 0) := by
  classical
  rcases ville (J := J) (I := I) (fun i j => M i j) with ⟨w, h0, h1, h2⟩ | ⟨l, h0, h1⟩
  · left
    let g : κ → 𝕜 := fun j => if h : j ∈ J then w ⟨j, h⟩ else 0
    have hg : ∀ j : J, g j.1 = w j := fun j => by simp [g, j.2]
    refine ⟨g, fun j hj => by simpa [g, hj] using h0 ⟨j, hj⟩, ?_, fun i hi => ?_⟩
    · rw [← Finset.sum_coe_sort J g]
      simpa [hg] using h1
    · have := h2 ⟨i, hi⟩
      rw [← Finset.sum_coe_sort J (fun j => M i j * g j)]
      simpa [hg] using this
  · right
    let g : ι → 𝕜 := fun i => if h : i ∈ I then l ⟨i, h⟩ else 0
    have hg : ∀ i : I, g i.1 = l i := fun i => by simp [g, i.2]
    refine ⟨g, fun i hi => by simpa [g, hi] using h0 ⟨i, hi⟩, fun j hj => ?_⟩
    have := h1 ⟨j, hj⟩
    rw [← Finset.sum_coe_sort I (fun i => g i * M i j)]
    simpa [hg] using this

end LPF

end FranklA
