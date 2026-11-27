/-
MWF implies HW, via a Ville/Gordan-type theorem of the alternative over `ℚ`
(proved here by Fourier-Motzkin elimination).  Together with `FranklE`: `Frankl ↔ MWF ↔ HW`.
-/
import FranklE
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

open Finset

namespace FranklA
namespace LP

set_option linter.unusedSectionVars false

variable {J : Type} [Fintype J] [DecidableEq J]

/-- A linear inequality `a · x ≤ b`. -/
abbrev Row (J : Type) := (J → ℚ) × ℚ

def dot (a x : J → ℚ) : ℚ := ∑ j, a j * x j

/-- Nonnegative combinations of rows. -/
inductive Cone (S : Set (Row J)) : Row J → Prop
  | mem {p : Row J} : p ∈ S → Cone S p
  | zero : Cone S 0
  | add {p q : Row J} : Cone S p → Cone S q → Cone S (p + q)
  | smul {c : ℚ} {p : Row J} : 0 ≤ c → Cone S p → Cone S (c • p)

theorem Cone.bind {S S' : Set (Row J)} (h : ∀ r ∈ S', Cone S r) {p : Row J}
    (hp : Cone S' p) : Cone S p := by
  induction hp with
  | mem hm => exact h _ hm
  | zero => exact Cone.zero
  | add _ _ ih1 ih2 => exact Cone.add ih1 ih2
  | smul hc _ ih => exact Cone.smul hc ih

theorem dot_update (a x : J → ℚ) (k : J) (t : ℚ) :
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

theorem dot_add (a b x : J → ℚ) : dot (a + b) x = dot a x + dot b x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_smul (c : ℚ) (a x : J → ℚ) : dot (c • a) x = c * dot a x := by
  simp [dot, Finset.mul_sum, mul_assoc]

theorem exists_between (A B : Finset ℚ) (h : ∀ l ∈ A, ∀ u ∈ B, l ≤ u) :
    ∃ δ, (∀ l ∈ A, l ≤ δ) ∧ ∀ u ∈ B, δ ≤ u := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨B.min' hB, by simp, fun u hu => B.min'_le u hu⟩
  · exact ⟨A.max' hA, fun l hl => A.le_max' l hl,
      fun u hu => A.max'_le hA u (fun l hl => h l hl u hu)⟩

/-- Fourier-Motzkin: a finite system is solvable or a nonnegative combination gives `0 ≤ c < 0`. -/
theorem fm (T : Finset J) : ∀ S : Finset (Row J), (∀ r ∈ S, ∀ j, j ∉ T → r.1 j = 0) →
    (∃ x : J → ℚ, ∀ r ∈ S, dot r.1 x ≤ r.2) ∨
      ∃ c : ℚ, c < 0 ∧ Cone (S : Set (Row J)) (0, c) := by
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
      have := Cone.mem (S := (S : Set (Row J))) (p := r) hr
      have e : r = (0, r.2) := Prod.ext h1 rfl
      rwa [e] at this
  | insert k T hk ih =>
    intro S hS
    let Sp := S.filter (fun r => 0 < r.1 k)
    let Sn := S.filter (fun r => r.1 k < 0)
    let Sz := S.filter (fun r => r.1 k = 0)
    let comb : Row J × Row J → Row J := fun pq => (-pq.2.1 k) • pq.1 + pq.1.1 k • pq.2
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


theorem Cone.exists_coeffs {ι : Type} [Fintype ι] (f : ι → Row J) {p : Row J}
    (hp : Cone (Set.range f) p) :
    ∃ y : ι → ℚ, (∀ i, 0 ≤ y i) ∧ p = ∑ i, y i • f i := by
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
def rows {I : Type} (M : I → J → ℚ) : J ⊕ (Bool ⊕ I) → Row J
  | .inl j => (fun j' => if j' = j then -1 else 0, 0)
  | .inr (.inl true) => (fun _ => -1, -1)
  | .inr (.inl false) => (fun _ => 1, 1)
  | .inr (.inr i) => (fun j => - M i j, 0)

/-- Ville's theorem of the alternative over `ℚ`. -/
theorem ville {I : Type} [Fintype I] (M : I → J → ℚ) :
    (∃ w : J → ℚ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∀ i, 0 ≤ ∑ j, M i j * w j) ∨
    (∃ l : I → ℚ, (∀ i, 0 ≤ l i) ∧ ∀ j, ∑ i, l i * M i j < 0) := by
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
    have hr : (↑(Finset.univ.image (rows M)) : Set (Row J)) = Set.range (rows M) := by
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
theorem ville_finset {ι κ : Type} [DecidableEq κ] (I : Finset ι) (J : Finset κ) (M : ι → κ → ℚ) :
    (∃ w : κ → ℚ, (∀ j ∈ J, 0 ≤ w j) ∧ ∑ j ∈ J, w j = 1 ∧
      ∀ i ∈ I, 0 ≤ ∑ j ∈ J, M i j * w j) ∨
    (∃ l : ι → ℚ, (∀ i ∈ I, 0 ≤ l i) ∧ ∀ j ∈ J, ∑ i ∈ I, l i * M i j < 0) := by
  classical
  rcases ville (J := J) (I := I) (fun i j => M i j) with ⟨w, h0, h1, h2⟩ | ⟨l, h0, h1⟩
  · left
    let g : κ → ℚ := fun j => if h : j ∈ J then w ⟨j, h⟩ else 0
    have hg : ∀ j : J, g j.1 = w j := fun j => by simp [g, j.2]
    refine ⟨g, fun j hj => by simpa [g, hj] using h0 ⟨j, hj⟩, ?_, fun i hi => ?_⟩
    · rw [← Finset.sum_coe_sort J g]
      simpa [hg] using h1
    · have := h2 ⟨i, hi⟩
      rw [← Finset.sum_coe_sort J (fun j => M i j * g j)]
      simpa [hg] using this
  · right
    let g : ι → ℚ := fun i => if h : i ∈ I then l ⟨i, h⟩ else 0
    have hg : ∀ i : I, g i.1 = l i := fun i => by simp [g, i.2]
    refine ⟨g, fun i hi => by simpa [g, hi] using h0 ⟨i, hi⟩, fun j hj => ?_⟩
    have := h1 ⟨j, hj⟩
    rw [← Finset.sum_coe_sort I (fun i => g i * M i j)]
    simpa [hg] using this

/-- Clearing denominators. -/
theorem clear_denoms {ι : Type} [DecidableEq ι] (s : Finset ι) (l : ι → ℚ)
    (hl : ∀ i ∈ s, 0 ≤ l i) :
    ∃ (N : ℕ) (n : ι → ℕ), 0 < N ∧ ∀ i ∈ s, (n i : ℚ) = N * l i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨N, n, hN, h⟩ := ih (fun i hi => hl i (mem_insert_of_mem hi))
    refine ⟨N * (l a).den, fun i => if i = a then (l a).num.toNat * N else n i * (l a).den,
      Nat.mul_pos hN (l a).den_pos, ?_⟩
    intro i hi
    by_cases hia : i = a
    · subst hia
      have hnn : 0 ≤ (l i).num := Rat.num_nonneg.2 (hl i hi)
      have h1 : (((l i).num.toNat : ℤ) : ℚ) = ((l i).num : ℚ) := by
        rw [Int.toNat_of_nonneg hnn]
      have h2 := Rat.mul_den_eq_num (l i)
      simp only [ite_true]
      push_cast
      push_cast at h1
      rw [h1, ← h2]; ring
    · simp only [hia, ite_false]
      have := h i ((mem_insert.1 hi).resolve_left hia)
      push_cast
      rw [this]; ring

end LP

variable {β : Type} [DecidableEq β]

theorem biUnion_mem {F : Finset (Finset β)} (hUC : UnionClosed F) (hne : ∃ A ∈ F, A.Nonempty) :
    F.biUnion id ∈ F := by
  obtain ⟨A₀, hA₀, hA₀ne⟩ := hne
  have key : F.sup id = ∅ ∨ F.sup id ∈ F :=
    Finset.sup_induction (p := fun X => X = ∅ ∨ X ∈ F) (Or.inl rfl)
      (fun a ha b hb => by
        rcases ha with rfl | ha
        · simpa using hb
        · rcases hb with rfl | hb
          · simpa using Or.inr ha
          · exact Or.inr (hUC a ha b hb)) (fun b hb => Or.inr hb)
  rw [← Finset.sup_eq_biUnion]
  rcases key with h | h
  · exfalso
    have := Finset.le_sup (f := id) hA₀
    rw [h] at this
    exact hA₀ne.ne_empty (Finset.subset_empty.1 this)
  · exact h

theorem sum_swap_filter (F : Finset (Finset β)) (𝒱 : Finset (Finset (Finset β)))
    (hV : ∀ V ∈ 𝒱, V ⊆ F) (n : Finset (Finset β) → ℕ)
    (P : Finset β → Prop) [DecidablePred P] :
    ∑ A ∈ F.filter P, ∑ V ∈ 𝒱.filter (fun V => A ∈ V), n V =
      ∑ V ∈ 𝒱, n V * (V.filter P).card := by
  have h1 : ∀ A, ∑ V ∈ 𝒱.filter (fun V => A ∈ V), n V = ∑ V ∈ 𝒱, if A ∈ V then n V else 0 :=
    fun A => Finset.sum_filter _ _
  rw [sum_congr rfl fun A _ => h1 A, sum_comm]
  refine sum_congr rfl fun V hVm => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  congr 2
  ext A
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨_, hP⟩, hA⟩; exact ⟨hA, hP⟩
  · rintro ⟨hA, hP⟩; exact ⟨⟨hV V hVm hA, hP⟩, hA⟩

theorem sum_swap_w (F V : Finset (Finset β)) (hV : V ⊆ F) (w : β → ℚ) :
    ∑ A ∈ V, ∑ x ∈ A, w x =
      ∑ x ∈ F.biUnion id, w x * ((V.filter (fun A => x ∈ A)).card : ℚ) := by
  have h1 : ∀ A ∈ V, ∑ x ∈ A, w x = ∑ x ∈ F.biUnion id, (if x ∈ A then w x else 0) := by
    intro A hA
    have hsub : A ⊆ F.biUnion id := fun x hx => mem_biUnion.2 ⟨A, hV hA, hx⟩
    rw [← sum_filter]
    have : (F.biUnion id).filter (fun x => x ∈ A) = A := by
      ext x
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [this]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- **MWF implies HW** (minimax duality over `ℚ`). -/
theorem mwf_imp_hw : MWF → HW := by
  intro hM β _ F hUC hne
  classical
  obtain ⟨A₀, hA₀, hA₀ne⟩ := hne
  have hUF : F.biUnion id ∈ F := biUnion_mem hUC ⟨A₀, hA₀, hA₀ne⟩
  have hsubU : ∀ A ∈ F, A ⊆ F.biUnion id := fun A hA x hx => mem_biUnion.2 ⟨A, hA, hx⟩
  have hUne : (F.biUnion id).Nonempty := hA₀ne.mono (hsubU A₀ hA₀)
  let 𝒱 : Finset (Finset (Finset β)) :=
    F.powerset.filter (fun V => ∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V)
  have h𝒱 : ∀ V, V ∈ 𝒱 ↔ V ⊆ F ∧ ∀ A ∈ V, ∀ B ∈ F, A ⊆ B → B ∈ V := by
    intro V; simp [𝒱, mem_filter, mem_powerset]
  have hVF : ∀ V ∈ 𝒱, V ⊆ F := fun V hV => ((h𝒱 V).1 hV).1
  let M : Finset (Finset β) → β → ℚ := fun V x =>
    2 * ((V.filter (fun A => x ∈ A)).card : ℚ) - (V.card : ℚ)
  rcases LP.ville_finset 𝒱 (F.biUnion id) M with ⟨w, hw0, hw1, hw2⟩ | ⟨l, hl0, hl⟩
  · refine ⟨fun x => if x ∈ F.biUnion id then w x else 0, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ F.biUnion id
      · simpa [hx] using hw0 x hx
      · simp [hx]
    · rw [← hw1]
      exact sum_congr rfl fun x hx => by simp [hx]
    · intro V hV hup
      have hVm : V ∈ 𝒱 := (h𝒱 V).2 ⟨hV, hup⟩
      have h2 := hw2 V hVm
      have e1 : ∑ A ∈ V, (2 * ∑ x ∈ A, (if x ∈ F.biUnion id then w x else 0) - 1) =
          2 * ∑ x ∈ F.biUnion id, w x * ((V.filter (fun A => x ∈ A)).card : ℚ) - V.card := by
        rw [sum_sub_distrib, ← mul_sum, sum_swap_w F V hV]
        simp only [sum_const, nsmul_eq_mul, mul_one]
        congr 2
        · exact sum_congr rfl fun x hx => by simp [hx]
      have e2 : ∑ x ∈ F.biUnion id, M V x * w x =
          2 * ∑ x ∈ F.biUnion id, w x * ((V.filter (fun A => x ∈ A)).card : ℚ) - V.card := by
        have : ∀ x ∈ F.biUnion id, M V x * w x =
            2 * (w x * ((V.filter (fun A => x ∈ A)).card : ℚ)) - V.card * w x :=
          fun x _ => by simp only [M]; ring
        rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← mul_sum, hw1, mul_one]
      rw [e1]; rw [← e2]; exact h2
  · exfalso
    obtain ⟨N, n, hN, hn⟩ := LP.clear_denoms 𝒱 l hl0
    have hNpos : (0 : ℚ) < N := by exact_mod_cast hN
    let ω : Finset β → ℕ := fun A => ∑ V ∈ 𝒱.filter (fun V => A ∈ V), n V
    have hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B := by
      intro A hA B hB hAB
      refine sum_le_sum_of_subset ?_
      intro V hV
      rw [mem_filter] at hV ⊢
      exact ⟨hV.1, ((h𝒱 V).1 hV.1).2 A hV.2 B hB hAB⟩
    have hneg : ∀ x ∈ F.biUnion id, ∑ V ∈ 𝒱, (n V : ℚ) * M V x < 0 := by
      intro x hx
      have : ∑ V ∈ 𝒱, (n V : ℚ) * M V x = N * ∑ V ∈ 𝒱, l V * M V x := by
        rw [mul_sum]
        exact sum_congr rfl fun V hV => by rw [hn V hV]; ring
      rw [this]
      exact mul_neg_of_pos_of_neg hNpos (hl x hx)
    obtain ⟨x₀, hx₀⟩ := hUne
    have hωU : 0 < ω (F.biUnion id) := by
      have h := hneg x₀ hx₀
      have h' : ∑ V ∈ 𝒱, (n V : ℚ) * M V x₀ < ∑ V ∈ 𝒱, (0 : ℚ) := by simpa using h
      obtain ⟨V₁, hV₁, hlt⟩ := Finset.exists_lt_of_sum_lt h'
      have hn1 : n V₁ ≠ 0 := by
        intro h0; rw [h0] at hlt; simp at hlt
      have hVne : V₁.Nonempty := by
        by_contra hne'
        rw [Finset.not_nonempty_iff_eq_empty] at hne'
        subst hne'
        simp [M] at hlt
      obtain ⟨A, hA⟩ := hVne
      have hUV : F.biUnion id ∈ V₁ :=
        ((h𝒱 V₁).1 hV₁).2 A hA _ hUF (hsubU A (hVF V₁ hV₁ hA))
      calc 0 < n V₁ := Nat.pos_of_ne_zero hn1
        _ ≤ ω (F.biUnion id) :=
          Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨hV₁, hUV⟩)
    obtain ⟨x, hx⟩ := hM β F ω hUC hmono ⟨F.biUnion id, hUF, ⟨x₀, hx₀⟩, hωU⟩
    have hA1 : ∑ A ∈ F, ω A = ∑ V ∈ 𝒱, n V * V.card := by
      have := sum_swap_filter F 𝒱 hVF n (fun _ => True)
      simpa using this
    have hA2 := sum_swap_filter F 𝒱 hVF n (fun A => x ∈ A)
    by_cases hxU : x ∈ F.biUnion id
    · have hx' : ((∑ V ∈ 𝒱, n V * V.card : ℕ) : ℚ) ≤
          2 * ((∑ V ∈ 𝒱, n V * (V.filter (fun A => x ∈ A)).card : ℕ) : ℚ) := by
        rw [← hA1, ← hA2]; exact_mod_cast hx
      push_cast at hx'
      have h := hneg x hxU
      have : ∑ V ∈ 𝒱, (n V : ℚ) * M V x =
          2 * ∑ V ∈ 𝒱, (n V : ℚ) * ((V.filter (fun A => x ∈ A)).card : ℚ) -
            ∑ V ∈ 𝒱, (n V : ℚ) * V.card := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun V _ => by simp only [M]; ring
      linarith
    · have hz : F.filter (fun A => x ∈ A) = ∅ := by
        ext A
        simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun hA hxA => hxU (mem_biUnion.2 ⟨A, hA, hxA⟩)
      rw [hz, sum_empty] at hx
      have : ω (F.biUnion id) ≤ ∑ A ∈ F, ω A :=
        Finset.single_le_sum (f := ω) (fun _ _ => Nat.zero_le _) hUF
      omega

theorem mwf_iff_hw : MWF ↔ HW := ⟨mwf_imp_hw, hw_imp_mwf⟩

theorem frankl_iff_hw : Frankl ↔ HW := ⟨fun h => mwf_imp_hw (frankl_iff_mwf.1 h), hw_imp_frankl⟩

end FranklA
