/-
Cube extension for Frankl's union-closed sets conjecture.

Main result (`FranklA.cube_extension`): if Frankl's conjecture holds, then for every nontrivial
union-closed family `K` and every monotone `g : K → ℕ` taking the value `0`, some element `e` of
the ground type carries at least half of the total weight `∑ A ∈ K, 2 ^ g A`.

This is Lemma 1 of THEOREM-A.md.  It is NOT a proof of Frankl's conjecture: the conjecture is a
hypothesis (`hF : Frankl`).
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Basic

open Finset

namespace FranklA

/-- A family of finite sets is union-closed. -/
def UnionClosed {β : Type} [DecidableEq β] (F : Finset (Finset β)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- Frankl's union-closed sets conjecture: every union-closed family with a nonempty member has an
element lying in at least half of the members. -/
def Frankl : Prop :=
  ∀ (β : Type) [DecidableEq β] (F : Finset (Finset β)),
    UnionClosed F → (∃ A ∈ F, A.Nonempty) →
      ∃ x : β, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card

variable {α : Type} [DecidableEq α]

/-- The fibre over a member `A`: `A` together with an arbitrary subset of the first `g A` new points. -/
def fibre (g : Finset α → ℕ) (A : Finset α) : Finset (Finset (α ⊕ ℕ)) :=
  ((range (g A)).powerset).image (fun S => A.disjSum S)

/-- The cube extension of `K` by `g`. -/
def cubeExt (K : Finset (Finset α)) (g : Finset α → ℕ) : Finset (Finset (α ⊕ ℕ)) :=
  K.biUnion (fibre g)

theorem disjSum_inj {A A' : Finset α} {S S' : Finset ℕ}
    (h : A.disjSum S = A'.disjSum S') : A = A' ∧ S = S' := by
  constructor
  · ext a
    have := congrArg (fun T : Finset (α ⊕ ℕ) => Sum.inl a ∈ T) h
    simpa using this
  · ext i
    have := congrArg (fun T : Finset (α ⊕ ℕ) => Sum.inr i ∈ T) h
    simpa using this

theorem disjSum_union (A A' : Finset α) (S S' : Finset ℕ) :
    A.disjSum S ∪ A'.disjSum S' = (A ∪ A').disjSum (S ∪ S') := by
  ext x
  cases x <;> simp

theorem mem_cubeExt {K : Finset (Finset α)} {g : Finset α → ℕ} {T : Finset (α ⊕ ℕ)} :
    T ∈ cubeExt K g ↔ ∃ A ∈ K, ∃ S, S ⊆ range (g A) ∧ A.disjSum S = T := by
  simp [cubeExt, fibre]

theorem unionClosed_cubeExt {K : Finset (Finset α)} {g : Finset α → ℕ} (hK : UnionClosed K)
    (hmono : ∀ A ∈ K, ∀ B ∈ K, A ⊆ B → g A ≤ g B) : UnionClosed (cubeExt K g) := by
  intro T hT T' hT'
  rw [mem_cubeExt] at hT hT' ⊢
  obtain ⟨A, hA, S, hS, rfl⟩ := hT
  obtain ⟨A', hA', S', hS', rfl⟩ := hT'
  have hU : A ∪ A' ∈ K := hK A hA A' hA'
  have h1 : g A ≤ g (A ∪ A') := hmono A hA _ hU subset_union_left
  have h2 : g A' ≤ g (A ∪ A') := hmono A' hA' _ hU subset_union_right
  refine ⟨A ∪ A', hU, S ∪ S', ?_, (disjSum_union A A' S S').symm⟩
  intro i hi
  rcases mem_union.1 hi with hi | hi
  · exact mem_range.2 (lt_of_lt_of_le (mem_range.1 (hS hi)) h1)
  · exact mem_range.2 (lt_of_lt_of_le (mem_range.1 (hS' hi)) h2)

/-- Counting the members of the cube extension that satisfy a predicate, fibre by fibre. -/
theorem card_filter_cubeExt (K : Finset (Finset α)) (g : Finset α → ℕ)
    (p : Finset (α ⊕ ℕ) → Prop) [DecidablePred p] :
    ((cubeExt K g).filter p).card =
      ∑ A ∈ K, (((range (g A)).powerset).filter (fun S => p (A.disjSum S))).card := by
  unfold cubeExt
  rw [filter_biUnion, card_biUnion]
  · refine sum_congr rfl fun A _ => ?_
    unfold fibre
    rw [filter_image, card_image_of_injective]
    intro S S' h
    exact (disjSum_inj h).2
  · intro A _ A' _ hne
    show Disjoint (filter p (fibre g A)) (filter p (fibre g A'))
    rw [Finset.disjoint_left]
    intro T hT hT'
    simp only [fibre, mem_filter, mem_image, mem_powerset] at hT hT'
    obtain ⟨⟨S, _, rfl⟩, _⟩ := hT
    obtain ⟨⟨S', _, h⟩, _⟩ := hT'
    exact hne (disjSum_inj h).1.symm

theorem card_cubeExt (K : Finset (Finset α)) (g : Finset α → ℕ) :
    (cubeExt K g).card = ∑ A ∈ K, 2 ^ g A := by
  have h := card_filter_cubeExt K g (fun _ => True)
  simpa [card_powerset] using h

/-- In a cube, a fixed point lies in at most half of the subsets. -/
theorem two_mul_card_filter_mem_le (n i : ℕ) :
    2 * (((range n).powerset).filter (fun S => i ∈ S)).card ≤ 2 ^ n := by
  have hle : (((range n).powerset).filter (fun S => i ∈ S)).card ≤
      (((range n).powerset).filter (fun S => ¬ i ∈ S)).card := by
    apply card_le_card_of_injOn (fun S => S.erase i)
    · intro S hS
      simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS ⊢
      exact ⟨(erase_subset _ _).trans hS.1, notMem_erase _ _⟩
    · intro S hS S' hS' h
      simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS hS'
      have h' := congrArg (insert i) h
      rwa [insert_erase hS.2, insert_erase hS'.2] at h'
  have hsum := card_filter_add_card_filter_not (s := (range n).powerset)
    (fun S => i ∈ S)
  rw [card_powerset, card_range] at hsum
  omega

/-- **Cube extension (Lemma 1).** Assuming Frankl's conjecture, every nontrivial union-closed
family `K` with a monotone weight exponent `g` vanishing somewhere has an element carrying at least
half of the total weight `∑ A ∈ K, 2 ^ g A`. -/
theorem cube_extension (hF : Frankl) (K : Finset (Finset α)) (hK : UnionClosed K)
    (hne : ∃ A ∈ K, A.Nonempty) (g : Finset α → ℕ)
    (hmono : ∀ A ∈ K, ∀ B ∈ K, A ⊆ B → g A ≤ g B) (hzero : ∃ A ∈ K, g A = 0) :
    ∃ e : α, ∑ A ∈ K, 2 ^ g A ≤ 2 * ∑ A ∈ K.filter (fun A => e ∈ A), 2 ^ g A := by
  obtain ⟨A₁, hA₁, a, ha⟩ := hne
  have hne' : ∃ T ∈ cubeExt K g, T.Nonempty := by
    refine ⟨A₁.disjSum ∅, ?_, ⟨Sum.inl a, by simpa using ha⟩⟩
    rw [mem_cubeExt]
    exact ⟨A₁, hA₁, ∅, empty_subset _, rfl⟩
  obtain ⟨x, hx⟩ := hF (α ⊕ ℕ) (cubeExt K g) (unionClosed_cubeExt hK hmono) hne'
  rw [card_cubeExt, card_filter_cubeExt] at hx
  rcases x with e | i
  · refine ⟨e, ?_⟩
    have hEq : ∑ A ∈ K, (((range (g A)).powerset).filter
        (fun S => (Sum.inl e : α ⊕ ℕ) ∈ A.disjSum S)).card =
        ∑ A ∈ K.filter (fun A => e ∈ A), 2 ^ g A := by
      rw [sum_filter]
      refine sum_congr rfl fun A _ => ?_
      by_cases h : e ∈ A <;> simp [h, card_powerset]
    rw [hEq] at hx
    exact hx
  · exfalso
    obtain ⟨A₀, hA₀, hg₀⟩ := hzero
    have hlt : ∑ A ∈ K, 2 * (((range (g A)).powerset).filter
        (fun S => (Sum.inr i : α ⊕ ℕ) ∈ A.disjSum S)).card < ∑ A ∈ K, 2 ^ g A := by
      apply sum_lt_sum
      · intro A _
        simpa using two_mul_card_filter_mem_le (g A) i
      · refine ⟨A₀, hA₀, ?_⟩
        simp [hg₀]
    rw [mul_sum] at hx
    exact absurd hx (not_le.2 hlt)

/-! ### Symmetric powers (Lemma 2) -/

section SymmetricPower

variable {k : ℕ}

/-- The member of the `k`-fold product family attached to a tuple of members. -/
def tupleSet (A : Fin k → Finset α) : Finset (Σ _ : Fin k, α) := univ.sigma A

theorem mem_tupleSet {A : Fin k → Finset α} {i : Fin k} {a : α} :
    (⟨i, a⟩ : Σ _ : Fin k, α) ∈ tupleSet A ↔ a ∈ A i := by
  simp [tupleSet]

theorem tupleSet_injective : Function.Injective (tupleSet (α := α) (k := k)) := by
  intro A B h
  funext i
  ext a
  rw [← mem_tupleSet, ← mem_tupleSet, h]

theorem tupleSet_union (A B : Fin k → Finset α) :
    tupleSet A ∪ tupleSet B = tupleSet (fun i => A i ∪ B i) := by
  ext ⟨i, a⟩
  simp [tupleSet]

theorem tupleSet_subset {A B : Fin k → Finset α} :
    tupleSet A ⊆ tupleSet B ↔ ∀ i, A i ⊆ B i := by
  constructor
  · intro h i a ha
    exact mem_tupleSet.1 (h (mem_tupleSet.2 ha))
  · rintro h ⟨i, a⟩ ha
    exact mem_tupleSet.2 (h i (mem_tupleSet.1 ha))

/-- Recover the tuple from a subset of the product ground set. -/
def toTuple (T : Finset (Σ _ : Fin k, α)) : Fin k → Finset α :=
  fun i => (T.filter (fun p => p.1 = i)).image (fun p => p.2)

theorem toTuple_tupleSet (A : Fin k → Finset α) : toTuple (tupleSet A) = A := by
  funext i
  ext a
  simp only [toTuple, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨j, b⟩, ⟨hb, rfl⟩, rfl⟩
    exact mem_tupleSet.1 hb
  · intro ha
    exact ⟨⟨i, a⟩, ⟨mem_tupleSet.2 ha, rfl⟩, rfl⟩

/-- **Symmetric power (Lemma 2).** Assuming Frankl's conjecture, for a nontrivial union-closed
family `F`, and a weight exponent `G` on `(k+1)`-tuples of members that is monotone, invariant under
permutations of the coordinates and vanishes somewhere, some element `x` lies in the first
coordinate of tuples carrying at least half of the total weight `∑ 2 ^ G A`. -/
theorem symmetric_power (hF : Frankl) (F : Finset (Finset α)) (hUC : UnionClosed F)
    (hne : ∃ A ∈ F, A.Nonempty) (k : ℕ) (G : (Fin (k + 1) → Finset α) → ℕ)
    (hmono : ∀ A ∈ Fintype.piFinset (fun _ : Fin (k + 1) => F),
      ∀ B ∈ Fintype.piFinset (fun _ : Fin (k + 1) => F), (∀ i, A i ⊆ B i) → G A ≤ G B)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (k + 1))) (A : Fin (k + 1) → Finset α), G (A ∘ σ) = G A)
    (hzero : ∃ A ∈ Fintype.piFinset (fun _ : Fin (k + 1) => F), G A = 0) :
    ∃ x : α, ∑ A ∈ Fintype.piFinset (fun _ : Fin (k + 1) => F), 2 ^ G A ≤
      2 * ∑ A ∈ (Fintype.piFinset (fun _ : Fin (k + 1) => F)).filter (fun A => x ∈ A 0),
        2 ^ G A := by
  classical
  set P := Fintype.piFinset (fun _ : Fin (k + 1) => F) with hP
  have hUCK : UnionClosed (P.image tupleSet) := by
    intro T hT T' hT'
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hT
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hT'
    rw [tupleSet_union]
    refine mem_image.2 ⟨_, ?_, rfl⟩
    rw [hP, Fintype.mem_piFinset] at hA hB ⊢
    exact fun i => hUC _ (hA i) _ (hB i)
  have hneK : ∃ T ∈ P.image tupleSet, T.Nonempty := by
    obtain ⟨A₁, hA₁, a, ha⟩ := hne
    refine ⟨tupleSet (fun _ => A₁), mem_image.2 ⟨_, ?_, rfl⟩, ⟨⟨0, a⟩, mem_tupleSet.2 ha⟩⟩
    rw [hP, Fintype.mem_piFinset]
    exact fun _ => hA₁
  have hmonoK : ∀ T ∈ P.image tupleSet, ∀ T' ∈ P.image tupleSet, T ⊆ T' →
      G (toTuple T) ≤ G (toTuple T') := by
    intro T hT T' hT' hsub
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hT
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hT'
    rw [toTuple_tupleSet, toTuple_tupleSet]
    exact hmono A hA B hB (tupleSet_subset.1 hsub)
  have hzeroK : ∃ T ∈ P.image tupleSet, G (toTuple T) = 0 := by
    obtain ⟨A, hA, h0⟩ := hzero
    exact ⟨tupleSet A, mem_image.2 ⟨A, hA, rfl⟩, by rw [toTuple_tupleSet]; exact h0⟩
  obtain ⟨⟨c, x⟩, hx⟩ := cube_extension hF (P.image tupleSet) hUCK hneK
    (fun T => G (toTuple T)) hmonoK hzeroK
  refine ⟨x, ?_⟩
  rw [filter_image, sum_image (fun A _ B _ h => tupleSet_injective h),
    sum_image (fun A _ B _ h => tupleSet_injective h)] at hx
  simp only [toTuple_tupleSet, mem_tupleSet] at hx
  have hswap : ∑ A ∈ P.filter (fun A => x ∈ A c), 2 ^ G A =
      ∑ A ∈ P.filter (fun A => x ∈ A 0), 2 ^ G A := by
    refine sum_nbij' (fun A => A ∘ Equiv.swap 0 c) (fun A => A ∘ Equiv.swap 0 c) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      rw [mem_filter, hP, Fintype.mem_piFinset] at hA ⊢
      exact ⟨fun i => hA.1 _, by simpa using hA.2⟩
    · intro A hA
      rw [mem_filter, hP, Fintype.mem_piFinset] at hA ⊢
      exact ⟨fun i => hA.1 _, by simpa using hA.2⟩
    · intro A _
      funext i
      simp
    · intro A _
      funext i
      simp
    · intro A _
      rw [hsymm]
  rw [hswap] at hx
  exact hx

end SymmetricPower

end FranklA
