import Kazazi.KL.ClassWorld
import Kazazi.KL.Bounds
import Kazazi.KL.Aligned
import Mathlib.Data.Finset.Sort

/-!
# §5: every configuration of the Key Lemma is a model of its class world

`reduce`: from the hypotheses of the Key Lemma, the boundaries `0, n, m, j-1, c₁, c₂*` cut `P` into
`k ≤ 5` pieces; the class `d` (with `d.wf`) and the pieces give a model, at the level of pieces, of
`gworld d` in which `X` evaluates to the exit `E` of `P` and `X'` to the exit `E'` of `P'` (or its
reversal).
-/

namespace Kazazi.KL

open Kazazi Kazazi.Calc

universe u

variable {V : Type u}

/-- the orientation of `P' = Aᴿ ++ B` (PROOF.md §5, "Orientation of P'") -/
theorem orient_P' {F : SimpleGraph V} {u v : V} {L R A B : List V}
    (hL : L.IsChain F.Adj) (hR : R.IsChain F.Adj) (hu : L.getLast? = some u)
    (hv : R.head? = some v) (hAB : L ++ R = A ++ B) {a b : V} (ha : A.head? = some a)
    (hb : B.head? = some b) (hab : F.Adj a b) (hlen : A.length ≠ L.length) :
    ∃ Q₁ Q₂ : List V, ∃ x y : V, A.reverse ++ B = Q₁ ++ Q₂ ∧ Q₁.getLast? = some x ∧
      Q₂.head? = some y ∧ Q₁.IsChain F.Adj ∧ Q₂.IsChain F.Adj ∧
      ((A.length < L.length ∧ x = u ∧ y = v ∧ Q₁.length = L.length) ∨
       (L.length < A.length ∧ x = v ∧ y = u ∧ Q₁.length = A.length - L.length)) := by
  rcases List.append_eq_append_iff.1 hAB with ⟨R₁, hA, hR'⟩ | ⟨L₂, hL', hB⟩
  · -- `A = L ++ R₁`: `v` precedes `u` in `P'`
    have hlt : L.length < A.length := by
      rw [hA, List.length_append]
      have : R₁ ≠ [] := by rintro rfl; simp [hA] at hlen
      have := List.length_pos_iff.2 this; omega
    have hR₁ : R₁ ≠ [] := by rintro rfl; simp [hA] at hlen
    have hL0 : L ≠ [] := by rintro rfl; simp at hu
    refine ⟨R₁.reverse, L.reverse ++ B, v, u, by rw [hA]; simp, ?_, ?_, ?_, ?_,
      Or.inr ⟨hlt, rfl, rfl, by rw [hA]; simp⟩⟩
    · rw [List.getLast?_reverse]; rw [hR', List.head?_append_of_ne_nil _ hR₁] at hv; exact hv
    · rw [List.head?_append_of_ne_nil _ (by simpa using hL0), List.head?_reverse]; exact hu
    · exact chain_reverse_iff.2 (hR' ▸ hR).left_of_append
    · refine List.isChain_append.2 ⟨chain_reverse_iff.2 hL, (hR' ▸ hR).right_of_append, ?_⟩
      intro x hx y hy
      rw [List.getLast?_reverse] at hx
      have : L.head? = A.head? := by rw [hA, List.head?_append_of_ne_nil _ hL0]
      rw [this, ha] at hx; rw [hb] at hy; cases hx; cases hy; exact hab
  · -- `L = A ++ L₂`: `u` precedes `v` in `P'`
    have hL₂ : L₂ ≠ [] := by rintro rfl; simp [hL'] at hlen
    have hlt : A.length < L.length := by
      rw [hL', List.length_append]; have := List.length_pos_iff.2 hL₂; omega
    have hA0 : A ≠ [] := by rintro rfl; simp at ha
    refine ⟨A.reverse ++ L₂, R, u, v, by rw [hB]; simp, ?_, hv, ?_, hR,
      Or.inl ⟨hlt, rfl, rfl, by rw [hL']; simp⟩⟩
    · rw [List.getLast?_append_of_ne_nil _ hL₂]
      rw [hL', List.getLast?_append_of_ne_nil _ hL₂] at hu; exact hu
    · rw [hL'] at hL
      refine List.isChain_append.2 ⟨chain_reverse_iff.2 hL.left_of_append, hL.right_of_append, ?_⟩
      intro x hx y hy
      rw [List.getLast?_reverse, ha] at hx
      rw [hB, List.head?_append_of_ne_nil _ hL₂] at hb
      rw [hb] at hy; cases hx; cases hy; exact hab

/-- `c` is the exit boundary of an aligned decomposition `X ++ M ++ Y` w.r.t. junction `μ` -/
def exitPos (μ : Nat) (X M : List V) : Nat :=
  if X.length < μ then X.length else (X ++ M).length

theorem exitPos_facts {F : SimpleGraph V} {x y : V} {Q₁ Q₂ X M Y : List V}
    (h : Aligned F x y Q₁ Q₂ X M Y) :
    min (exitPos Q₁.length X M) Q₁.length = X.length ∧
    max (exitPos Q₁.length X M) Q₁.length = (X ++ M).length ∧
    exitPos Q₁.length X M ≠ Q₁.length ∧
    (exitPos Q₁.length X M < Q₁.length →
      (∀ z ∈ X.getLast?, F.Adj x z) ∧ (∀ z ∈ M.head?, F.Adj y z)) ∧
    (Q₁.length < exitPos Q₁.length X M →
      (∀ z ∈ M.getLast?, F.Adj x z) ∧ (∀ z ∈ Y.head?, F.Adj y z)) := by
  obtain ⟨hM, h⟩ := h
  have hMl := List.length_pos_iff.2 hM
  unfold exitPos
  rcases h with ⟨e1, -, h3, h4⟩ | ⟨rfl, -, h3, h4⟩
  · have : X.length < Q₁.length := by rw [← e1, List.length_append]; omega
    rw [if_pos this]
    have e2 : (X ++ M).length = Q₁.length := by rw [e1]
    rw [List.length_append] at e2
    simp only [List.length_append]
    refine ⟨by omega, by omega, by omega, fun _ => ⟨h3, h4⟩, fun h => by omega⟩
  · simp only [lt_irrefl, ↓reduceIte, List.length_append]
    refine ⟨by omega, by omega, by omega, fun h => by omega, fun _ => ⟨h3, h4⟩⟩

theorem exitPos_le {F : SimpleGraph V} {x y : V} {Q₁ Q₂ X M Y Q : List V}
    (h : Aligned F x y Q₁ Q₂ X M Y) (hQ : Q = X ++ M ++ Y) :
    exitPos Q₁.length X M ≤ Q.length := by
  unfold exitPos; split <;> (rw [hQ]; simp only [List.length_append]; omega)

/-! ### sorted boundary lists -/

theorem idx_spec (S : Finset ℕ) {x : ℕ} (hx : x ∈ S) :
    (S.sort (· ≤ ·)).idxOf x < (S.sort (· ≤ ·)).length ∧
      bget (S.sort (· ≤ ·)) ((S.sort (· ≤ ·)).idxOf x) = x := by
  have hm : x ∈ S.sort (· ≤ ·) := (Finset.mem_sort _).2 hx
  have h1 := List.idxOf_lt_length_of_mem hm
  exact ⟨h1, by rw [bget_eq h1, List.getElem_idxOf h1]⟩

theorem bget_mem (S : Finset ℕ) {t : ℕ} (ht : t < (S.sort (· ≤ ·)).length) :
    bget (S.sort (· ≤ ·)) t ∈ S := by
  rw [bget_eq ht]; exact (Finset.mem_sort _).1 (List.getElem_mem ht)

theorem goodBounds_of (P : List V) (S : Finset ℕ) (h0 : 0 ∈ S) (hn : P.length ∈ S)
    (hle : ∀ x ∈ S, x ≤ P.length) (hn0 : 0 < P.length) : GoodBounds P (S.sort (· ≤ ·)) := by
  have hsorted : (S.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have hlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  have hcard : 2 ≤ S.card := Finset.one_lt_card.2 ⟨0, h0, P.length, hn, by omega⟩
  have mono : ∀ i j, i ≤ j → j < (S.sort (· ≤ ·)).length →
      bget (S.sort (· ≤ ·)) i ≤ bget (S.sort (· ≤ ·)) j := by
    intro i j hij hj
    rcases Nat.lt_or_eq_of_le hij with h | rfl
    · rw [bget_eq (by omega), bget_eq hj]
      exact (List.pairwise_iff_getElem.1 hsorted i j (by omega) hj h).le
    · exact le_refl _
  refine ⟨hsorted, by omega, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := idx_spec S h0
    have := mono 0 _ (Nat.zero_le _) h1
    omega
  · obtain ⟨h1, h2⟩ := idx_spec S hn
    have := mono ((S.sort (· ≤ ·)).idxOf P.length) ((S.sort (· ≤ ·)).length - 1) (by omega)
      (by omega)
    have := hle _ (bget_mem S (t := (S.sort (· ≤ ·)).length - 1) (by omega))
    omega

end Kazazi.KL
