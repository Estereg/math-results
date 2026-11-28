import Graffiti343.Defs

/-!
# Fact 1: `A(G) ≥ ⌊n/2⌋` for every finite simple graph

The `⌊n/2⌋` smallest degrees sum to at most the remaining ones, hence to at most half of the
degree sum.
-/

namespace Graffiti343

open Finset SimpleGraph

variable {V : Type*} [Fintype V]

/-- In a non-decreasing list, the first `k` terms sum to at most the rest when `k ≤ length - k`. -/
theorem two_mul_sum_take_le {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) {k : ℕ}
    (hk : k ≤ l.length - k) : 2 * (l.take k).sum ≤ l.sum := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp
  have hsplit : l.sum = (l.take k).sum + (l.drop k).sum := by
    rw [← List.sum_append, List.take_append_drop]
  obtain ⟨c, rest, hd⟩ : ∃ c rest, l.drop k = c :: rest := by
    cases h : l.drop k with
    | nil => simp at h; omega
    | cons c rest => exact ⟨c, rest, rfl⟩
  have hdpair : (c :: rest).Pairwise (· ≤ ·) := hd ▸ hl.sublist (List.drop_sublist _ _)
  have hlow : ∀ y ∈ l.drop k, c ≤ y := by
    rw [hd]
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_rfl
    · exact List.rel_of_pairwise_cons hdpair hy
  have hup : ∀ x ∈ l.take k, x ≤ c := fun x hx =>
    hl.rel_of_mem_take_of_mem_drop hx (by rw [hd]; exact List.mem_cons_self)
  have h1 : (l.take k).sum ≤ (l.take k).length • c := List.sum_le_length_nsmul _ _ hup
  have h2 : (l.drop k).length • c ≤ (l.drop k).sum := List.length_nsmul_le_sum _ _ hlow
  simp only [List.length_take, List.length_drop, smul_eq_mul] at h1 h2
  have h3 : min k l.length * c ≤ (l.length - k) * c :=
    Nat.mul_le_mul_right _ (le_trans (min_le_left _ _) hk)
  omega

theorem degreeSeq_pairwise (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeSeq G).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

theorem length_degreeSeq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeSeq G).length = Fintype.card V := by
  simp [degreeSeq, Multiset.length_sort, Finset.card_univ]

/-- The sum of the degree sequence is twice the number of edges (so "half the sum" in Def. 89
is the size of `G`). -/
theorem sum_degreeSeq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeSeq G).sum = 2 * #G.edgeFinset := by
  have h : ((degreeSeq G : List ℕ) : Multiset ℕ) = Finset.univ.val.map fun v => G.degree v :=
    Multiset.sort_eq _ _
  rw [← G.sum_degrees_eq_twice_card_edges, ← Multiset.sum_coe, h]
  rfl

/-- **Fact 1.** For every finite simple graph, `⌊n/2⌋ ≤ A(G)`. -/
theorem half_card_le_annihilationNumber (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V / 2 ≤ annihilationNumber G := by
  apply Nat.le_findGreatest (Nat.div_le_self _ _)
  apply two_mul_sum_take_le (degreeSeq_pairwise G)
  rw [length_degreeSeq]
  omega

end Graffiti343
