import Kazazi.Exits

/-!
# Exits in index form

For a duplicate-free `Q = Q₁ ++ Q₂` with `last Q₁ = x`, `head Q₂ = y`, an exit (`ExitOf F x y Q E`)
is given by a decomposition of `Q` itself (not of `Qᴿ`) aligned with `Q₁` (`exit_aligned`); it is a
Hamiltonian path of `F` if `Q₁`, `Q₂` are paths of `F` (`exit_ham`).
-/

namespace Kazazi

universe u

variable {V : Type u} {F : SimpleGraph V}

theorem no_rev_pair {Q A B C D : List V} {x y : V} (hnd : Q.Nodup) (h1 : Q = A ++ x :: y :: B)
    (h2 : Q.reverse = C ++ x :: y :: D) : False := by
  have h3 : Q = (D.reverse ++ [y]) ++ x :: C.reverse := by
    rw [← List.reverse_reverse Q, h2]; simp
  have := pos_unique (h1 ▸ hnd) (h1.symm.trans h3)
  obtain ⟨hA, hB⟩ := this
  have hyA : y ∈ A := by rw [hA]; simp
  rw [h1] at hnd
  have := (List.nodup_append.1 hnd).2.2 y hyA y (by simp) rfl
  exact this

/-- the aligned decomposition of an exit -/
def Aligned (F : SimpleGraph V) (x y : V) (Q₁ Q₂ X M Y : List V) : Prop :=
  M ≠ [] ∧
  ((X ++ M = Q₁ ∧ Y = Q₂ ∧ (∀ z ∈ X.getLast?, F.Adj x z) ∧ (∀ z ∈ M.head?, F.Adj y z)) ∨
   (X = Q₁ ∧ M ++ Y = Q₂ ∧ (∀ z ∈ M.getLast?, F.Adj x z) ∧ (∀ z ∈ Y.head?, F.Adj y z)))

theorem exit_aligned {x y : V} {Q Q₁ Q₂ E : List V} (hnd : Q.Nodup) (hQ : Q = Q₁ ++ Q₂)
    (hx : Q₁.getLast? = some x) (hy : Q₂.head? = some y) (h : ExitOf F x y Q E) :
    ∃ X M Y, Q = X ++ M ++ Y ∧ E = X ++ M.reverse ++ Y ∧ Aligned F x y Q₁ Q₂ X M Y := by
  obtain ⟨Q₁', rfl⟩ := List.getLast?_eq_some_iff.1 hx
  obtain ⟨Q₂', rfl⟩ := List.head?_eq_some_iff.1 hy
  have hQ' : Q = Q₁' ++ x :: y :: Q₂' := by rw [hQ]; simp
  obtain ⟨X, M, Y, hP, hE, hc⟩ := h
  rcases hP with hP | hP
  · refine ⟨X, M, Y, hP, hE, ?_⟩
    rcases hc with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · obtain ⟨M', rfl⟩ := List.getLast?_eq_some_iff.1 h1
      obtain ⟨Y', rfl⟩ := List.head?_eq_some_iff.1 h2
      have e2 : Q = (X ++ M') ++ x :: (y :: Y') := by rw [hP]; simp
      obtain ⟨e3, e4⟩ := pos_unique (hQ' ▸ hnd) (hQ'.symm.trans e2)
      refine ⟨by simp, Or.inl ⟨by rw [e3]; simp, by rw [e4], h3, h4⟩⟩
    · obtain ⟨X', rfl⟩ := List.getLast?_eq_some_iff.1 h1
      obtain ⟨M', rfl⟩ := List.head?_eq_some_iff.1 h2
      have e2 : Q = X' ++ x :: ((y :: M') ++ Y) := by rw [hP]; simp
      obtain ⟨e3, e4⟩ := pos_unique (hQ' ▸ hnd) (hQ'.symm.trans e2)
      refine ⟨by simp, Or.inr ⟨by rw [e3], by rw [e4], h3, h4⟩⟩
  · exfalso
    rcases hc with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩
    · obtain ⟨M', rfl⟩ := List.getLast?_eq_some_iff.1 h1
      obtain ⟨Y', rfl⟩ := List.head?_eq_some_iff.1 h2
      exact no_rev_pair hnd hQ' (C := X ++ M') (D := Y') (by rw [hP]; simp)
    · obtain ⟨X', rfl⟩ := List.getLast?_eq_some_iff.1 h1
      obtain ⟨M', rfl⟩ := List.head?_eq_some_iff.1 h2
      exact no_rev_pair hnd hQ' (C := X') (D := M' ++ Y) (by rw [hP]; simp)

theorem exit_ham [Fintype V] {x y : V} {Q Q₁ Q₂ X M Y : List V} (hnd : Q.Nodup)
    (hall : ∀ z, z ∈ Q) (hQ : Q = X ++ M ++ Y) (hQ₁ : Q₁.IsChain F.Adj) (hQ₂ : Q₂.IsChain F.Adj)
    (hx : Q₁.getLast? = some x) (hy : Q₂.head? = some y) (h : Aligned F x y Q₁ Q₂ X M Y) :
    IsHamPath F (X ++ M.reverse ++ Y) := by
  have hperm : (X ++ M.reverse ++ Y).Perm Q := by
    rw [hQ]; exact ((List.reverse_perm M).append_left X).append_right Y
  refine ⟨hperm.nodup_iff.2 hnd, fun z => hperm.mem_iff.2 (hall z), ?_⟩
  obtain ⟨hM, h⟩ := h
  rcases h with ⟨e1, rfl, h3, h4⟩ | ⟨rfl, e2, h3, h4⟩
  · rw [← e1] at hQ₁ hx
    have hXc := (List.isChain_append.1 hQ₁).1
    have hMc := (List.isChain_append.1 hQ₁).2.1
    have hMl : M.getLast? = some x := by
      rw [List.getLast?_append_of_ne_nil _ hM] at hx; exact hx
    rw [List.isChain_append, List.isChain_append]
    refine ⟨⟨hXc, chain_reverse_iff.2 hMc, ?_⟩, hQ₂, ?_⟩
    · intro a ha b hb
      rw [List.head?_reverse, hMl] at hb; cases hb
      exact (h3 a ha).symm
    · intro a ha b hb
      rw [List.getLast?_append_of_ne_nil _ (by simpa using hM), List.getLast?_reverse] at ha
      rw [hy] at hb; cases hb
      exact (h4 a ha).symm
  · rw [← e2] at hQ₂ hy
    have hMc := (List.isChain_append.1 hQ₂).1
    have hYc := (List.isChain_append.1 hQ₂).2.1
    have hMh : M.head? = some y := by
      rw [List.head?_append_of_ne_nil _ hM] at hy; exact hy
    rw [List.isChain_append, List.isChain_append]
    refine ⟨⟨hQ₁, chain_reverse_iff.2 hMc, ?_⟩, hYc, ?_⟩
    · intro a ha b hb
      rw [hx] at ha; cases ha
      rw [List.head?_reverse] at hb
      exact h3 b hb
    · intro a ha b hb
      rw [List.getLast?_append_of_ne_nil _ (by simpa using hM), List.getLast?_reverse, hMh] at ha
      cases ha
      exact h4 b hb

/-- adjacency at a boundary of `P = L ++ R` other than the junction -/
theorem adj_boundary {L R : List V} (hL : L.IsChain F.Adj) (hR : R.IsChain F.Adj) {j : Nat}
    (hj0 : 0 < j) (hjn : j < (L ++ R).length) (hjm : j ≠ L.length) {a b : V}
    (ha : ((L ++ R).take j).getLast? = some a) (hb : ((L ++ R).drop j).head? = some b) :
    F.Adj a b := by
  have hjn' : j < L.length + R.length := by simpa using hjn
  rcases Nat.lt_or_gt_of_ne hjm with h | h
  · rw [List.take_append_of_le_length (by omega)] at ha
    rw [List.drop_append_of_le_length (by omega),
      List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by simp; omega))] at hb
    have := List.isChain_append.1 ((List.take_append_drop j L).symm ▸ hL)
    exact this.2.2 a ha b hb
  · rw [List.take_append, List.take_of_length_le (by omega),
      List.getLast?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by simp; omega))] at ha
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append] at hb
    have := List.isChain_append.1 ((List.take_append_drop (j - L.length) R).symm ▸ hR)
    exact this.2.2 a ha b hb

end Kazazi
