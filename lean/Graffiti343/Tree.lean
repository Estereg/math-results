import Graffiti343.Defs

/-!
# Basic tree facts used for Conjecture 343

* closure: a nonempty vertex set closed under adjacency in a connected graph is everything;
* leaves: a leaf has exactly one neighbour, and in a tree with `n ≥ 3` no support vertex is a
  leaf;
* depth from a root `r` (the length of the unique `r`-path): every vertex `x ≠ r` has a
  neighbour `a` with `depth a + 1 = depth x`, and every other neighbour `b` of `x` has
  `depth b = depth x + 1`.
-/

namespace Graffiti343

open Finset SimpleGraph

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

set_option linter.unusedSectionVars false

theorem mem_of_closed_of_walk {X : Set V} (hcl : ∀ x ∈ X, ∀ y, T.Adj x y → y ∈ X) :
    ∀ {u w : V} (_ : T.Walk u w), u ∈ X → w ∈ X
  | _, _, .nil, hu => hu
  | _, _, .cons h p, hu => mem_of_closed_of_walk hcl p (hcl _ hu _ h)

/-- In a connected graph, a nonempty set of vertices closed under adjacency is everything. -/
theorem forall_mem_of_closed (hc : T.Connected) {X : Set V} {x₀ : V} (h₀ : x₀ ∈ X)
    (hcl : ∀ x ∈ X, ∀ y, T.Adj x y → y ∈ X) (v : V) : v ∈ X :=
  mem_of_closed_of_walk hcl (hc.preconnected x₀ v).some h₀

/-- A vertex of degree one has only one neighbour. -/
theorem eq_of_adj_of_degree_one {l a b : V} (hl : T.degree l = 1) (ha : T.Adj l a)
    (hb : T.Adj l b) : a = b := by
  obtain ⟨u, -, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  exact (hu a ha).trans (hu b hb).symm

/-- Two vertices `a ≠ b` adjacent to `y` exhaust the neighbours of `y` when `deg y = 2`. -/
theorem eq_or_eq_of_degree_two [DecidableEq V] {y a b z : V} (hy : T.degree y = 2)
    (ha : T.Adj y a) (hb : T.Adj y b) (hab : a ≠ b) (hz : T.Adj y z) : z = a ∨ z = b := by
  have hsub : ({a, b} : Finset V) ⊆ T.neighborFinset y := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · simpa using ha
    · rw [mem_singleton.mp hw]; simpa using hb
  have heq : ({a, b} : Finset V) = T.neighborFinset y :=
    eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hy, card_pair hab])
  have : z ∈ ({a, b} : Finset V) := by rw [heq]; simpa using hz
  simpa using this

/-- In a connected graph on at least three vertices, the neighbour of a leaf is not a leaf. -/
theorem degree_ne_one_of_adj_leaf [DecidableEq V] (hc : T.Connected)
    (hn : 2 < Fintype.card V) {l s : V} (hl : T.degree l = 1) (hs : T.Adj l s) :
    T.degree s ≠ 1 := by
  intro hs1
  have hcl : ∀ x ∈ ({l, s} : Set V), ∀ y, T.Adj x y → y ∈ ({l, s} : Set V) := by
    intro x hx y hxy
    rcases hx with rfl | hx
    · exact Or.inr (eq_of_adj_of_degree_one hl hxy hs)
    · rw [Set.mem_singleton_iff.mp hx] at hxy
      exact Or.inl (eq_of_adj_of_degree_one hs1 hxy hs.symm)
  have hall := forall_mem_of_closed hc (Set.mem_insert l {s}) hcl
  have : (univ : Finset V) ⊆ {l, s} := fun v _ => by
    rcases hall v with h | h
    · simp [h]
    · simp [Set.mem_singleton_iff.mp h]
  have := card_le_card this
  rw [card_univ] at this
  have := card_le_two (a := l) (b := s)
  omega

theorem degree_pos (hc : T.Connected) (hn : 1 < Fintype.card V) (v : V) : 0 < T.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  exact hc.preconnected.degree_pos_of_nontrivial v

/-! ### Depth from a root -/

/-- The unique path from `r` to `y` in a tree. -/
noncomputable def rootPath (hT : T.IsTree) (r y : V) : T.Walk r y :=
  ((hT.existsUnique_path r y).exists).choose

theorem rootPath_isPath (hT : T.IsTree) (r y : V) : (rootPath hT r y).IsPath :=
  ((hT.existsUnique_path r y).exists).choose_spec

/-- `depth y` = distance from the root `r` along the unique path. -/
noncomputable def depth (hT : T.IsTree) (r y : V) : ℕ := (rootPath hT r y).length

/-- Every vertex `x ≠ r` has a parent `a` (one step closer to `r`); every other neighbour of `x`
is one step farther from `r`. -/
theorem exists_parent (hT : T.IsTree) (r : V) {x : V} (hx : x ≠ r) :
    ∃ a, T.Adj a x ∧ depth hT r a + 1 = depth hT r x ∧
      ∀ b, T.Adj x b → b ≠ a → depth hT r b = depth hT r x + 1 := by
  set P := rootPath hT r x with hP
  have hnil : ¬ P.Nil := Walk.not_nil_of_ne (Ne.symm hx)
  refine ⟨P.penultimate, P.adj_penultimate hnil, ?_, ?_⟩
  · have hmem : P.penultimate ∈ P.support := Walk.getVert_mem_support _ _
    have h := hT.isAcyclic.path_concat (rootPath_isPath hT r P.penultimate)
      (rootPath_isPath hT r x) (P.adj_penultimate hnil) hmem
    have hl := congrArg Walk.length h
    rw [Walk.length_concat] at hl
    exact hl.symm
  · intro b hxb hba
    by_cases hb : x ∈ (rootPath hT r b).support
    · have h := hT.isAcyclic.path_concat (rootPath_isPath hT r x) (rootPath_isPath hT r b) hxb hb
      unfold depth
      rw [h, Walk.length_concat]
    · have hbP : b ∈ P.support :=
        hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (rootPath_isPath hT r x)
          (rootPath_isPath hT r b) hxb hb
      exact absurd (hT.isAcyclic.eq_penultimate_of_adj_end (rootPath_isPath hT r x) hxb hbP) hba

/-- The parent of a non-root vertex is a leaf only if it is the root. -/
theorem parent_leaf_eq_root (hT : T.IsTree) (r : V) {x a : V} (hx : x ≠ r) (hax : T.Adj a x)
    (hd : depth hT r a + 1 = depth hT r x) (ha : T.degree a = 1) : a = r := by
  by_contra har
  obtain ⟨a', ha'a, hd', -⟩ := exists_parent hT r har
  have : a' = x := eq_of_adj_of_degree_one ha ha'a.symm hax
  subst this
  omega

end Graffiti343
