import Graffiti343.Sharp

/-!
# Tools for the longest-path induction (Appendix A)

* `induce_degree`: degrees in an induced subgraph `T[S]`, as a count of neighbours in `S`.
* Forest formula (`two_mul_card_cc_add_sum_degree`): in an acyclic graph,
  `2 · #components + Σ deg = 2 n`.
* Insertion formula (`kappa_insert`): for `A ⊆ V` in an acyclic `T` and `v ∉ A`,
  `κ(A ∪ {v}) + #(N(v) ∩ A) = κ(A) + 1`, where `κ(A)` is the number of components of `T[A]`.
* Transfer of `γt`, `c(<D₂>)`, `ε` and connectivity from `T[S]` to data on `V`.

None of this uses the support bound.
-/

namespace Graffiti343

open Finset SimpleGraph

set_option linter.unusedSectionVars false

/-! ### Degrees in induced subgraphs -/

section Induce

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- The degree of `x` in `H[s]` is the number of its `H`-neighbours in `s`. -/
theorem induce_degree_eq (s : Set W) [Fintype s] [DecidablePred (· ∈ s)]
    [DecidableRel (H.induce s).Adj] (x : s) :
    (H.induce s).degree x = ((H.neighborFinset x).filter (· ∈ s)).card := by
  rw [← card_neighborFinset_eq_degree]
  refine card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    simp only [mem_neighborFinset, comap_adj, Function.Embedding.coe_subtype] at hy
    simp [hy, y.2]
  · intro a _ b _ h
    exact Subtype.ext h
  · intro y hy
    simp only [mem_filter, mem_neighborFinset] at hy
    exact ⟨⟨y, hy.2⟩, by simpa [mem_neighborFinset] using hy.1, rfl⟩

end Induce

/-! ### The forest formula -/

section Forest

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

open Classical in
/-- Sum of degrees over one component of an acyclic graph. -/
theorem sum_degree_component (h : H.IsAcyclic) (c : H.ConnectedComponent) :
    2 + ∑ v ∈ univ.filter (fun v => H.connectedComponentMk v = c), H.degree v =
      2 * (univ.filter (fun v => H.connectedComponentMk v = c)).card := by
  classical
  set F := univ.filter (fun v => H.connectedComponentMk v = c) with hF
  have hmem : ∀ v, v ∈ c.supp ↔ v ∈ F := fun v => by
    simp [hF, ConnectedComponent.mem_supp_iff]
  have htree := h.isTree_connectedComponent c
  set G := c.toSimpleGraph with hG
  have hE := htree.card_edgeFinset
  have hS := G.sum_degrees_eq_twice_card_edges
  have hcard : Fintype.card c = F.card := by
    convert Fintype.card_of_subtype F (fun v => (hmem v).symm)
  have hdeg : ∀ x : c, G.degree x = H.degree x.1 := by
    intro x
    rw [hG, ConnectedComponent.toSimpleGraph, induce_degree_eq, ← card_neighborFinset_eq_degree]
    congr 1
    apply filter_true_of_mem
    intro y hy
    exact c.mem_supp_of_adj_mem_supp x.2 ((H.mem_neighborFinset _ _).mp hy)
  have hsum : ∑ x : c, G.degree x = ∑ v ∈ F, H.degree v := by
    simp_rw [hdeg]
    convert (Finset.sum_subtype F (fun v => (hmem v).symm) (fun v => H.degree v)).symm
  have e1 : ∑ x : c, G.degree x + 2 = 2 * Fintype.card c := by
    have hS' : ∑ x : c, G.degree x = 2 * #G.edgeFinset := by convert hS
    have hE' : #G.edgeFinset + 1 = Fintype.card c := by convert hE
    omega
  rw [← hcard, ← hsum]
  omega

/-- **Forest formula.** In an acyclic graph, `2 · #components + Σ deg = 2 n`. -/
theorem two_mul_card_cc_add_sum_degree (h : H.IsAcyclic) :
    2 * Nat.card H.ConnectedComponent + ∑ v, H.degree v = 2 * Fintype.card W := by
  classical
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have h1 := Finset.sum_fiberwise (s := (univ : Finset W)) (g := H.connectedComponentMk)
    (f := fun v => H.degree v)
  have h2 := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset W)) (t := univ)
    (f := H.connectedComponentMk) (fun _ _ => mem_univ _)
  have h3 : ∑ c : H.ConnectedComponent,
      (2 + ∑ v ∈ univ.filter (fun v => H.connectedComponentMk v = c), H.degree v) =
      ∑ c : H.ConnectedComponent,
        2 * (univ.filter (fun v => H.connectedComponentMk v = c)).card :=
    sum_congr rfl fun c _ => sum_degree_component h c
  rw [sum_add_distrib, ← mul_sum, h1, sum_const, card_univ, smul_eq_mul] at h3
  rw [card_univ] at h2
  rw [h2]
  omega

end Forest

/-! ### Components of induced subgraphs of an acyclic graph -/

section Kappa

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- `κ(A)`: the number of connected components of `T[A]`. -/
noncomputable def kappa (T : SimpleGraph V) (A : Finset V) : ℕ :=
  Nat.card (T.induce (A : Set V)).ConnectedComponent

/-- The number of neighbours of `v` in `A`. -/
def nbrIn (T : SimpleGraph V) [DecidableRel T.Adj] (A : Finset V) (v : V) : ℕ :=
  (A.filter (T.Adj v)).card

theorem induce_degree_eq_nbrIn (A : Finset V) [DecidableRel (T.induce (A : Set V)).Adj]
    (x : (A : Set V)) : (T.induce (A : Set V)).degree x = nbrIn T A x.1 := by
  classical
  rw [induce_degree_eq, nbrIn]
  congr 1
  ext y
  simp [mem_neighborFinset, and_comm]

/-- The forest formula for `T[A]`. -/
theorem two_mul_kappa_add_sum (h : T.IsAcyclic) (A : Finset V) :
    2 * kappa T A + ∑ v ∈ A, nbrIn T A v = 2 * A.card := by
  classical
  have hf := two_mul_card_cc_add_sum_degree (h.induce (A : Set V))
  unfold kappa
  have hs : ∑ x : (A : Set V), (T.induce (A : Set V)).degree x = ∑ v ∈ A, nbrIn T A v := by
    simp_rw [induce_degree_eq_nbrIn]
    exact Finset.sum_subtype A (fun v => by simp) (fun v => nbrIn T A v) |>.symm
  rw [hs] at hf
  simpa using hf

/-- **Insertion formula.** `κ(A ∪ {v}) + #(N(v) ∩ A) = κ(A) + 1` for `v ∉ A`. -/
theorem kappa_insert (h : T.IsAcyclic) {A : Finset V} {v : V} (hv : v ∉ A) :
    kappa T (insert v A) + nbrIn T A v = kappa T A + 1 := by
  have e1 := two_mul_kappa_add_sum h (insert v A)
  have e2 := two_mul_kappa_add_sum h A
  rw [sum_insert hv, card_insert_of_notMem hv] at e1
  have hvv : nbrIn T (insert v A) v = nbrIn T A v := by
    unfold nbrIn
    rw [filter_insert]
    simp
  have hu : ∀ u ∈ A, nbrIn T (insert v A) u = nbrIn T A u + if T.Adj u v then 1 else 0 := by
    intro u _
    unfold nbrIn
    rw [filter_insert]
    split_ifs with huv
    · rw [card_insert_of_notMem (by simp [hv])]
    · rfl
  rw [hvv, sum_congr rfl hu, sum_add_distrib, sum_boole] at e1
  have hc : (A.filter fun u => T.Adj u v).card = nbrIn T A v := by
    unfold nbrIn
    congr 1
    ext u
    simp [T.adj_comm]
  simp only [Nat.cast_id] at e1
  rw [hc] at e1
  omega

theorem kappa_insert_le (h : T.IsAcyclic) {A : Finset V} {v : V} (hv : v ∉ A) :
    kappa T (insert v A) ≤ kappa T A + 1 := by
  have := kappa_insert h hv; omega

/-- If `v` has a neighbour in `A`, inserting `v` does not raise `κ`. -/
theorem kappa_insert_le_of_adj (h : T.IsAcyclic) {A : Finset V} {v w : V} (hv : v ∉ A)
    (hw : w ∈ A) (hvw : T.Adj v w) : kappa T (insert v A) ≤ kappa T A := by
  have := kappa_insert h hv
  have : 0 < nbrIn T A v := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hvw⟩⟩
  omega

/-- If `v` has no neighbour in `A`, inserting `v` raises `κ` by one. -/
theorem kappa_insert_of_isolated (h : T.IsAcyclic) {A : Finset V} {v : V} (hv : v ∉ A)
    (hiso : ∀ w ∈ A, ¬ T.Adj v w) : kappa T (insert v A) = kappa T A + 1 := by
  have := kappa_insert h hv
  have : nbrIn T A v = 0 := by
    unfold nbrIn
    rw [card_eq_zero, filter_eq_empty_iff]
    exact hiso
  omega

/-- If `v` has at most one neighbour in `A`, inserting `v` does not lower `κ`. -/
theorem le_kappa_insert (h : T.IsAcyclic) {A : Finset V} {v : V} (hv : v ∉ A)
    (h1 : nbrIn T A v ≤ 1) : kappa T A ≤ kappa T (insert v A) := by
  have := kappa_insert h hv; omega

theorem kappa_pos {A : Finset V} (hA : A.Nonempty) : 0 < kappa T A := by
  obtain ⟨v, hv⟩ := hA
  unfold kappa
  have : Nonempty (T.induce (A : Set V)).ConnectedComponent :=
    ⟨(T.induce (A : Set V)).connectedComponentMk ⟨v, hv⟩⟩
  exact Nat.card_pos

theorem numCompDegTwo_eq_kappa : numCompDegTwo T = kappa T (degTwo T) := rfl

end Kappa

/-! ### Total dominating sets -/

section TDS

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}

theorem exists_min_tds' (hne : ∀ v, ∃ w, G.Adj v w) :
    ∃ D : Finset W, IsTotalDominating G D ∧ D.card = totalDominationNumber G := by
  apply Nat.sInf_mem (s := {k | ∃ D : Finset W, IsTotalDominating G D ∧ D.card = k})
  exact ⟨_, univ, fun v => (hne v).imp fun _ hw => ⟨mem_univ _, hw⟩, rfl⟩

/-- The only neighbour of a leaf lies in every total dominating set. -/
theorem mem_of_tds_of_leaf [DecidableRel G.Adj] {D : Finset W} (hD : IsTotalDominating G D)
    {l s : W} (hl : G.degree l = 1) (hls : G.Adj l s) : s ∈ D := by
  obtain ⟨w, hw, hlw⟩ := hD l
  rwa [eq_of_adj_of_degree_one hl hlw hls] at hw

/-- **Swap.** If `l` is a leaf with neighbour `s`, `deg s = 2`, and `t ≠ l` is the other
neighbour of `s`, then every TDS can be replaced by one, no larger, that contains `s` and `t`. -/
theorem exists_tds_swap [DecidableRel G.Adj] {D : Finset W} (hD : IsTotalDominating G D)
    {l s t : W} (hl : G.degree l = 1) (hls : G.Adj l s) (hs : G.degree s = 2) (hst : G.Adj s t)
    (htl : t ≠ l) :
    ∃ D₂ : Finset W, IsTotalDominating G D₂ ∧ D₂.card ≤ D.card ∧ s ∈ D₂ ∧ t ∈ D₂ := by
  have hsD := mem_of_tds_of_leaf hD hl hls
  by_cases htD : t ∈ D
  · exact ⟨D, hD, le_rfl, hsD, htD⟩
  obtain ⟨w, hw, hsw⟩ := hD s
  have hwl : w = l := by
    rcases eq_or_eq_of_degree_two hs hls.symm hst htl.symm hsw with h | h
    · exact h
    · exact absurd (h ▸ hw) htD
  subst hwl
  refine ⟨insert t (D.erase w), ?_, ?_, ?_, mem_insert_self _ _⟩
  · intro v
    obtain ⟨x, hx, hvx⟩ := hD v
    by_cases hxw : x = w
    · subst hxw
      have : v = s := eq_of_adj_of_degree_one hl hvx.symm hls
      subst this
      exact ⟨t, mem_insert_self _ _, hst⟩
    · exact ⟨x, mem_insert_of_mem (mem_erase.mpr ⟨hxw, hx⟩), hvx⟩
  · rw [card_insert_of_notMem (by simp [htD])]
    have := card_erase_of_mem hw
    have := card_pos.mpr ⟨w, hw⟩
    omega
  · exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => by
      rw [h] at hls; exact hls.ne rfl, hsD⟩)

end TDS

/-! ### Induced subtrees `T[S]` -/

section Sub

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- The embedding of `S` into `V`. -/
def emb (S : Finset V) : (S : Set V) ↪ V := Function.Embedding.subtype _

/-- `D₂` of `T[S]`, as a subset of `V`. -/
def D2in (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) : Finset V :=
  S.filter fun v => nbrIn T S v = 2

/-- `ε(T[S])`, in terms of data on `V`. -/
def epsIn (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) : ℕ :=
  if S.card % 4 = 2 ∧ ∀ v ∈ S, nbrIn T S v ≤ 2 then 1 else 0

theorem mem_D2in {S : Finset V} {v : V} : v ∈ D2in T S ↔ v ∈ S ∧ nbrIn T S v = 2 := by
  simp [D2in]

theorem nbrIn_univ (v : V) : nbrIn T univ v = T.degree v := by
  rw [nbrIn, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

theorem nbrIn_add_compl (S : Finset V) (v : V) : nbrIn T S v + nbrIn T Sᶜ v = T.degree v := by
  rw [← nbrIn_univ, nbrIn, nbrIn, nbrIn, ← card_union_of_disjoint
    (disjoint_filter_filter disjoint_compl_right)]
  congr 1
  ext x
  simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
  tauto

theorem nbrIn_mono {A B : Finset V} (h : A ⊆ B) (v : V) : nbrIn T A v ≤ nbrIn T B v :=
  card_le_card (filter_subset_filter _ h)

theorem nbrIn_empty (v : V) : nbrIn T ∅ v = 0 := by simp [nbrIn]

theorem nbrIn_insert (A : Finset V) (a v : V) (ha : a ∉ A) :
    nbrIn T (insert a A) v = nbrIn T A v + if T.Adj v a then 1 else 0 := by
  unfold nbrIn
  rw [filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp [ha])]
  · rfl

theorem nbrIn_singleton (a v : V) : nbrIn T {a} v = if T.Adj v a then 1 else 0 := by
  unfold nbrIn
  rw [filter_singleton]
  split_ifs <;> simp

theorem nbrIn_pos {A : Finset V} {v w : V} (hw : w ∈ A) (h : T.Adj v w) : 0 < nbrIn T A v :=
  card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, h⟩⟩

theorem nbrIn_eq_zero {A : Finset V} {v : V} (h : ∀ w ∈ A, ¬ T.Adj v w) : nbrIn T A v = 0 := by
  unfold nbrIn
  rw [card_eq_zero, filter_eq_empty_iff]
  exact h

theorem card_sub (S : Finset V) [Fintype (S : Set V)] : Fintype.card (S : Set V) = S.card := by
  convert Fintype.card_coe S

variable (S : Finset V) [DecidableRel (T.induce (S : Set V)).Adj] [Fintype (S : Set V)]

theorem sub_degree (x : (S : Set V)) : (T.induce (S : Set V)).degree x = nbrIn T S x.1 := by
  classical
  rw [induce_degree_eq, nbrIn]
  congr 1
  ext y
  simp [mem_neighborFinset, and_comm]

theorem numCompDegTwo_sub : numCompDegTwo (T.induce (S : Set V)) = kappa T (D2in T S) := by
  unfold numCompDegTwo kappa
  let e : ((degTwo (T.induce (S : Set V)) : Set (S : Set V))) ≃ ((D2in T S : Finset V) : Set V) :=
    { toFun := fun x => ⟨x.1.1, mem_D2in.mpr ⟨x.1.2, by
          have := mem_degTwo.mp x.2; rwa [sub_degree] at this⟩⟩
      invFun := fun y => ⟨⟨y.1, (mem_D2in.mp y.2).1⟩, mem_degTwo.mpr (by
          rw [sub_degree]; exact (mem_D2in.mp y.2).2)⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  let φ : (T.induce (S : Set V)).induce (degTwo (T.induce (S : Set V)) : Set (S : Set V)) ≃g
      T.induce ((D2in T S : Finset V) : Set V) :=
    ⟨e, fun {a b} => by simp [e]⟩
  exact Nat.card_congr φ.connectedComponentEquiv

theorem epsilon_sub : epsilon (T.induce (S : Set V)) = epsIn T S := by
  unfold epsilon epsIn
  rw [card_sub]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun v hv => by have := h2 ⟨v, hv⟩; rwa [sub_degree] at this⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun x => by rw [sub_degree]; exact h2 x.1 x.2⟩

/-- Lifting a TDS of `T[S]`: add a set `E` dominating the deleted vertices. -/
theorem lift_tds {D' : Finset (S : Set V)} (hD' : IsTotalDominating (T.induce (S : Set V)) D')
    (E : Finset V) (hE : ∀ v ∉ S, ∃ w ∈ D'.map (emb S) ∪ E, T.Adj v w) :
    IsTotalDominating T (D'.map (emb S) ∪ E) ∧ (D'.map (emb S) ∪ E).card ≤ D'.card + E.card := by
  refine ⟨fun v => ?_, (card_union_le _ _).trans (by rw [card_map])⟩
  by_cases hv : v ∈ S
  · obtain ⟨w, hw, hvw⟩ := hD' ⟨v, hv⟩
    exact ⟨w.1, mem_union_left _ (mem_map_of_mem _ hw), hvw⟩
  · exact hE v hv

theorem mem_map_emb {D' : Finset (S : Set V)} {v : V} (hv : v ∈ S) :
    v ∈ D'.map (emb S) ↔ (⟨v, hv⟩ : (S : Set V)) ∈ D' := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_map.mp h
    exact hx
  · intro h
    exact mem_map.mpr ⟨_, h, rfl⟩

/-- A support vertex of `T[S]` lies in every TDS of `T[S]`. -/
theorem mem_tds_sub {D' : Finset (S : Set V)} (hD' : IsTotalDominating (T.induce (S : Set V)) D')
    {l s : V} (hl : l ∈ S) (hs : s ∈ S) (hl1 : nbrIn T S l = 1) (hls : T.Adj l s) :
    s ∈ D'.map (emb S) := by
  rw [mem_map_emb S hs]
  exact mem_of_tds_of_leaf hD' (l := ⟨l, hl⟩) (by rw [sub_degree]; exact hl1) hls

/-- The swap lemma inside `T[S]`. -/
theorem exists_tds_swap_sub {D' : Finset (S : Set V)}
    (hD' : IsTotalDominating (T.induce (S : Set V)) D') {l s t : V} (hl : l ∈ S) (hs : s ∈ S)
    (ht : t ∈ S) (hl1 : nbrIn T S l = 1) (hls : T.Adj l s) (hs2 : nbrIn T S s = 2)
    (hst : T.Adj s t) (htl : t ≠ l) :
    ∃ D₂ : Finset (S : Set V), IsTotalDominating (T.induce (S : Set V)) D₂ ∧
      D₂.card ≤ D'.card ∧ s ∈ D₂.map (emb S) ∧ t ∈ D₂.map (emb S) := by
  obtain ⟨D₂, h1, h2, h3, h4⟩ := exists_tds_swap hD' (l := ⟨l, hl⟩) (s := ⟨s, hs⟩) (t := ⟨t, ht⟩)
    (by rw [sub_degree]; exact hl1) hls (by rw [sub_degree]; exact hs2) hst
    (fun h => htl (congrArg Subtype.val h))
  exact ⟨D₂, h1, h2, (mem_map_emb S hs).mpr h3, (mem_map_emb S ht).mpr h4⟩

/-- `γt(T) ≤ γt(T[S]) + k` from a lifting property. -/
theorem gamma_le_of_lift (hne : ∀ x : (S : Set V), ∃ y, (T.induce (S : Set V)).Adj x y) (k : ℕ)
    (hlift : ∀ D' : Finset (S : Set V), IsTotalDominating (T.induce (S : Set V)) D' →
      ∃ D : Finset V, IsTotalDominating T D ∧ D.card ≤ D'.card + k) :
    totalDominationNumber T ≤ totalDominationNumber (T.induce (S : Set V)) + k := by
  obtain ⟨D', hD', hc⟩ := exists_min_tds' hne
  obtain ⟨D, hD, hDc⟩ := hlift D' hD'
  have := totalDominationNumber_le hD
  omega

end Sub

/-! ### Connectivity of `T[S]` -/

section Conn

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- `T[S]` is connected if every vertex of `S` other than `a` has a neighbour in `S` of smaller
measure. -/
theorem induce_connected_of_descent {S : Finset V} {a : V} (ha : a ∈ S) (f : V → ℕ)
    (h : ∀ x ∈ S, x ≠ a → ∃ y ∈ S, T.Adj x y ∧ f y < f x) :
    (T.induce (S : Set V)).Connected := by
  have key : ∀ m, ∀ x (hx : x ∈ S), f x = m →
      (T.induce (S : Set V)).Reachable ⟨x, hx⟩ ⟨a, ha⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx hm
      by_cases hxa : x = a
      · subst hxa; rfl
      obtain ⟨y, hy, hxy, hf⟩ := h x hx hxa
      have hadj : (T.induce (S : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
      exact hadj.reachable.trans (ih (f y) (hm ▸ hf) y hy rfl)
  rw [connected_iff]
  refine ⟨fun x y => (key _ x.1 x.2 rfl).trans (key _ y.1 y.2 rfl).symm, ⟨⟨a, ha⟩⟩⟩

/-- In a connected `T[S]`, a nonempty subset of `S` closed under adjacency inside `S` is all
of `S`. -/
theorem subset_of_closed_sub {S X : Finset V} (hconn : (T.induce (S : Set V)).Connected)
    {x₀ : V} (hx₀ : x₀ ∈ X) (hXS : X ⊆ S)
    (hcl : ∀ x ∈ X, ∀ y ∈ S, T.Adj x y → y ∈ X) : S ⊆ X := by
  intro v hv
  have := forall_mem_of_closed (T := T.induce (S : Set V)) hconn
    (X := {z | z.1 ∈ X}) (x₀ := ⟨x₀, hXS hx₀⟩) hx₀
    (fun x hx y hxy => hcl x.1 hx y.1 y.2 hxy) ⟨v, hv⟩
  exact this

end Conn

/-! ### Degrees from neighbour lists -/

section Deg

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

theorem degree_eq_one_of_nbrs {x a : V} (ha : T.Adj x a) (h : ∀ y, T.Adj x y → y = a) :
    T.degree x = 1 :=
  degree_eq_one_iff_existsUnique_adj.mpr ⟨a, ha, h⟩

theorem degree_eq_two_of_nbrs {x a b : V} (ha : T.Adj x a) (hb : T.Adj x b) (hab : a ≠ b)
    (h : ∀ y, T.Adj x y → y = a ∨ y = b) : T.degree x = 2 := by
  have : T.neighborFinset x = {a, b} := by
    ext y
    simp only [mem_neighborFinset, mem_insert, mem_singleton]
    exact ⟨h y, by rintro (rfl | rfl) <;> assumption⟩
  rw [← card_neighborFinset_eq_degree, this, card_pair hab]

theorem degree_le_two_of_nbrs {x a b : V} (h : ∀ y, T.Adj x y → y = a ∨ y = b) :
    T.degree x ≤ 2 := by
  have hsub : T.neighborFinset x ⊆ {a, b} := by
    intro y hy
    rcases h y ((T.mem_neighborFinset _ _).mp hy) with rfl | rfl <;> simp
  have := card_le_card hsub
  rw [card_neighborFinset_eq_degree] at this
  exact this.trans card_le_two

theorem degree_le_one_of_nbrs {x a : V} (h : ∀ y, T.Adj x y → y = a) : T.degree x ≤ 1 := by
  have hsub : T.neighborFinset x ⊆ {a} := by
    intro y hy
    rw [h y ((T.mem_neighborFinset _ _).mp hy)]; simp
  have := card_le_card hsub
  rwa [card_neighborFinset_eq_degree, card_singleton] at this

theorem degree_eq_three_of_nbrs {x a b c : V} (ha : T.Adj x a) (hb : T.Adj x b)
    (hc : T.Adj x c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ y, T.Adj x y → y = a ∨ y = b ∨ y = c) : T.degree x = 3 := by
  have : T.neighborFinset x = {a, b, c} := by
    ext y
    simp only [mem_neighborFinset, mem_insert, mem_singleton]
    exact ⟨h y, by rintro (rfl | rfl | rfl) <;> assumption⟩
  rw [← card_neighborFinset_eq_degree, this, card_insert_of_notMem (by simp [hab, hac]),
    card_pair hbc]

theorem two_le_degree {x a b : V} (ha : T.Adj x a) (hb : T.Adj x b) (hab : a ≠ b) :
    2 ≤ T.degree x := by
  have hsub : ({a, b} : Finset V) ⊆ T.neighborFinset x := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> simpa
  have := card_le_card hsub
  rwa [card_pair hab, card_neighborFinset_eq_degree] at this

theorem three_le_degree {x a b c : V} (ha : T.Adj x a) (hb : T.Adj x b) (hc : T.Adj x c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ T.degree x := by
  have hsub : ({a, b, c} : Finset V) ⊆ T.neighborFinset x := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> simpa
  have := card_le_card hsub
  rwa [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc,
    card_neighborFinset_eq_degree] at this

/-- A vertex of degree `≥ 3` has a neighbour different from two given vertices. -/
theorem exists_adj_ne_ne {x a b : V} (h : 3 ≤ T.degree x) :
    ∃ c, T.Adj x c ∧ c ≠ a ∧ c ≠ b := by
  have : 1 < ((T.neighborFinset x).erase a).card := by
    have := card_erase_le (s := T.neighborFinset x) (a := a)
    have := pred_card_le_card_erase (s := T.neighborFinset x) (a := a)
    rw [card_neighborFinset_eq_degree] at *
    omega
  obtain ⟨c, hc, hcb⟩ := exists_mem_ne this b
  rw [mem_erase, mem_neighborFinset] at hc
  exact ⟨c, hc.2, hc.1, hcb⟩

/-- A vertex of degree `≥ 2` has a neighbour different from a given vertex. -/
theorem exists_adj_ne {x a : V} (h : 2 ≤ T.degree x) : ∃ c, T.Adj x c ∧ c ≠ a := by
  obtain ⟨c, hc, hca⟩ := exists_mem_ne (s := T.neighborFinset x)
    (by rw [card_neighborFinset_eq_degree]; omega) a
  exact ⟨c, (T.mem_neighborFinset _ _).mp hc, hca⟩

end Deg

/-! ### Parents in a rooted tree -/

section Rooted

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  (hT : T.IsTree) (r : V)

/-- The parent of `x` for the rooting at `r` (`r` is its own parent). -/
noncomputable def par (x : V) : V :=
  open Classical in if h : x = r then r else (exists_parent hT r h).choose

variable {hT r}

theorem par_spec {x : V} (hx : x ≠ r) :
    T.Adj (par hT r x) x ∧ depth hT r (par hT r x) + 1 = depth hT r x ∧
      ∀ b, T.Adj x b → b ≠ par hT r x → depth hT r b = depth hT r x + 1 := by
  have e : par hT r x = (exists_parent hT r hx).choose := by
    unfold par
    rw [dite_eq_right hx]
  rw [e]
  exact (exists_parent hT r hx).choose_spec

theorem par_adj {x : V} (hx : x ≠ r) : T.Adj (par hT r x) x := (par_spec hx).1

theorem depth_par {x : V} (hx : x ≠ r) : depth hT r (par hT r x) + 1 = depth hT r x :=
  (par_spec hx).2.1

theorem depth_child {x b : V} (hx : x ≠ r) (hb : T.Adj x b) (hne : b ≠ par hT r x) :
    depth hT r b = depth hT r x + 1 := (par_spec hx).2.2 b hb hne

theorem ne_root_of_depth_pos {x : V} (h : 0 < depth hT r x) : x ≠ r := by
  rintro rfl; rw [depth_self] at h; omega

theorem eq_par {x a : V} (hx : x ≠ r) (ha : T.Adj a x) (hd : depth hT r a + 1 = depth hT r x) :
    a = par hT r x := by
  by_contra hne
  have := depth_child hx ha.symm hne
  omega

/-- A neighbour of `x` is its parent or has depth one more. -/
theorem adj_cases {x b : V} (hb : T.Adj x b) :
    (x ≠ r ∧ b = par hT r x ∧ depth hT r b + 1 = depth hT r x) ∨
      depth hT r b = depth hT r x + 1 := by
  by_cases hx : x = r
  · subst hx
    right
    have hbr : b ≠ x := hb.ne.symm
    have hpar : x = par hT x b := by
      by_contra hne
      have := depth_child hbr hb.symm hne
      rw [depth_self] at this
      omega
    have := depth_par (hT := hT) hbr
    rw [← hpar, depth_self] at this
    rw [depth_self]
    omega
  · by_cases hbp : b = par hT r x
    · exact Or.inl ⟨hx, hbp, hbp ▸ depth_par hx⟩
    · exact Or.inr (depth_child hx hb hbp)

/-- A child of `x` (a neighbour of depth one more) has `x` as parent. -/
theorem par_of_child {x c : V} (hc : T.Adj x c) (hd : depth hT r c = depth hT r x + 1) :
    par hT r c = x :=
  (eq_par (ne_root_of_depth_pos (by omega)) hc (by omega)).symm

/-- A vertex with no neighbour of larger depth that is not the root is a leaf. -/
theorem degree_eq_one_of_no_child {x : V} (hx : x ≠ r)
    (h : ∀ b, T.Adj x b → depth hT r b ≠ depth hT r x + 1) : T.degree x = 1 :=
  degree_eq_one_of_nbrs (par_adj hx).symm fun y hy => by
    by_contra hne; exact h y hy (depth_child hx hy hne)

/-- A non-root leaf has no child. -/
theorem eq_par_of_leaf {x y : V} (hx : x ≠ r) (h1 : T.degree x = 1) (hy : T.Adj x y) :
    y = par hT r x := eq_of_adj_of_degree_one h1 hy (par_adj hx).symm

/-- A non-root vertex of degree two has exactly one child. -/
theorem eq_of_child_of_degree_two {x y z : V} (hx : x ≠ r) (h2 : T.degree x = 2)
    (hy : T.Adj x y) (hyp : y ≠ par hT r x) (hz : T.Adj x z) : z = par hT r x ∨ z = y :=
  eq_or_eq_of_degree_two h2 (par_adj hx).symm hy (Ne.symm hyp) hz

/-- Deleting a set `X` closed under taking children, not containing the root, leaves `T[Xᶜ]`
connected. -/
theorem conn_rooted (X : Finset V) (hrX : r ∉ X)
    (hX : ∀ z ∈ X, ∀ c, T.Adj z c → depth hT r c = depth hT r z + 1 → c ∈ X) :
    (T.induce ((Xᶜ : Finset V) : Set V)).Connected := by
  refine induce_connected_of_descent (a := r) (mem_compl.mpr hrX) (depth hT r) ?_
  intro x hx hxr
  refine ⟨par hT r x, mem_compl.mpr fun hp => (mem_compl.mp hx)
    (hX _ hp x (par_adj hxr) (depth_par hxr).symm), (par_adj hxr).symm, ?_⟩
  have := depth_par (hT := hT) hxr
  omega

end Rooted

/-! ### Reduction step -/

universe u

/-- The induction hypothesis of Theorem B, for all trees on fewer than `N` vertices. -/
def BoundBelow (N : ℕ) : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
    Fintype.card W < N → G.IsTree → 2 < Fintype.card W →
      2 * totalDominationNumber G ≤ Fintype.card W + numCompDegTwo G + epsilon G

section Reduce

variable {V : Type u} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- `T[S]` is a tree when it is connected. -/
theorem sub_isTree (hT : T.IsTree) {S : Finset V} (hconn : (T.induce (S : Set V)).Connected) :
    (T.induce (S : Set V)).IsTree :=
  ⟨hconn, hT.isAcyclic.induce _⟩

/-- **Reduction.** Apply the induction hypothesis to `T[S]` and lift. -/
theorem reduce (hT : T.IsTree) (IH : BoundBelow.{u} (Fintype.card V)) {S : Finset V}
    (hlt : S.card < Fintype.card V) (hS3 : 3 ≤ S.card)
    (hconn : (T.induce (S : Set V)).Connected) (k : ℕ)
    (hlift : ∀ D' : Finset (S : Set V), IsTotalDominating (T.induce (S : Set V)) D' →
      ∃ D : Finset V, IsTotalDominating T D ∧ D.card ≤ D'.card + k) :
    2 * totalDominationNumber T ≤ S.card + kappa T (D2in T S) + epsIn T S + 2 * k := by
  classical
  have hcard := card_sub S
  have hT' := sub_isTree hT hconn
  have hih := IH (S : Set V) (T.induce (S : Set V)) (by omega) hT' (by omega)
  rw [hcard, numCompDegTwo_sub, epsilon_sub] at hih
  have hne : ∀ x : (S : Set V), ∃ y, (T.induce (S : Set V)).Adj x y := fun x =>
    (degree_pos_iff_exists_adj _ x).mp (degree_pos hT'.connected (by omega) x)
  have := gamma_le_of_lift S hne k hlift
  omega

/-- If `T[S]` is a path on at least three vertices, then `κ(D₂(T[S])) = 1`. -/
theorem kappa_D2in_of_path (hT : T.IsTree) {S : Finset V} (hS3 : 3 ≤ S.card)
    (hconn : (T.induce (S : Set V)).Connected) (hdeg : ∀ v ∈ S, nbrIn T S v ≤ 2) :
    kappa T (D2in T S) = 1 := by
  classical
  rw [← numCompDegTwo_sub]
  exact numCompDegTwo_eq_one_of_path (sub_isTree hT hconn) (by rw [card_sub]; omega)
    (fun x => by rw [sub_degree]; exact hdeg x.1 x.2)

/-- A vertex of a connected `T[S]` with `|S| ≥ 2` has a neighbour in `S`. -/
theorem nbrIn_pos_of_conn {S : Finset V} (hS : 2 ≤ S.card)
    (hconn : (T.induce (S : Set V)).Connected) {v : V} (hv : v ∈ S) : 0 < nbrIn T S v := by
  classical
  have := degree_pos hconn (by rw [card_sub]; omega) ⟨v, hv⟩
  rwa [sub_degree] at this

/-- Membership in `D₂(T[Xᶜ])`. -/
theorem mem_D2in_compl {X : Finset V} {v : V} :
    v ∈ D2in T Xᶜ ↔ v ∉ X ∧ T.degree v = 2 + nbrIn T X v := by
  rw [mem_D2in, mem_compl]
  have := nbrIn_add_compl (T := T) Xᶜ v
  rw [compl_compl] at this
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem nbrIn_compl {X : Finset V} (v : V) : nbrIn T Xᶜ v + nbrIn T X v = T.degree v := by
  have := nbrIn_add_compl (T := T) Xᶜ v
  rwa [compl_compl] at this

/-- With at most two neighbours in `S`, two known ones are all of them. -/
theorem eq_or_eq_of_nbrIn_le_two {S : Finset V} {v a b y : V} (h2 : nbrIn T S v ≤ 2)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hva : T.Adj v a) (hvb : T.Adj v b)
    (hy : y ∈ S) (hvy : T.Adj v y) : y = a ∨ y = b := by
  by_contra hne
  push Not at hne
  have hsub : ({a, b, y} : Finset V) ⊆ S.filter (T.Adj v) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [*]
  have := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hab, Ne.symm hne.1]), card_pair (Ne.symm hne.2)] at this
  unfold nbrIn at h2
  omega

/-- With one neighbour in `S`, a known one is the only one. -/
theorem eq_of_nbrIn_eq_one {S : Finset V} {v a y : V} (h1 : nbrIn T S v = 1)
    (ha : a ∈ S) (hva : T.Adj v a) (hy : y ∈ S) (hvy : T.Adj v y) : y = a := by
  by_contra hne
  have hsub : ({a, y} : Finset V) ⊆ S.filter (T.Adj v) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [*]
  have := card_le_card hsub
  rw [card_pair (Ne.symm hne)] at this
  unfold nbrIn at h1
  omega

theorem nbrIn_eq_one_of {A : Finset V} {v a : V} (ha : a ∈ A) (hva : T.Adj v a)
    (h : ∀ w ∈ A, T.Adj v w → w = a) : nbrIn T A v = 1 := by
  unfold nbrIn
  rw [card_eq_one]
  refine ⟨a, ?_⟩
  ext w
  simp only [mem_filter, mem_singleton]
  exact ⟨fun hw => h w hw.1 hw.2, by rintro rfl; exact ⟨ha, hva⟩⟩

theorem card_three {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]

theorem card_four {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset V).card = 4 := by
  rw [card_insert_of_notMem (by simp [hab, hac, had]), card_three hbc hbd hcd]

/-- A vertex of degree `m` with a neighbour outside `A` has at most `m - 1` neighbours in `A`. -/
theorem nbrIn_add_one_le {A : Finset V} {v w : V} (hw : T.Adj v w) (hwA : w ∉ A) :
    nbrIn T A v + 1 ≤ T.degree v := by
  have := nbrIn_add_compl (T := T) A v
  have := nbrIn_pos (T := T) (A := Aᶜ) (mem_compl.mpr hwA) hw
  omega

/-- Two distinct neighbours in `A`. -/
theorem two_le_nbrIn {A : Finset V} {v a b : V} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hva : T.Adj v a) (hvb : T.Adj v b) : 2 ≤ nbrIn T A v := by
  have hsub : ({a, b} : Finset V) ⊆ A.filter (T.Adj v) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [*]
  have := card_le_card hsub
  rwa [card_pair hab] at this

/-- Inserting a degree-two vertex with a neighbour outside `A` does not lower `κ`. -/
theorem le_kappa_insert_of_out (h : T.IsAcyclic) {A : Finset V} {v w : V} (hv : v ∉ A)
    (hdeg : T.degree v = 2) (hw : T.Adj v w) (hwA : w ∉ A) :
    kappa T A ≤ kappa T (insert v A) := by
  refine le_kappa_insert h hv ?_
  have := nbrIn_add_one_le (T := T) hw hwA
  omega

theorem epsIn_le_one (S : Finset V) : epsIn T S ≤ 1 := by
  unfold epsIn; split_ifs <;> omega

theorem not_mem_D2in_compl {X : Finset V} {v : V} (hv : v ∈ X) : v ∉ D2in T Xᶜ := fun h =>
  (mem_D2in_compl.mp h).1 hv

theorem mem_D2in_compl_of_zero {X : Finset V} {v : V} (hv : v ∉ X) (h0 : nbrIn T X v = 0) :
    v ∈ D2in T Xᶜ ↔ T.degree v = 2 := by
  rw [mem_D2in_compl, h0]; simp [hv]

theorem mem_D2in_compl_of_one {X : Finset V} {v : V} (hv : v ∉ X) (h1 : nbrIn T X v = 1) :
    v ∈ D2in T Xᶜ ↔ T.degree v = 3 := by
  rw [mem_D2in_compl, h1]; simp [hv]

theorem nbrIn_compl_of_zero {X : Finset V} {v : V} (h0 : nbrIn T X v = 0) :
    nbrIn T Xᶜ v = T.degree v := by
  have := nbrIn_compl (T := T) (X := X) v; omega

theorem nbrIn_compl_of_one {X : Finset V} {v : V} (h1 : nbrIn T X v = 1) :
    nbrIn T Xᶜ v + 1 = T.degree v := by
  have := nbrIn_compl (T := T) (X := X) v; omega

/-- The unique path is the root path: its length is the depth. -/
theorem depth_eq_of_isPath (hT : T.IsTree) {a b : V} (p : T.Walk a b) (hp : p.IsPath) :
    depth hT a b = p.length := by
  unfold depth
  rw [(hT.existsUnique_path a b).unique (rootPath_isPath hT a b) hp]

end Reduce

end Graffiti343
