import Graffiti343.Tree

/-!
# Support vertices of degree two versus components of `<D₂>`

`s₂ ≤ c(<D₂>)`, or `s₂ ≤ 2`. If two distinct support vertices `u, v` of degree two lie in the
same component of `<D₂>`, the `u`–`v` path `P` inside `D₂` together with the two leaves at `u`
and `v` is closed under adjacency, hence is the whole tree; an interior vertex of `P` has both
neighbours on `P`, so it is not a support vertex, and the support vertices of degree two are
exactly `u` and `v`.

This is paper Lemma s2. It is due to levzzz5154: lemma `two_support_ends` in
`Graffiti/DegreeTwoEnds.lean` of `levzzz5154/open-problems-lean`, commit `5fac952e5e`
(2026-11-27), states `s₂ ≤ c(<D₂>) ∨ (c(<D₂>) = 1 ∧ s₂ ≤ 2)` and is proved by the same idea.
The theorem `card_supports_degTwo_le` below states the weaker disjunction. It was written after
its author had read that file (`graffiti-343/review/verification-1/VERIFICATION.md`); it is a
separate implementation, not an independent discovery.
-/

namespace Graffiti343

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

set_option linter.unusedSectionVars false

theorem mem_degTwo {v : V} : v ∈ degTwo T ↔ T.degree v = 2 := by
  simp [degTwo]

theorem numCompDegTwo_pos (h : (degTwo T).Nonempty) : 0 < numCompDegTwo T := by
  obtain ⟨v, hv⟩ := h
  unfold numCompDegTwo
  have : Nonempty (T.induce (degTwo T : Set V)).ConnectedComponent :=
    ⟨(T.induce (degTwo T : Set V)).connectedComponentMk ⟨v, hv⟩⟩
  exact Nat.card_pos

theorem exists_leaf_of_mem_supports {s : V} (hs : s ∈ supports T) :
    ∃ l, T.degree l = 1 ∧ T.Adj s l := by
  simpa [supports] using hs

/-- Two distinct support vertices of degree two in one component of `<D₂>` are the only support
vertices of degree two. -/
theorem eq_or_eq_of_reachable (hT : T.IsTree) {u v w : V}
    (hu : u ∈ supports T) (hu2 : u ∈ degTwo T) (hv : v ∈ supports T) (hv2 : v ∈ degTwo T)
    (hw : w ∈ supports T) (hw2 : w ∈ degTwo T) (huv : u ≠ v)
    (hr : (T.induce (degTwo T : Set V)).Reachable ⟨u, hu2⟩ ⟨v, hv2⟩) : w = u ∨ w = v := by
  obtain ⟨q, hq⟩ := hr.exists_isPath
  let e := (Embedding.induce (G := T) (degTwo T : Set V)).toHom
  let p : T.Walk u v := q.map e
  have hp : p.IsPath := hq.map (Embedding.induce (G := T) (degTwo T : Set V)).injective
  have hpD2 : ∀ y ∈ p.support, T.degree y = 2 := by
    intro y hy
    have hy : y ∈ (q.map e).support := hy
    rw [Walk.support_map, List.mem_map] at hy
    obtain ⟨z, -, rfl⟩ := hy
    exact mem_degTwo.mp z.2
  obtain ⟨lu, hlu, hulu⟩ := exists_leaf_of_mem_supports hu
  obtain ⟨lv, hlv, hvlv⟩ := exists_leaf_of_mem_supports hv
  obtain ⟨lw, hlw, hwlw⟩ := exists_leaf_of_mem_supports hw
  set L := p.length with hL
  have hLpos : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · exact absurd (Walk.eq_of_length_eq_zero h0) huv
    · exact h0
  have adjS : ∀ j, j < L → T.Adj (p.getVert j) (p.getVert (j + 1)) := fun j hj =>
    p.adj_getVert_succ hj
  have inj : ∀ j k, j ≤ L → k ≤ L → p.getVert j = p.getVert k → j = k := fun j k hj hk h =>
    hp.getVert_injOn (Set.mem_ofPred.mpr hj) (Set.mem_ofPred.mpr hk) h
  have deg2 : ∀ j, T.degree (p.getVert j) = 2 := fun j => hpD2 _ (p.getVert_mem_support j)
  have h0 : p.getVert 0 = u := p.getVert_zero
  have hLv : p.getVert L = v := p.getVert_length
  -- interior vertices have all their neighbours on the path
  have interior : ∀ i, 0 < i → i < L → ∀ z, T.Adj (p.getVert i) z → z ∈ p.support := by
    intro i hi0 hiL z hz
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hprev : T.Adj (p.getVert (j + 1)) (p.getVert j) := (adjS j (by omega)).symm
    have hnext : T.Adj (p.getVert (j + 1)) (p.getVert (j + 2)) := adjS (j + 1) hiL
    have hne : p.getVert j ≠ p.getVert (j + 2) := fun h => by
      have := inj _ _ (by omega) (by omega) h
      omega
    rcases eq_or_eq_of_degree_two (deg2 _) hprev hnext hne hz with rfl | rfl <;>
      exact p.getVert_mem_support _
  let X : Set V := {y | y ∈ p.support ∨ y = lu ∨ y = lv}
  have hcl : ∀ y ∈ X, ∀ z, T.Adj y z → z ∈ X := by
    rintro y (hy | rfl | rfl) z hz
    · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hy
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · -- `y = u`: its neighbours are `lu` and the second path vertex
        rw [h0] at hz
        have h1 : T.Adj u (p.getVert 1) := by
          have := adjS 0 hLpos
          rwa [h0] at this
        have hne : lu ≠ p.getVert 1 := fun h => by rw [h, deg2] at hlu; omega
        rcases eq_or_eq_of_degree_two (mem_degTwo.mp hu2) hulu h1 hne hz with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (p.getVert_mem_support _)
      rcases Nat.lt_or_ge i L with hiL | hiL
      · exact Or.inl (interior i hi0 hiL z hz)
      · -- `y = v`: its neighbours are `lv` and the penultimate path vertex
        have hiL' : i = L := by omega
        subst hiL'
        rw [hLv] at hz
        obtain ⟨j, hj⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega⟩
        have h1 : T.Adj v (p.getVert j) := by
          have := (adjS j (by omega)).symm
          rwa [← hj, hLv] at this
        have hne : lv ≠ p.getVert j := fun h => by rw [h, deg2] at hlv; omega
        rcases eq_or_eq_of_degree_two (mem_degTwo.mp hv2) hvlv h1 hne hz with rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (p.getVert_mem_support _)
    · exact Or.inl ((eq_of_adj_of_degree_one hlu hz hulu.symm) ▸ p.start_mem_support)
    · exact Or.inl ((eq_of_adj_of_degree_one hlv hz hvlv.symm) ▸ p.end_mem_support)
  have hwX : w ∈ X := forall_mem_of_closed hT.connected (Or.inl p.start_mem_support) hcl w
  have hw2' := mem_degTwo.mp hw2
  rcases hwX with hwp | rfl | rfl
  · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hwp
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact Or.inl h0
    rcases Nat.lt_or_ge i L with hiL | hiL
    · have := hpD2 _ (interior i hi0 hiL lw hwlw)
      omega
    · have : i = L := by omega
      subst this
      exact Or.inr hLv
  · omega
  · omega

/-- `s₂ ≤ c(<D₂>)`, or `s₂ ≤ 2`. -/
theorem card_supports_degTwo_le (hT : T.IsTree) :
    (supports T ∩ degTwo T).card ≤ numCompDegTwo T ∨ (supports T ∩ degTwo T).card ≤ 2 := by
  set S2 := supports T ∩ degTwo T with hS2
  by_cases hinj : ∀ u (hu : u ∈ S2) v (hv : v ∈ S2),
      (T.induce (degTwo T : Set V)).Reachable ⟨u, (mem_inter.mp hu).2⟩ ⟨v, (mem_inter.mp hv).2⟩ →
        u = v
  · left
    let φ : S2 → (T.induce (degTwo T : Set V)).ConnectedComponent := fun x =>
      (T.induce (degTwo T : Set V)).connectedComponentMk ⟨x.1, (mem_inter.mp x.2).2⟩
    have hφ : Function.Injective φ := by
      intro x y hxy
      exact Subtype.ext (hinj x.1 x.2 y.1 y.2 (ConnectedComponent.exact hxy))
    have := Nat.card_le_card_of_injective φ hφ
    unfold numCompDegTwo
    simpa [Nat.card_eq_fintype_card] using this
  · right
    push Not at hinj
    obtain ⟨u, hu, v, hv, hr, huv⟩ := hinj
    have hsub : S2 ⊆ {u, v} := by
      intro w hw
      have hu' := mem_inter.mp hu
      have hv' := mem_inter.mp hv
      have hw' := mem_inter.mp hw
      rcases eq_or_eq_of_reachable hT hu'.1 hu'.2 hv'.1 hv'.2 hw'.1 hw'.2 huv hr with rfl | rfl
      · simp
      · simp
    exact (card_le_card hsub).trans card_le_two

end Graffiti343
