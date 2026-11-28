import Graffiti343.Domination
import Graffiti343.Components

/-!
# Theorem B: `2 γt(T) ≤ n + c(<D₂>) + ε(T)` for trees on `n ≥ 3` vertices

`ε(T) = 1` exactly when `T` is a path on `n ≡ 2 (mod 4)` vertices.

The route is not the longest-path induction of the paper's Appendix A. It has three parts.

1. **Sharp support bound** (`support_bound_sharp`): `2 γt(T) ≤ n + s₂(T)` for every tree with
   `n ≥ 3`, with no exception for `s₂ = 0`. The colouring argument of `two_mul_add_card_le`
   (`Domination.lean`) works for any root `r` that is adjacent to a support vertex and is not one
   of the chosen leaves `R`. Such a root always exists: a support vertex `s₀` has degree `≥ 2`, so
   it has a neighbour `r ≠ f(s₀)`, and `r ∉ f(H)` because a leaf has only one neighbour.
2. **`s₂ ≤ c₂` or `T` is a path** (`card_supports_degTwo_le_or_path`): the closure argument of
   `Components.lean`, with the conclusion that every vertex has degree `≤ 2`.
3. **Paths** (`two_mul_totalDominationNumber_le_path`, the upper bounds of the paper's
   Lemma `lem:path`): rooted at a leaf, the depth is a bijection onto `{0, …, n-1}`
   (`depth_injective`, `exists_depth_eq`). Hence a path has at most two support vertices
   (`card_supports_le_two_of_path`), so part 1 gives `2γt ≤ n + 2`, and `2γt ≤ n + 1` for odd `n`
   by parity. For `n ≡ 0 (mod 4)` the vertices of depth `≡ 1, 2 (mod 4)` form a total dominating
   set of size `n/2` (`two_mul_totalDominationNumber_le_of_path`).

Then: if `s₂ ≤ c₂`, part 1 gives `2γt ≤ n + c₂`. Otherwise `T` is a path, so `c₂ ≥ 1` and part 3
gives `2γt ≤ n + 1 ≤ n + c₂` for `n ≢ 2` and `2γt ≤ n + 2 ≤ n + c₂ + ε` for `n ≡ 2 (mod 4)`.
(Only `c₂ ≥ 1` is used for paths, not `c₂ = 1`.)

**Encoding of "`T` is a path".** A tree is a path iff every vertex has degree `≤ 2`. This file
proves that equivalence in the form used: for a tree on `n ≥ 2` vertices,
`(∀ v, T.degree v ≤ 2) ↔ Nonempty (T ≃g pathGraph n)` (`forall_degree_le_two_iff_iso_pathGraph`).
-/

namespace Graffiti343

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

set_option linter.unusedSectionVars false

/-! ### Part 1: the sharp support bound -/

/-- The colouring bound of `two_mul_add_card_le`, for any root `r` adjacent to a support vertex
(instead of a leaf root). -/
theorem two_mul_add_card_le_of_adj (hT : T.IsTree) (hn : 2 < Fintype.card V) (r : V)
    (hr : ∃ s ∈ supports T, T.Adj r s) (f : V → V)
    (hf : ∀ s ∈ supports T, T.degree (f s) = 1 ∧ T.Adj s (f s)) :
    2 * totalDominationNumber T +
        (((supports T).filter fun s => T.degree s ≠ 2).image f |>.erase r).card ≤
      Fintype.card V + (supports T).card := by
  set S := supports T with hS
  set H := S.filter (fun s => T.degree s ≠ 2) with hH
  set R := (H.image f).erase r with hR
  set U := (S ∪ R)ᶜ with hU
  have hc : T.Connected := hT.connected
  have memR {b : V} (hb : b ∈ R) : b ≠ r ∧ ∃ h ∈ H, f h = b := by
    rw [hR, mem_erase, mem_image] at hb
    exact hb
  have R_leaf {b : V} (hb : b ∈ R) : T.degree b = 1 := by
    obtain ⟨-, h, hh, rfl⟩ := memR hb
    exact (hf h (mem_filter.mp hh).1).1
  have R_adj {x b : V} (hb : b ∈ R) (hxb : T.Adj x b) : x ∈ H ∧ f x = b := by
    obtain ⟨-, h, hh, rfl⟩ := memR hb
    obtain ⟨hl, hadj⟩ := hf h (mem_filter.mp hh).1
    have : x = h := eq_of_adj_of_degree_one hl hxb.symm hadj.symm
    subst this
    exact ⟨hh, rfl⟩
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro s hs hsR
    simp only [hS, supports, mem_filter, mem_univ, true_and] at hs
    obtain ⟨l, hl, hsl⟩ := hs
    exact degree_ne_one_of_adj_leaf hc hn hl hsl.symm (R_leaf hsR)
  have key : ∀ x, (∃ s ∈ S, T.Adj x s) ∨
      ∃ a ∈ U, ∃ b ∈ U, T.Adj x a ∧ T.Adj x b ∧
        (depth hT r a % 4 < 2 ↔ ¬ depth hT r b % 4 < 2) := by
    intro x
    by_cases h : ∃ s ∈ S, T.Adj x s
    · exact Or.inl h
    right
    push Not at h
    have hpos := degree_pos hc (by omega) x
    have hdeg1 : T.degree x ≠ 1 := by
      intro hx1
      obtain ⟨y, hy⟩ := (T.degree_pos_iff_exists_adj x).mp hpos
      exact h y (mem_supports hx1 hy.symm) hy
    have hxr : x ≠ r := by
      rintro rfl
      obtain ⟨s, hs, hrs⟩ := hr
      exact h s hs hrs
    obtain ⟨a, hax, hda, hchild⟩ := exists_parent hT r hxr
    have haU : a ∈ U := by
      rw [hU, mem_compl, mem_union, not_or]
      exact ⟨fun haS => h a haS hax.symm,
        fun haR => (memR haR).1 (parent_leaf_eq_root hT r hxr hax hda (R_leaf haR))⟩
    have hb : ∃ b, T.Adj x b ∧ b ≠ a ∧ b ∉ R := by
      set N := (T.neighborFinset x).erase a with hNdef
      have hN : N.card = T.degree x - 1 := by
        rw [hNdef, card_erase_of_mem ((T.mem_neighborFinset x a).mpr hax.symm),
          card_neighborFinset_eq_degree]
      have hQ : N.filter (· ∈ R) ⊆ {f x} := by
        intro b hb
        simp only [hNdef, mem_filter, mem_erase, mem_neighborFinset] at hb
        rw [mem_singleton]
        exact (R_adj hb.2 hb.1.2).2.symm
      have hQ2 : (N.filter (· ∈ R)).Nonempty → T.degree x ≠ 2 := by
        rintro ⟨b, hb⟩
        simp only [hNdef, mem_filter, mem_erase, mem_neighborFinset] at hb
        exact (mem_filter.mp (R_adj hb.2 hb.1.2).1).2
      have hsplit := card_filter_add_card_filter_not (s := N) (fun b => b ∈ R)
      have hle := card_le_card hQ
      rw [card_singleton] at hle
      have hpos' : 0 < (N.filter (fun b => b ∉ R)).card := by
        by_cases hne : (N.filter (· ∈ R)).Nonempty
        · have := hQ2 hne
          omega
        · rw [not_nonempty_iff_eq_empty] at hne
          rw [hne, card_empty] at hsplit
          omega
      obtain ⟨b, hb⟩ := card_pos.mp hpos'
      simp only [hNdef, mem_filter, mem_erase, mem_neighborFinset] at hb
      exact ⟨b, hb.1.2, hb.1.1, hb.2⟩
    obtain ⟨b, hxb, hba, hbR⟩ := hb
    have hbU : b ∈ U := by
      rw [hU, mem_compl, mem_union, not_or]
      exact ⟨fun hbS => h b hbS hxb, hbR⟩
    have hdb := hchild b hxb hba
    refine ⟨a, haU, b, hbU, hax.symm, hxb, ?_⟩
    constructor <;> intro <;> omega
  set UA := U.filter fun y => depth hT r y % 4 < 2 with hUA
  set UB := U.filter fun y => ¬ depth hT r y % 4 < 2 with hUB
  have domA : IsTotalDominating T (S ∪ UA) := by
    intro v
    rcases key v with ⟨s, hs, hvs⟩ | ⟨a, haU, b, hbU, hva, hvb, hab⟩
    · exact ⟨s, mem_union_left _ hs, hvs⟩
    · by_cases ha : depth hT r a % 4 < 2
      · exact ⟨a, mem_union_right _ (mem_filter.mpr ⟨haU, ha⟩), hva⟩
      · have hb : depth hT r b % 4 < 2 := by by_contra hb; exact ha (hab.mpr hb)
        exact ⟨b, mem_union_right _ (mem_filter.mpr ⟨hbU, hb⟩), hvb⟩
  have domB : IsTotalDominating T (S ∪ UB) := by
    intro v
    rcases key v with ⟨s, hs, hvs⟩ | ⟨a, haU, b, hbU, hva, hvb, hab⟩
    · exact ⟨s, mem_union_left _ hs, hvs⟩
    · by_cases ha : depth hT r a % 4 < 2
      · exact ⟨b, mem_union_right _ (mem_filter.mpr ⟨hbU, hab.mp ha⟩), hvb⟩
      · exact ⟨a, mem_union_right _ (mem_filter.mpr ⟨haU, ha⟩), hva⟩
  have hA := (totalDominationNumber_le domA).trans (card_union_le _ _)
  have hB := (totalDominationNumber_le domB).trans (card_union_le _ _)
  have hAB : UA.card + UB.card = U.card :=
    card_filter_add_card_filter_not (s := U) (fun y => depth hT r y % 4 < 2)
  have hUc : U.card = Fintype.card V - (S ∪ R).card := card_compl _
  have hSR : (S ∪ R).card = S.card + R.card := card_union_of_disjoint hdisj
  have hle : (S ∪ R).card ≤ Fintype.card V := card_le_univ _
  omega

/-- **Sharp support bound.** For every tree on `n ≥ 3` vertices, `2 γt(T) ≤ n + s₂(T)`, where
`s₂` is the number of support vertices of degree two. -/
theorem support_bound_sharp (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    2 * totalDominationNumber T ≤ Fintype.card V + (supports T ∩ degTwo T).card := by
  set S := supports T with hS
  set H := S.filter (fun s => T.degree s ≠ 2) with hH
  have hc : T.Connected := hT.connected
  have hf : ∀ s ∈ S, T.degree (leafOf T s) = 1 ∧ T.Adj s (leafOf T s) :=
    fun s hs => leafOf_spec hs
  have hinj : Set.InjOn (leafOf T) H := by
    intro h₁ h₁H h₂ h₂H he
    have e₁ := hf h₁ (mem_filter.mp h₁H).1
    have e₂ := hf h₂ (mem_filter.mp h₂H).1
    rw [he] at e₁
    exact eq_of_adj_of_degree_one e₂.1 e₁.2.symm e₂.2.symm
  have hHim : (H.image (leafOf T)).card = H.card := card_image_of_injOn hinj
  have hS2 : S ∩ degTwo T = S.filter (fun s => T.degree s = 2) := by
    ext s; simp [degTwo]
  have hsplit : (S.filter (fun s => T.degree s = 2)).card + H.card = S.card :=
    card_filter_add_card_filter_not (s := S) (fun s => T.degree s = 2)
  rw [hS2]
  -- a support vertex `s₀` and a neighbour `r ≠ leafOf T s₀` of it
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨s₀, hls₀⟩ := (T.degree_pos_iff_exists_adj l).mp (by omega)
  have hs₀S : s₀ ∈ S := mem_supports hl hls₀.symm
  have hdeg₀ : 1 < T.degree s₀ := by
    have h1 := degree_ne_one_of_adj_leaf hc hn hl hls₀
    have h0 := degree_pos hc (by omega) s₀
    omega
  obtain ⟨r, hrN, hrne⟩ := exists_mem_ne (s := T.neighborFinset s₀)
    (by rw [card_neighborFinset_eq_degree]; exact hdeg₀) (leafOf T s₀)
  have hs₀r : T.Adj s₀ r := (T.mem_neighborFinset s₀ r).mp hrN
  have hrH : r ∉ H.image (leafOf T) := by
    rw [mem_image]
    rintro ⟨h, hh, hhr⟩
    have e := hf h (mem_filter.mp hh).1
    rw [hhr] at e
    have : h = s₀ := eq_of_adj_of_degree_one e.1 e.2.symm hs₀r.symm
    subst this
    exact hrne hhr.symm
  have hmain := two_mul_add_card_le_of_adj hT hn r ⟨s₀, hs₀S, hs₀r.symm⟩ (leafOf T) hf
  rw [← hS, ← hH, erase_eq_of_notMem hrH, hHim] at hmain
  omega

/-! ### Part 2: `s₂ ≤ c₂`, or `T` is a path -/

/-- If two distinct support vertices of degree two lie in one component of `<D₂>`, then every
vertex of `T` has degree at most two. (Same closure argument as `eq_or_eq_of_reachable`.) -/
theorem forall_degree_le_two_of_reachable (hT : T.IsTree) {u v : V}
    (hu : u ∈ supports T) (hu2 : u ∈ degTwo T) (hv : v ∈ supports T) (hv2 : v ∈ degTwo T)
    (huv : u ≠ v)
    (hr : (T.induce (degTwo T : Set V)).Reachable ⟨u, hu2⟩ ⟨v, hv2⟩) :
    ∀ w, T.degree w ≤ 2 := by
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
      · rw [h0] at hz
        have h1 : T.Adj u (p.getVert 1) := by
          have := adjS 0 hLpos
          rwa [h0] at this
        have hne : lu ≠ p.getVert 1 := fun h => by rw [h, deg2] at hlu; omega
        rcases eq_or_eq_of_degree_two (mem_degTwo.mp hu2) hulu h1 hne hz with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (p.getVert_mem_support _)
      rcases Nat.lt_or_ge i L with hiL | hiL
      · exact Or.inl (interior i hi0 hiL z hz)
      · have hiL' : i = L := by omega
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
  intro w
  rcases forall_mem_of_closed hT.connected (Or.inl p.start_mem_support) hcl w with
    hwp | rfl | rfl
  · rw [hpD2 w hwp]
  · rw [hlu]; omega
  · rw [hlv]; omega

/-- `s₂ ≤ c(<D₂>)`, or (`s₂ ≤ 2` and every vertex has degree at most two). -/
theorem card_supports_degTwo_le_or_path (hT : T.IsTree) :
    (supports T ∩ degTwo T).card ≤ numCompDegTwo T ∨
      ((supports T ∩ degTwo T).card ≤ 2 ∧ ∀ w, T.degree w ≤ 2) := by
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
    have hu' := mem_inter.mp hu
    have hv' := mem_inter.mp hv
    have hsub : S2 ⊆ {u, v} := by
      intro w hw
      have hw' := mem_inter.mp hw
      rcases eq_or_eq_of_reachable hT hu'.1 hu'.2 hv'.1 hv'.2 hw'.1 hw'.2 huv hr with rfl | rfl
      · simp
      · simp
    exact ⟨(card_le_card hsub).trans card_le_two,
      forall_degree_le_two_of_reachable hT hu'.1 hu'.2 hv'.1 hv'.2 huv hr⟩

/-! ### Part 3: trees of maximum degree two, rooted at a leaf -/

theorem depth_self (hT : T.IsTree) (r : V) : depth hT r r = 0 := by
  unfold depth
  exact Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp (rootPath_isPath hT r r))

theorem eq_of_depth_eq_zero (hT : T.IsTree) (r : V) {y : V} (h : depth hT r y = 0) : y = r :=
  (Walk.eq_of_length_eq_zero h).symm

theorem depth_lt_card (hT : T.IsTree) (r y : V) : depth hT r y < Fintype.card V :=
  (rootPath_isPath hT r y).length_lt

/-- Adjacent vertices have depths differing by one (any root). -/
theorem depth_adj (hT : T.IsTree) (r : V) {x y : V} (hxy : T.Adj x y) :
    depth hT r x + 1 = depth hT r y ∨ depth hT r y + 1 = depth hT r x := by
  have aux : ∀ {x y : V}, T.Adj x y → y ≠ r →
      depth hT r x + 1 = depth hT r y ∨ depth hT r y + 1 = depth hT r x := by
    intro x y hxy hy
    obtain ⟨a, hay, hda, hchild⟩ := exists_parent hT r hy
    by_cases hxa : x = a
    · subst hxa; exact Or.inl hda
    · exact Or.inr (hchild x hxy.symm hxa).symm
  by_cases hy : y = r
  · have hx : x ≠ r := by rintro rfl; exact hxy.ne hy.symm
    exact (aux hxy.symm hx).symm
  · exact aux hxy hy

section MaxDegTwo

variable (hT : T.IsTree) {r : V} (hr : T.degree r = 1) (hdeg : ∀ v, T.degree v ≤ 2)
include hT hr hdeg

/-- Two children of the same vertex are equal (maximum degree two, leaf root). -/
theorem eq_of_depth_succ {x y z : V} (hy : T.Adj x y) (hz : T.Adj x z)
    (hdy : depth hT r y = depth hT r x + 1) (hdz : depth hT r z = depth hT r x + 1) : y = z := by
  by_cases hxr : x = r
  · subst hxr; exact eq_of_adj_of_degree_one hr hy hz
  · obtain ⟨a, hax, hda, -⟩ := exists_parent hT r hxr
    by_contra hyz
    have hya : a ≠ y := by rintro rfl; omega
    have hza : a ≠ z := by rintro rfl; omega
    have hsub : ({a, y, z} : Finset V) ⊆ T.neighborFinset x := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp [mem_neighborFinset, hax.symm, hy, hz]
    have hc := card_le_card hsub
    rw [card_neighborFinset_eq_degree, card_insert_of_notMem (by simp [hya, hza]),
      card_pair hyz] at hc
    have := hdeg x
    omega

/-- The depth from a leaf root is injective (maximum degree two). -/
theorem depth_injective : Function.Injective (depth hT r) := by
  suffices h : ∀ d y z, depth hT r y = d → depth hT r z = d → y = z from
    fun y z hyz => h _ y z hyz rfl
  intro d
  induction d with
  | zero =>
    intro y z hy hz
    rw [eq_of_depth_eq_zero hT r hy, eq_of_depth_eq_zero hT r hz]
  | succ d ih =>
    intro y z hy hz
    have hyr : y ≠ r := by rintro rfl; rw [depth_self] at hy; omega
    have hzr : z ≠ r := by rintro rfl; rw [depth_self] at hz; omega
    obtain ⟨a, hay, hda, -⟩ := exists_parent hT r hyr
    obtain ⟨b, hbz, hdb, -⟩ := exists_parent hT r hzr
    have hab : a = b := ih a b (by omega) (by omega)
    subst hab
    exact eq_of_depth_succ hT hr hdeg hay hbz (by omega) (by omega)

/-- Every depth `d < n` is attained (maximum degree two, leaf root). -/
theorem exists_depth_eq {d : ℕ} (hd : d < Fintype.card V) : ∃ y, depth hT r y = d := by
  let φ : V → Fin (Fintype.card V) := fun y => ⟨depth hT r y, depth_lt_card hT r y⟩
  have hφ : Function.Injective φ := fun y z h =>
    depth_injective hT hr hdeg (congrArg Fin.val h)
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ, by simp⟩
  obtain ⟨y, hy⟩ := hbij.2 ⟨d, hd⟩
  exact ⟨y, congrArg Fin.val hy⟩

/-- A vertex of depth `d` with `d + 1 < n` has a child (maximum degree two, leaf root). -/
theorem exists_child {x : V} (hx : depth hT r x + 1 < Fintype.card V) :
    ∃ b, T.Adj x b ∧ depth hT r b = depth hT r x + 1 := by
  obtain ⟨y, hy⟩ := exists_depth_eq hT hr hdeg hx
  have hyr : y ≠ r := by rintro rfl; rw [depth_self] at hy; omega
  obtain ⟨a, hay, hda, -⟩ := exists_parent hT r hyr
  have : a = x := depth_injective hT hr hdeg (by omega)
  subst this
  exact ⟨y, hay, hy⟩

end MaxDegTwo

/-- For `n ≡ 0 (mod 4)`, the numbers `d < n` with `d ≡ 1, 2 (mod 4)` are at most half. -/
theorem two_mul_card_filter_range_le {n : ℕ} (hn : n % 4 = 0) :
    2 * ((range n).filter fun d => d % 4 = 1 ∨ d % 4 = 2).card ≤ n := by
  set P := (range n).filter fun d => d % 4 = 1 ∨ d % 4 = 2
  set Q := (range n).filter fun d => ¬ (d % 4 = 1 ∨ d % 4 = 2)
  have hPQ : P.card + Q.card = n := by
    rw [card_filter_add_card_filter_not, card_range]
  have hle : P.card ≤ Q.card := by
    apply card_le_card_of_injOn (fun d => if d % 4 = 1 then d - 1 else d + 1)
    · intro d hd
      simp only [P, Q, coe_filter, Set.mem_ofPred_eq, mem_range] at hd ⊢
      split_ifs <;> omega
    · intro d₁ hd₁ d₂ hd₂ h
      simp only [P, coe_filter, Set.mem_ofPred_eq, mem_range] at hd₁ hd₂
      simp only at h
      split_ifs at h <;> omega
  omega

/-- **Paths on `n ≡ 0 (mod 4)` vertices.** If `T` is a tree with every degree `≤ 2` and
`n ≡ 0 (mod 4)`, then `2 γt(T) ≤ n`. -/
theorem two_mul_totalDominationNumber_le_of_path (hT : T.IsTree) (hn : 2 < Fintype.card V)
    (hdeg : ∀ v, T.degree v ≤ 2) (h4 : Fintype.card V % 4 = 0) :
    2 * totalDominationNumber T ≤ Fintype.card V := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
  set D := univ.filter fun y => depth hT r y % 4 = 1 ∨ depth hT r y % 4 = 2 with hD
  have hdom : IsTotalDominating T D := by
    intro v
    have hv := depth_lt_card hT r v
    by_cases h : depth hT r v % 4 = 0 ∨ depth hT r v % 4 = 1
    · obtain ⟨b, hvb, hb⟩ := exists_child hT hr hdeg (x := v) (by omega)
      exact ⟨b, mem_filter.mpr ⟨mem_univ _, by omega⟩, hvb⟩
    · have hvr : v ≠ r := by rintro rfl; rw [depth_self] at h; omega
      obtain ⟨a, hav, hda, -⟩ := exists_parent hT r hvr
      exact ⟨a, mem_filter.mpr ⟨mem_univ _, by omega⟩, hav.symm⟩
  have hcard : D.card ≤ ((range (Fintype.card V)).filter
      fun d => d % 4 = 1 ∨ d % 4 = 2).card := by
    rw [← card_image_of_injective D (depth_injective hT hr hdeg)]
    apply card_le_card
    intro d hd
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hd
    simp only [hD, mem_filter, mem_univ, true_and] at hy
    simp only [mem_filter, mem_range]
    exact ⟨depth_lt_card hT r y, hy⟩
  have := two_mul_card_filter_range_le h4
  have := totalDominationNumber_le hdom
  omega

/-- A tree on `n ≥ 3` vertices with every degree `≤ 2` has at most two support vertices: every
leaf is the root or the vertex of depth `n - 1`, and each leaf has one neighbour. -/
theorem card_supports_le_two_of_path (hT : T.IsTree) (hn : 2 < Fintype.card V)
    (hdeg : ∀ v, T.degree v ≤ 2) : (supports T).card ≤ 2 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨z, hz⟩ := exists_depth_eq hT hr hdeg (d := Fintype.card V - 1) (by omega)
  have hzr : z ≠ r := by rintro rfl; rw [depth_self] at hz; omega
  have hleaf : ∀ l, T.degree l = 1 → l = r ∨ l = z := by
    intro l hl
    by_cases hlr : l = r
    · exact Or.inl hlr
    right
    apply depth_injective hT hr hdeg
    have hlt := depth_lt_card hT r l
    by_contra hne
    obtain ⟨b, hlb, hdb⟩ := exists_child hT hr hdeg (x := l) (by omega)
    obtain ⟨a, hal, hda, -⟩ := exists_parent hT r hlr
    have := eq_of_adj_of_degree_one hl hal.symm hlb
    subst this
    omega
  have hsub : supports T ⊆ ({r, z} : Finset V).biUnion (fun y => T.neighborFinset y) := by
    intro s hs
    obtain ⟨l, hl, hsl⟩ := exists_leaf_of_mem_supports hs
    rw [mem_biUnion]
    refine ⟨l, ?_, (T.mem_neighborFinset l s).mpr hsl.symm⟩
    rcases hleaf l hl with rfl | rfl <;> simp
  have hzdeg : T.degree z = 1 := by
    obtain ⟨a, haz, hda, hchild⟩ := exists_parent hT r hzr
    exact degree_eq_one_iff_existsUnique_adj.mpr ⟨a, haz.symm, fun b hb => by
      by_contra hba
      have := hchild b hb hba
      have := depth_lt_card hT r b
      omega⟩
  calc (supports T).card ≤ (({r, z} : Finset V).biUnion (fun y => T.neighborFinset y)).card := card_le_card hsub
    _ ≤ ∑ y ∈ ({r, z} : Finset V), (T.neighborFinset y).card := card_biUnion_le
    _ = 2 := by
      rw [sum_pair (Ne.symm hzr), card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
        hr, hzdeg]

/-- **Lemma `lem:path` (upper bounds).** For a tree on `n ≥ 3` vertices with every degree `≤ 2`:
`2 γt ≤ n + 2`, and `2 γt ≤ n + 1` when `n ≢ 2 (mod 4)`. -/
theorem two_mul_totalDominationNumber_le_path (hT : T.IsTree) (hn : 2 < Fintype.card V)
    (hdeg : ∀ v, T.degree v ≤ 2) :
    2 * totalDominationNumber T ≤ Fintype.card V + 2 ∧
      (Fintype.card V % 4 ≠ 2 → 2 * totalDominationNumber T ≤ Fintype.card V + 1) := by
  have hA := support_bound_sharp hT hn
  have hS := card_supports_le_two_of_path hT hn hdeg
  have hS2 := card_le_card (inter_subset_left (s₁ := supports T) (s₂ := degTwo T))
  refine ⟨by omega, fun h4 => ?_⟩
  by_cases h0 : Fintype.card V % 4 = 0
  · have := two_mul_totalDominationNumber_le_of_path hT hn hdeg h0
    omega
  · omega

/-- A tree on `n ≥ 3` vertices with every degree `≤ 2` has a vertex of degree two. -/
theorem degTwo_nonempty_of_path (hT : T.IsTree) (hn : 2 < Fintype.card V)
    (hdeg : ∀ v, T.degree v ≤ 2) : (degTwo T).Nonempty := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨s, hls⟩ := (T.degree_pos_iff_exists_adj l).mp (by omega)
  have h1 := degree_ne_one_of_adj_leaf hT.connected hn hl hls
  have h0 := degree_pos hT.connected (by omega) s
  have h2 := hdeg s
  exact ⟨s, mem_degTwo.mpr (by omega)⟩

/-! ### "`T` is a path" -/

/-- Every vertex of `pathGraph n` has degree at most two. -/
theorem pathGraph_degree_le_two (n : ℕ) (u : Fin n) : (pathGraph n).degree u ≤ 2 := by
  rw [← card_neighborFinset_eq_degree]
  calc ((pathGraph n).neighborFinset u).card ≤ ({u.val - 1, u.val + 1} : Finset ℕ).card := by
        apply card_le_card_of_injOn Fin.val
        · intro w hw
          simp only [coe_neighborFinset, mem_neighborSet, pathGraph_adj,
            coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
          omega
        · exact Fin.val_injective.injOn
    _ ≤ 2 := card_le_two

/-- For a tree on `n ≥ 2` vertices, "every vertex has degree `≤ 2`" is equivalent to being
isomorphic to the path `Pₙ`. This justifies the encoding of "`T` is a path" used in `epsilon`. -/
theorem forall_degree_le_two_iff_iso_pathGraph (hT : T.IsTree) (hn : 1 < Fintype.card V) :
    (∀ v, T.degree v ≤ 2) ↔ Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  constructor
  · intro hdeg
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
    obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
    let φ : V → Fin (Fintype.card V) := fun y => ⟨depth hT r y, depth_lt_card hT r y⟩
    have hφ : Function.Injective φ := fun y z h =>
      depth_injective hT hr hdeg (congrArg Fin.val h)
    have hbij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ, by simp⟩
    refine ⟨⟨Equiv.ofBijective φ hbij, ?_⟩⟩
    intro x y
    simp only [Equiv.ofBijective_apply, pathGraph_adj, φ]
    constructor
    · have key : ∀ {x y : V}, depth hT r x + 1 = depth hT r y → T.Adj x y := by
        intro x y h
        have hyr : y ≠ r := by rintro rfl; rw [depth_self] at h; omega
        obtain ⟨a, hay, hda, -⟩ := exists_parent hT r hyr
        have : a = x := depth_injective hT hr hdeg (by omega)
        exact this ▸ hay
      rintro (h | h)
      · exact key h
      · exact (key h).symm
    · exact depth_adj hT r
  · rintro ⟨e⟩ v
    rw [← e.degree_eq v]
    exact pathGraph_degree_le_two _ _

/-! ### Theorem B -/

/-- `ε(T) = 1` if `T` is a path on `n ≡ 2 (mod 4)` vertices, else `0`. "`T` is a path" is encoded
as "every vertex has degree `≤ 2`", which for trees on `n ≥ 2` vertices is equivalent to
`T ≃g pathGraph n` (`forall_degree_le_two_iff_iso_pathGraph`). Under `n ≥ 3`, `n ≡ 2 (mod 4)`
means `n = 4k + 2` with `k ≥ 1`, i.e. exactly the paper's exceptional trees `P_{4k+2}`. -/
def epsilon (T : SimpleGraph V) [DecidableRel T.Adj] : ℕ :=
  if Fintype.card V % 4 = 2 ∧ ∀ v, T.degree v ≤ 2 then 1 else 0

/-- **Theorem B.** For every tree `T` on `n ≥ 3` vertices,
`2 γt(T) ≤ n + c(<D₂(T)>) + ε(T)`. -/
theorem theorem_B (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    2 * totalDominationNumber T ≤ Fintype.card V + numCompDegTwo T + epsilon T := by
  have hA := support_bound_sharp hT hn
  rcases card_supports_degTwo_le_or_path hT with h | ⟨-, hpath⟩
  · omega
  · -- `T` is a path: `c₂ ≥ 1` and Lemma `lem:path`
    have hc := numCompDegTwo_pos (degTwo_nonempty_of_path hT hn hpath)
    obtain ⟨h2, h1⟩ := two_mul_totalDominationNumber_le_path hT hn hpath
    by_cases h42 : Fintype.card V % 4 = 2
    · have he : epsilon T = 1 := ite_eq_left ⟨h42, hpath⟩
      omega
    · have := h1 h42
      omega

/-- **Theorem B, in particular.** If `T` is a tree on `n ≥ 3` vertices that is not a path on
`n ≡ 2 (mod 4)` vertices, then `2 γt(T) ≤ n + c(<D₂(T)>)`. -/
theorem theorem_B_of_not_exceptional (hT : T.IsTree) (hn : 2 < Fintype.card V)
    (hne : ¬ (Fintype.card V % 4 = 2 ∧ ∀ v, T.degree v ≤ 2)) :
    2 * totalDominationNumber T ≤ Fintype.card V + numCompDegTwo T := by
  have h := theorem_B hT hn
  have he : epsilon T = 0 := ite_eq_right hne
  omega

end Graffiti343
