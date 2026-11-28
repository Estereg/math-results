import Graffiti343.Tree

/-!
# Total domination: `2 γt(T) ≤ n + s₂(T)` for trees

`s₂(T)` is the number of support vertices of degree two. Proof: let `S` be the support vertices,
choose for each support of degree `≠ 2` one adjacent leaf (the set `R`), root `T` at a leaf `r ∉ R`,
and split the remaining vertices `U = V ∖ (S ∪ R)` by `depth mod 4 ∈ {0,1}`. Both
`S ∪ (U ∩ K)` and `S ∪ (U ∖ K)` are total dominating sets, so
`2 γt ≤ 2|S| + |U| = n + |S| - |R| = n + s₂`.
A leaf `r ∉ R` exists when `s₂ ≥ 1`; otherwise `r` may lie in `R` and the bound loses `1`.
This proof route (support bound + depth-mod-4 colouring) is the one of
`levzzz5154/open-problems-lean`, `Graffiti343.lean` (commit `5fac952`, 2026-11-27 14:24 UTC),
which was read before this file was written; the code here is separate (different root choice:
one leaf root instead of a colouring of each component of `T - R`).
-/

namespace Graffiti343

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

set_option linter.unusedSectionVars false

theorem totalDominationNumber_le {D : Finset V} (hD : IsTotalDominating T D) :
    totalDominationNumber T ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

theorem mem_supports {s l : V} (hl : T.degree l = 1) (h : T.Adj s l) : s ∈ supports T := by
  simp only [supports, mem_filter, mem_univ, true_and]
  exact ⟨l, hl, h⟩

/-- The colouring bound, for a given leaf root `r` and a given choice `f` of adjacent leaves. -/
theorem two_mul_add_card_le (hT : T.IsTree) (hn : 2 < Fintype.card V) (r : V)
    (hr : T.degree r = 1) (f : V → V)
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
  -- every vertex sees `S`, or sees `U` in both colours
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
    have hxr : x ≠ r := by rintro rfl; exact hdeg1 hr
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

/-- Choice of an adjacent leaf for every support vertex. -/
noncomputable def leafOf (T : SimpleGraph V) [DecidableRel T.Adj] (s : V) : V :=
  open Classical in
  if h : ∃ l, T.degree l = 1 ∧ T.Adj s l then h.choose else s

theorem leafOf_spec {s : V} (hs : s ∈ supports T) :
    T.degree (leafOf T s) = 1 ∧ T.Adj s (leafOf T s) := by
  simp only [supports, mem_filter, mem_univ, true_and] at hs
  classical
  have e : leafOf T s = hs.choose := by
    unfold leafOf
    split_ifs
    rfl
  rw [e]
  exact hs.choose_spec

/-- **Support bound.** For a tree `T` on `n ≥ 3` vertices, with `s₂` the number of support
vertices of degree two: `2 γt(T) ≤ n + s₂`, or `s₂ = 0` and `2 γt(T) ≤ n + 1`. -/
theorem support_bound (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    2 * totalDominationNumber T ≤ Fintype.card V + (supports T ∩ degTwo T).card ∨
      ((supports T ∩ degTwo T).card = 0 ∧ 2 * totalDominationNumber T ≤ Fintype.card V + 1) := by
  set S := supports T with hS
  set H := S.filter (fun s => T.degree s ≠ 2) with hH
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
  by_cases h2 : (S.filter (fun s => T.degree s = 2)).Nonempty
  · left
    obtain ⟨s, hs⟩ := h2
    obtain ⟨hsS, hs2⟩ := mem_filter.mp hs
    set r := leafOf T s
    have hr := hf s hsS
    have hrH : r ∉ H.image (leafOf T) := by
      rw [mem_image]
      rintro ⟨h, hh, hhr⟩
      have e := hf h (mem_filter.mp hh).1
      rw [hhr] at e
      have : h = s := eq_of_adj_of_degree_one hr.1 e.2.symm hr.2.symm
      exact (mem_filter.mp hh).2 (this ▸ hs2)
    have hmain := two_mul_add_card_le hT hn r hr.1 (leafOf T) hf
    rw [← hS, ← hH, erase_eq_of_notMem hrH, hHim] at hmain
    omega
  · right
    rw [not_nonempty_iff_eq_empty] at h2
    rw [h2, card_empty] at hsplit ⊢
    refine ⟨rfl, ?_⟩
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
    have hmain := two_mul_add_card_le hT hn r hr (leafOf T) hf
    rw [← hS, ← hH] at hmain
    have := pred_card_le_card_erase (s := H.image (leafOf T)) (a := r)
    omega

end Graffiti343
