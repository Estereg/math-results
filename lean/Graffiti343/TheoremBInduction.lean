import Graffiti343.InductionTools

/-!
# Theorem B by induction along longest paths (Appendix A)

This file formalizes the second proof of Theorem B, the induction of the paper's Appendix A.
It does not use the support bound (`support_bound_sharp`, `support_bound`) or the path upper
bounds derived from it; see `AuditInduction.lean`, which checks this on the dependency graph.

**Encoding of the longest path.** Choose a pair `(r, v₀)` that maximises `depth r v₀` (the
distance from `r` to `v₀`); its value `Dm` is the diameter. Root `T` at `r`. Then `v₀` has
maximum depth, and its ancestors `v₁ = par v₀, v₂, v₃, v₄` are the vertices `v₁, …, v₄` of the
longest path `v₀ v₁ ⋯ v_d` with `v_d = r`. "For every longest path" in the conditions of
Cases 2, 3B and 3A becomes "for every vertex of maximum depth `Dm`", which is how the
appendix uses these conditions (all paths considered there end at `v_d`).

**Components.** `c(<D₂>)` is handled through the insertion formula `kappa_insert` (from the
forest formula), applied to explicit sets: every case writes both `D₂(T)` and `D₂(T')` as
a common core `C` plus a few named vertices.
-/

namespace Graffiti343

open Finset SimpleGraph

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-! ### Explicit short paths -/

theorem depth_eq_two_of_path3 (hT : T.IsTree) {a b c : V} (hab : T.Adj a b) (hbc : T.Adj b c)
    (hac : a ≠ c) : depth hT a c = 2 := by
  have hp : (Walk.cons hab (Walk.cons hbc Walk.nil)).IsPath := by
    simp [Walk.cons_isPath_iff, hab.ne, hbc.ne, hac]
  exact depth_eq_of_isPath hT _ hp

theorem depth_eq_four_of_path5 (hT : T.IsTree) {a b c d e : V} (hab : T.Adj a b)
    (hbc : T.Adj b c) (hcd : T.Adj c d) (hde : T.Adj d e) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : depth hT a e = 4 := by
  have hp : (Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hde Walk.nil)))).IsPath := by
    simp [Walk.cons_isPath_iff, hab.ne, hbc.ne, hcd.ne, hde.ne, hac, had, hae, hbd, hbe, hce]
  exact depth_eq_of_isPath hT _ hp

theorem two_le_bound_of_card {n c e : ℕ} (h : 4 ≤ n) : 4 ≤ n + c + e := by omega

/-! ### Diameter at most three -/

theorem ne_of_depth_ne (hT : T.IsTree) (r : V) {a b : V} (h : depth hT r a ≠ depth hT r b) : a ≠ b :=
  fun e => h (e ▸ rfl)

/-- **`d ≤ 3`.** If no two vertices are at distance more than `Dm = depth r v₀ ≤ 3`, then
`γt ≤ 2` and `n + c ≥ 4`. -/
theorem base_case (hT : T.IsTree) (hn : 2 < Fintype.card V) {r v₀ : V}
    (hpair : ∀ a b, depth hT a b ≤ depth hT r v₀) (hD : depth hT r v₀ ≤ 3) :
    2 * totalDominationNumber T ≤ Fintype.card V + numCompDegTwo T + epsilon T := by
  have hmax : ∀ y, depth hT r y ≤ depth hT r v₀ := fun y => hpair r y
  have hroot : ∀ y, depth hT r y = 0 → y = r := fun y h => eq_of_depth_eq_zero hT r h
  have hr0 : depth hT r r = 0 := depth_self hT r
  have hpar0 : ∀ y, y ≠ r → depth hT r y = 1 → par hT r y = r := fun y hy h1 =>
    hroot _ (by have := depth_par (hT := hT) hy; omega)
  -- a vertex other than `r` and `v₀`
  obtain ⟨y₀, hy₀⟩ : ∃ y, y ≠ r ∧ y ≠ v₀ := by
    by_contra h
    push Not at h
    have : (univ : Finset V) ⊆ {r, v₀} := fun y _ => by
      by_cases hy : y = r
      · simp [hy]
      · simp [h y hy]
    have := card_le_card this
    rw [card_univ] at this
    have := card_le_two (a := r) (b := v₀)
    omega
  have hD2 : 2 ≤ depth hT r v₀ := by
    by_contra hlt
    have hy₀d : depth hT r y₀ = 1 := by
      have := hmax y₀
      have : depth hT r y₀ ≠ 0 := fun h => hy₀.1 (hroot _ h)
      omega
    have hv₀r : v₀ ≠ r := fun h => by
      have := hmax y₀; rw [h, hr0] at this; omega
    have hv₀d : depth hT r v₀ = 1 := by
      have : depth hT r v₀ ≠ 0 := fun h => hv₀r (hroot _ h)
      omega
    have ha := par_adj (hT := hT) hy₀.1
    have hb := par_adj (hT := hT) hv₀r
    rw [hpar0 _ hy₀.1 hy₀d] at ha
    rw [hpar0 _ hv₀r hv₀d] at hb
    have := depth_eq_two_of_path3 hT ha.symm hb hy₀.2
    have := hpair y₀ v₀
    omega
  have hv₀r : v₀ ≠ r := ne_root_of_depth_pos (by omega)
  set v₁ := par hT r v₀ with hv₁
  have hd1 : depth hT r v₁ + 1 = depth hT r v₀ := depth_par hv₀r
  have hv₁r : v₁ ≠ r := ne_root_of_depth_pos (by omega)
  have h01 : T.Adj v₁ v₀ := par_adj hv₀r
  rcases (by omega : depth hT r v₀ = 2 ∨ depth hT r v₀ = 3) with h2 | h3
  · -- `Dm = 2`: `{v₁, r}` is a TDS
    have hp1 : par hT r v₁ = r := hpar0 _ hv₁r (by omega)
    have h1r : T.Adj r v₁ := by have := par_adj (hT := hT) hv₁r; rwa [hp1] at this
    have hdom : IsTotalDominating T {v₁, r} := by
      intro y
      by_cases hyr : y = r
      · exact ⟨v₁, by simp, hyr ▸ h1r⟩
      have hyd := depth_par (hT := hT) hyr
      have hpy := par_adj (hT := hT) hyr
      by_cases hy1 : depth hT r y = 1
      · exact ⟨r, by simp, by rw [← hpar0 y hyr hy1]; exact hpy.symm⟩
      have hy2 : depth hT r y = 2 := by have := hmax y; omega
      set p := par hT r y
      have hpr : p ≠ r := ne_root_of_depth_pos (by omega)
      have hpp : par hT r p = r := hpar0 _ hpr (by omega)
      by_cases hpv : p = v₁
      · exact ⟨v₁, by simp, hpv ▸ hpy.symm⟩
      exfalso
      have hyv₀ : y ≠ v₀ := by rintro rfl; exact hpv rfl
      have hpr' := par_adj (hT := hT) hpr
      rw [hpp] at hpr'
      have := depth_eq_four_of_path5 hT hpy.symm hpr'.symm h1r h01 hyr
        (ne_of_depth_ne hT r (by omega)) hyv₀ hpv (ne_of_depth_ne hT r (by omega)) hv₀r.symm
      have := hpair y v₀
      omega
    have hγ : totalDominationNumber T ≤ 2 :=
      (totalDominationNumber_le hdom).trans card_le_two
    by_cases hn4 : 4 ≤ Fintype.card V
    · omega
    · -- `n = 3`: `deg v₁ = 2`
      have hdeg : T.degree v₁ = 2 := by
        have := two_le_degree h01 h1r.symm hv₀r
        have := T.degree_lt_card_verts v₁
        omega
      have := numCompDegTwo_pos (T := T) ⟨v₁, mem_degTwo.mpr hdeg⟩
      omega
  · -- `Dm = 3`: `{v₁, v₂}` is a TDS
    set v₂ := par hT r v₁ with hv₂
    have hd2 : depth hT r v₂ + 1 = depth hT r v₁ := depth_par hv₁r
    have hv₂r : v₂ ≠ r := ne_root_of_depth_pos (by omega)
    have h12 : T.Adj v₂ v₁ := par_adj hv₁r
    have hp2 : par hT r v₂ = r := hpar0 _ hv₂r (by omega)
    have h2r : T.Adj r v₂ := by have := par_adj (hT := hT) hv₂r; rwa [hp2] at this
    have hone : ∀ y, depth hT r y = 1 → y = v₂ := by
      intro y hy
      by_contra hne
      have hyr : y ≠ r := ne_root_of_depth_pos (by omega)
      have hpy := par_adj (hT := hT) hyr
      rw [hpar0 y hyr hy] at hpy
      have := depth_eq_four_of_path5 hT hpy.symm h2r h12 h01 hne (ne_of_depth_ne hT r (by omega))
        (ne_of_depth_ne hT r (by omega)) (ne_of_depth_ne hT r (by omega)) (ne_of_depth_ne hT r (by omega))
        (ne_of_depth_ne hT r (by omega))
      have := hpair y v₀
      omega
    have hdom : IsTotalDominating T {v₁, v₂} := by
      intro y
      by_cases hyr : y = r
      · exact ⟨v₂, by simp, hyr ▸ h2r⟩
      have hyd := depth_par (hT := hT) hyr
      have hpy := par_adj (hT := hT) hyr
      by_cases hy1 : depth hT r y = 1
      · rw [hone y hy1]; exact ⟨v₁, by simp, h12⟩
      by_cases hy2 : depth hT r y = 2
      · have : par hT r y = v₂ := hone _ (by omega)
        exact ⟨v₂, by simp, by rw [← this]; exact hpy.symm⟩
      have hy3 : depth hT r y = 3 := by have := hmax y; omega
      set p := par hT r y
      have hpr : p ≠ r := ne_root_of_depth_pos (by omega)
      have hpp : par hT r p = v₂ := hone _ (by have := depth_par (hT := hT) hpr; omega)
      by_cases hpv : p = v₁
      · exact ⟨v₁, by simp, hpv ▸ hpy.symm⟩
      exfalso
      have hyv₀ : y ≠ v₀ := by rintro rfl; exact hpv rfl
      have hpr' := par_adj (hT := hT) hpr
      rw [hpp] at hpr'
      have := depth_eq_four_of_path5 hT hpy.symm hpr'.symm h12 h01
        (ne_of_depth_ne hT r (by omega)) (ne_of_depth_ne hT r (by omega)) hyv₀ hpv
        (ne_of_depth_ne hT r (by omega)) (ne_of_depth_ne hT r (by omega))
      have := hpair y v₀
      omega
    have hγ : totalDominationNumber T ≤ 2 :=
      (totalDominationNumber_le hdom).trans card_le_two
    have hn4 : 4 ≤ Fintype.card V := by
      have hsub : ({v₀, v₁, v₂, r} : Finset V) ⊆ univ := subset_univ _
      have := card_le_card hsub
      rw [card_univ, card_insert_of_notMem, card_insert_of_notMem, card_pair hv₂r] at this
      · exact this
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨ne_of_depth_ne hT r (by omega), hv₁r⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨ne_of_depth_ne hT r (by omega), ne_of_depth_ne hT r (by omega), hv₀r⟩
    omega

/-! ### Case 1: a vertex with two leaf neighbours -/

/-- **Case 1.** Some vertex `s` has two leaf neighbours `x ≠ x'`; `T' = T - x`, `k = 0`. -/
theorem case1 (hT : T.IsTree) (IH : BoundBelow.{u} (Fintype.card V))
    (hn5 : 5 ≤ Fintype.card V) {s x x' : V} (hxx' : x ≠ x') (hx : T.degree x = 1)
    (hx' : T.degree x' = 1) (hsx : T.Adj s x) (hsx' : T.Adj s x') :
    2 * totalDominationNumber T ≤ Fintype.card V + numCompDegTwo T + epsilon T := by
  have hA := hT.isAcyclic
  set X : Finset V := {x} with hX
  set S : Finset V := Xᶜ with hS
  have adjx : ∀ v, T.Adj v x → v = s := fun v hv => eq_of_adj_of_degree_one hx hv.symm hsx.symm
  have adjx' : ∀ v, T.Adj v x' → v = s := fun v hv =>
    eq_of_adj_of_degree_one hx' hv.symm hsx'.symm
  have hsxne : s ≠ x := hsx.ne
  have hsx'ne : s ≠ x' := hsx'.ne
  have hnX : ∀ v, nbrIn T X v = if v = s then 1 else 0 := by
    intro v
    rw [hX, nbrIn_singleton]
    by_cases hv : v = s
    · subst hv; simp [hsx]
    · simp only [hv, ite_false]
      exact ite_eq_right fun h => hv (adjx v h)
  have hmemS : ∀ v, v ∈ S ↔ v ≠ x := fun v => by simp [hS, hX]
  have hcardS : S.card = Fintype.card V - 1 := by
    rw [hS, card_compl, hX, card_singleton]
  -- `deg s ≥ 3`, since otherwise `T = P₃`
  have hs3 : 3 ≤ T.degree s := by
    by_contra hlt
    have h2 : T.degree s = 2 := by have := two_le_degree hsx hsx' hxx'; omega
    have hcl : ∀ y ∈ ({x, s, x'} : Set V), ∀ z, T.Adj y z → z ∈ ({x, s, x'} : Set V) := by
      intro y hy z hz
      rcases hy with rfl | rfl | rfl
      · exact Or.inr (Or.inl (adjx z hz.symm))
      · rcases eq_or_eq_of_degree_two h2 hsx hsx' hxx' hz with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (adjx' z hz.symm))
    have hall := forall_mem_of_closed hT.connected (Set.mem_insert x _) hcl
    have : (univ : Finset V) ⊆ {x, s, x'} := fun v _ => by
      rcases hall v with h | h | h <;> simp_all
    have := card_le_card this
    rw [card_univ] at this
    have := card_le_three (a := x) (b := s) (c := x')
    omega
  have hconn : (T.induce (S : Set V)).Connected := by
    have := hT.connected.induce_compl_singleton_of_degree_eq_one hx
    rw [hS, hX, coe_compl, coe_singleton]
    exact this
  have hnbr : ∀ v, v ≠ s → nbrIn T S v + 0 = T.degree v := fun v hv => by
    have := nbrIn_compl (T := T) (X := X) v
    rwa [hnX, ite_eq_right hv] at this
  have hx'S : nbrIn T S x' = 1 := by have := hnbr x' (Ne.symm hsx'ne); omega
  have hlift : ∀ D' : Finset (S : Set V), IsTotalDominating (T.induce (S : Set V)) D' →
      ∃ D : Finset V, IsTotalDominating T D ∧ D.card ≤ D'.card + 0 := by
    intro D' hD'
    have hsD := mem_tds_sub S hD' ((hmemS x').mpr (Ne.symm hxx')) ((hmemS s).mpr hsxne) hx'S
      hsx'.symm
    obtain ⟨h1, h2⟩ := lift_tds S hD' ∅ (fun v hv => by
      have : v = x := by by_contra h; exact hv ((hmemS v).mpr h)
      subst this
      exact ⟨s, mem_union_left _ hsD, hsx.symm⟩)
    exact ⟨_, h1, by simp⟩
  have hred := reduce hT IH (S := S) (by omega) (by omega) hconn 0 hlift
  -- `D₂(T')` is `D₂(T)`, plus `s` when `deg s = 3`
  have hD2 : D2in T S = if T.degree s = 3 then insert s (degTwo T) else degTwo T := by
    ext v
    rw [hS, mem_D2in_compl, hnX]
    by_cases hv : v = s
    · rw [hv, ite_eq_left rfl]
      have hsX : s ∉ X := by simp [hX, hsxne]
      split_ifs with h3
      · simp only [mem_insert_self, iff_true]
        exact ⟨hsX, by omega⟩
      · rw [mem_degTwo]
        constructor
        · rintro ⟨-, h⟩; omega
        · intro h; omega
    · have hvx : v ∉ X ↔ v ≠ x := by simp [hX]
      rw [hvx]
      split_ifs <;> simp only [mem_insert, hv, false_or, mem_degTwo, add_zero] <;>
        exact ⟨fun h => h.2, fun h => ⟨fun e => by rw [e, hx] at h; omega, h⟩⟩
  have hκ : kappa T (D2in T S) ≤ kappa T (degTwo T) + 1 := by
    rw [hD2]
    split_ifs with h3
    · exact kappa_insert_le hA (by simp [mem_degTwo]; omega)
    · omega
  rw [numCompDegTwo_eq_kappa]
  unfold epsIn at hred
  split_ifs at hred with hexc
  · -- `T'` is exceptional: `κ(T') = 1`, and `D₂(T) ≠ ∅`
    have hκ1 := kappa_D2in_of_path hT (by omega) hconn hexc.2
    obtain ⟨t, hst, htx, htx'⟩ := exists_adj_ne_ne (a := x) (b := x') hs3
    have htS : t ∈ S := (hmemS t).mpr htx
    have hts : t ≠ s := hst.ne.symm
    have hdt := hnbr t hts
    have ht1 : T.degree t ≠ 1 := by
      intro h1
      have hsub := subset_of_closed_sub hconn (X := {x', s, t}) (mem_insert_self _ _)
        (by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact (hmemS _).mpr (Ne.symm hxx')
          · exact (hmemS _).mpr hsxne
          · exact htS)
        (by
          intro y hy z hz hyz
          simp only [mem_insert, mem_singleton] at hy ⊢
          rcases hy with rfl | rfl | rfl
          · exact Or.inr (Or.inl (adjx' z hyz.symm))
          · rcases eq_or_eq_of_nbrIn_le_two (hexc.2 y ((hmemS _).mpr hsxne))
              ((hmemS _).mpr (Ne.symm hxx')) htS (Ne.symm htx') hsx' hst hz hyz with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl (eq_of_adj_of_degree_one h1 hyz hst.symm)))
      have := card_le_card hsub
      have := card_le_three (a := x') (b := s) (c := t)
      omega
    have ht2 : T.degree t = 2 := by
      have := hexc.2 t htS
      have := (T.degree_pos_iff_exists_adj t).mpr ⟨s, hst.symm⟩
      omega
    have := kappa_pos (T := T) ⟨t, mem_degTwo.mpr ht2⟩
    omega
  · omega

/-! ### The rooted setting of Cases 2 and 3 -/

/-- "Every support vertex has exactly one leaf neighbour" (Case 1 fails). -/
def OneLeaf (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  ∀ s a b, T.Adj s a → T.Adj s b → T.degree a = 1 → T.degree b = 1 → a = b

section Rooted

variable {hT : T.IsTree} {r : V} {Dm : ℕ}

/-- A vertex of maximum depth is a leaf. -/
theorem deep_degree (hmax : ∀ y, depth hT r y ≤ Dm) (hDm : 1 ≤ Dm) {y : V}
    (hy : depth hT r y = Dm) : T.degree y = 1 :=
  degree_eq_one_of_no_child (ne_root_of_depth_pos (hT := hT) (r := r) (by omega))
    (fun b _ hb => by have := hmax b; omega)

/-- A non-leaf vertex at depth `Dm - 1` is the top of a pendant `P₂`. -/
theorem pendant_P2 (hmax : ∀ y, depth hT r y ≤ Dm) (H1 : OneLeaf T) {x : V} (hx : x ≠ r)
    (hxd : depth hT r x + 1 = Dm) (hx1 : T.degree x ≠ 1) :
    ∃ c, T.Adj x c ∧ depth hT r c = Dm ∧ T.degree c = 1 ∧ T.degree x = 2 ∧
      ∀ z, T.Adj x z → z = par hT r x ∨ z = c := by
  have hpx := par_adj (hT := hT) hx
  have h2 : 2 ≤ T.degree x := by
    have := (T.degree_pos_iff_exists_adj x).mpr ⟨_, hpx.symm⟩
    omega
  obtain ⟨c, hxc, hcp⟩ := exists_adj_ne (a := par hT r x) h2
  have hcd : depth hT r c = Dm := by rw [depth_child hx hxc hcp]; omega
  have hc1 := deep_degree hmax (by omega) hcd
  have hnb : ∀ z, T.Adj x z → z = par hT r x ∨ z = c := by
    intro z hz
    by_cases hzp : z = par hT r x
    · exact Or.inl hzp
    · right
      have hzd : depth hT r z = Dm := by rw [depth_child hx hz hzp]; omega
      exact H1 x z c hz hxc (deep_degree hmax (by omega) hzd) hc1
  refine ⟨c, hxc, hcd, hc1, degree_eq_two_of_nbrs hpx.symm hxc (Ne.symm hcp) hnb, hnb⟩

end Rooted

/-! ### Case 2 -/

/-- **Case 2.** `v₂` has a second child `u₁ ≠ v₁` that is the top of a pendant `P₂` `u₁u₀`;
`T' = T - {u₀, u₁}`, `k = 1`. -/
theorem case2 (hT : T.IsTree) (IH : BoundBelow.{u} (Fintype.card V)) {r v₀ : V}
    (hmax : ∀ y, depth hT r y ≤ depth hT r v₀) (hD4 : 4 ≤ depth hT r v₀) (H1 : OneLeaf T)
    {u₁ : V} (hu₁ : T.Adj (par hT r (par hT r v₀)) u₁)
    (hu₁3 : u₁ ≠ par hT r (par hT r (par hT r v₀))) (hu₁1 : u₁ ≠ par hT r v₀)
    (hdu₁ : T.degree u₁ ≠ 1) :
    2 * totalDominationNumber T ≤ Fintype.card V + numCompDegTwo T + epsilon T := by
  have hA := hT.isAcyclic
  obtain ⟨Dm, hDm⟩ : ∃ m, depth hT r v₀ = m := ⟨_, rfl⟩
  rw [hDm] at hmax hD4
  have hv₀r : v₀ ≠ r := ne_root_of_depth_pos (by omega)
  set v₁ := par hT r v₀ with hv₁
  have hd1 : depth hT r v₁ + 1 = depth hT r v₀ := depth_par hv₀r
  have hv₁r : v₁ ≠ r := ne_root_of_depth_pos (by omega)
  set v₂ := par hT r v₁ with hv₂
  have hd2 : depth hT r v₂ + 1 = depth hT r v₁ := depth_par hv₁r
  have hv₂r : v₂ ≠ r := ne_root_of_depth_pos (by omega)
  set v₃ := par hT r v₂ with hv₃
  have hd3 : depth hT r v₃ + 1 = depth hT r v₂ := depth_par hv₂r
  have h01 : T.Adj v₁ v₀ := par_adj hv₀r
  have h12 : T.Adj v₂ v₁ := par_adj hv₁r
  have h23 : T.Adj v₃ v₂ := par_adj hv₂r
  have hdeg0 : T.degree v₀ = 1 := deep_degree hmax (by omega) hDm
  obtain ⟨c₁, hc₁, hc₁d, -, hdeg1, hnb1'⟩ := pendant_P2 hmax H1 hv₁r (by omega)
    (by have := two_le_degree h12.symm h01 (ne_of_depth_ne hT r (by omega)); omega)
  have hnb1 : ∀ z, T.Adj v₁ z → z = v₂ ∨ z = v₀ := by
    intro z hz
    rcases hnb1' z hz with h | h
    · exact Or.inl h
    · right
      rw [h]
      exact H1 v₁ c₁ v₀ hc₁ h01 (deep_degree hmax (by omega) hc₁d) hdeg0
  have hnb0 : ∀ z, T.Adj v₀ z → z = v₁ := fun z hz => eq_of_adj_of_degree_one hdeg0 hz h01.symm
  -- `u₁` and its leaf child `u₀`
  have hu₁d : depth hT r u₁ = depth hT r v₂ + 1 := depth_child hv₂r hu₁ hu₁3
  have hu₁r : u₁ ≠ r := ne_root_of_depth_pos (by omega)
  have hpu₁ : par hT r u₁ = v₂ := par_of_child hu₁ hu₁d
  obtain ⟨u₀, hu₁u₀, hu₀d, hdegu₀, hdegu₁, hnbu₁'⟩ := pendant_P2 hmax H1 hu₁r (by omega) hdu₁
  have hnbu₁ : ∀ z, T.Adj u₁ z → z = v₂ ∨ z = u₀ := by
    intro z hz; rw [← hpu₁]; exact hnbu₁' z hz
  have hnbu₀ : ∀ z, T.Adj u₀ z → z = u₁ := fun z hz =>
    eq_of_adj_of_degree_one hdegu₀ hz hu₁u₀.symm
  have hpu₀ : par hT r u₀ = u₁ := par_of_child hu₁u₀ (by omega)
  have hu₀v₀ : u₀ ≠ v₀ := by
    intro h
    apply hu₁1
    rw [← hpu₀, h]
  have hdeg2 : 3 ≤ T.degree v₂ := three_le_degree h12 hu₁ h23.symm (Ne.symm hu₁1)
    (ne_of_depth_ne hT r (by omega)) hu₁3
  have hv₂u₁ : v₂ ≠ u₁ := ne_of_depth_ne hT r (by omega)
  -- `T' = T - {u₀, u₁}`
  set X : Finset V := {u₀, u₁} with hX
  set S : Finset V := Xᶜ with hS
  have hmemX : ∀ v, v ∈ X ↔ v = u₀ ∨ v = u₁ := fun v => by simp [hX]
  have hu₀u₁ : u₀ ≠ u₁ := hu₁u₀.ne.symm
  have hgen : ∀ v, v ∉ X → v ≠ v₂ → nbrIn T X v = 0 := by
    intro v hvX hv2
    apply nbrIn_eq_zero
    intro w hw hvw
    rcases (hmemX w).mp hw with rfl | rfl
    · exact hvX ((hmemX v).mpr (Or.inr (hnbu₀ v hvw.symm)))
    · rcases hnbu₁ v hvw.symm with h | h
      · exact hv2 h
      · exact hvX ((hmemX v).mpr (Or.inl h))
  have hv₀X : v₀ ∉ X := by
    rw [hmemX]
    rintro (h | h)
    · exact hu₀v₀ h.symm
    · exact ne_of_depth_ne hT r (by omega) h
  have hv₁X : v₁ ∉ X := by
    rw [hmemX]
    rintro (h | h)
    · exact ne_of_depth_ne hT r (by omega) h
    · exact hu₁1 h.symm
  have hv₂X : v₂ ∉ X := by
    rw [hmemX]
    rintro (h | h) <;> exact ne_of_depth_ne hT r (by omega) h
  have hv₂n : nbrIn T X v₂ = 1 := by
    refine nbrIn_eq_one_of ((hmemX u₁).mpr (Or.inr rfl)) hu₁ fun w hw h => ?_
    rcases (hmemX w).mp hw with rfl | rfl
    · exact absurd (hnbu₀ v₂ h.symm) hv₂u₁
    · rfl
  have hconn : (T.induce (S : Set V)).Connected := by
    refine conn_rooted (hT := hT) (r := r) X (fun h => ?_) ?_
    · rcases (hmemX r).mp h with h | h
      · rw [← h, depth_self] at hu₀d; omega
      · exact hu₁r h.symm
    · intro z hz c hzc hcd
      rcases (hmemX z).mp hz with rfl | rfl
      · have := hmax c; omega
      · rcases hnbu₁ c hzc with h | h
        · rw [h] at hcd; omega
        · exact (hmemX c).mpr (Or.inl h)
  have hcardS : S.card + 2 = Fintype.card V := by
    rw [hS, card_compl, hX, card_pair hu₀u₁]
    have : 2 ≤ Fintype.card V := by
      have := card_le_univ ({u₀, u₁} : Finset V)
      rwa [card_pair hu₀u₁] at this
    omega
  have hS3 : 3 ≤ S.card := by
    have hsub : ({v₀, v₁, v₂} : Finset V) ⊆ S := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rw [hS, mem_compl]
      rcases hv with rfl | rfl | rfl <;> assumption
    have := card_le_card hsub
    rwa [card_three (ne_of_depth_ne hT r (by omega)) (ne_of_depth_ne hT r (by omega))
      (ne_of_depth_ne hT r (by omega))] at this
  have hlift : ∀ D' : Finset (S : Set V), IsTotalDominating (T.induce (S : Set V)) D' →
      ∃ D : Finset V, IsTotalDominating T D ∧ D.card ≤ D'.card + 1 := by
    intro D' hD'
    have hn0 : nbrIn T S v₀ = 1 := by
      rw [hS, nbrIn_compl_of_zero (hgen v₀ hv₀X (ne_of_depth_ne hT r (by omega))), hdeg0]
    have hn1 : nbrIn T S v₁ = 2 := by
      rw [hS, nbrIn_compl_of_zero (hgen v₁ hv₁X (ne_of_depth_ne hT r (by omega))), hdeg1]
    obtain ⟨D₂, hD₂, hc₂, -, hv₂D⟩ := exists_tds_swap_sub S hD' (l := v₀) (s := v₁) (t := v₂)
      (mem_compl.mpr hv₀X) (mem_compl.mpr hv₁X) (mem_compl.mpr hv₂X) hn0 h01.symm hn1
      h12.symm (ne_of_depth_ne hT r (by omega))
    obtain ⟨h1, h2⟩ := lift_tds S hD₂ {u₁} (fun v hv => by
      rcases (hmemX v).mp (by simpa [hS] using hv) with rfl | rfl
      · exact ⟨u₁, mem_union_right _ (mem_singleton_self _), hu₁u₀.symm⟩
      · exact ⟨v₂, mem_union_left _ hv₂D, hu₁.symm⟩)
    rw [card_singleton] at h2
    exact ⟨_, h1, by omega⟩
  have hred := reduce hT IH (S := S) (by omega) hS3 hconn 1 hlift
  -- components
  set C := (degTwo T).erase u₁ with hC
  have hT2 : degTwo T = insert u₁ C := (insert_erase (mem_degTwo.mpr hdegu₁)).symm
  have hκT : kappa T (degTwo T) = kappa T C + 1 := by
    rw [hT2]
    refine kappa_insert_of_isolated hA (notMem_erase _ _) fun w hw h => ?_
    have hw2 := mem_degTwo.mp (mem_of_mem_erase hw)
    rcases hnbu₁ w h with rfl | rfl <;> omega
  have hv₁C : v₁ ∈ C := mem_erase.mpr ⟨Ne.symm hu₁1, mem_degTwo.mpr hdeg1⟩
  have hv₂C : v₂ ∉ C := fun h => by have := mem_degTwo.mp (mem_of_mem_erase h); omega
  have hκ' : kappa T (D2in T S) ≤ kappa T C := by
    have key : ∀ v, v ≠ v₂ → (v ∈ D2in T S ↔ v ∈ C) := by
      intro v hv2
      by_cases hvX : v ∈ X
      · simp only [hS, not_mem_D2in_compl hvX, false_iff, hC, mem_erase, mem_degTwo]
        rcases (hmemX v).mp hvX with rfl | rfl
        · omega
        · simp
      · rw [hS, mem_D2in_compl_of_zero hvX (hgen v hvX hv2), hC, mem_erase, mem_degTwo]
        exact ⟨fun h => ⟨fun e => hvX ((hmemX v).mpr (Or.inr e)), h⟩, fun h => h.2⟩
    by_cases h3 : T.degree v₂ = 3
    · have : D2in T S = insert v₂ C := by
        ext v
        by_cases hv2 : v = v₂
        · rw [hv2, hS, mem_D2in_compl_of_one hv₂X hv₂n]; simp [h3]
        · rw [key v hv2, mem_insert]; simp [hv2]
      rw [this]
      exact kappa_insert_le_of_adj hA hv₂C hv₁C h12
    · have : D2in T S = C := by
        ext v
        by_cases hv2 : v = v₂
        · rw [hv2, hS, mem_D2in_compl_of_one hv₂X hv₂n]
          simp only [h3, false_iff]
          exact hv₂C
        · exact key v hv2
      rw [this]
  have := epsIn_le_one (T := T) S
  rw [numCompDegTwo_eq_kappa]
  omega

/-! ### Case 3B -/

/-- **Case 3B.** Case 2 fails for `v₀`, and `v₂` has a leaf child `w`; `T' = T - {v₀, v₁}`,
`k = 1`. -/
theorem case3B (hT : T.IsTree) (IH : BoundBelow.{u} (Fintype.card V)) {r v₀ : V}
    (hmax : ∀ y, depth hT r y ≤ depth hT r v₀) (hD4 : 4 ≤ depth hT r v₀) (H1 : OneLeaf T)
    (hno2 : ∀ u, T.Adj (par hT r (par hT r v₀)) u → u ≠ par hT r (par hT r (par hT r v₀)) →
      u ≠ par hT r v₀ → T.degree u = 1)
    {w : V} (hw : T.Adj (par hT r (par hT r v₀)) w)
    (hw3 : w ≠ par hT r (par hT r (par hT r v₀))) (hdw : T.degree w = 1) :
    2 * totalDominationNumber T ≤ Fintype.card V + numCompDegTwo T + epsilon T := by
  have hA := hT.isAcyclic
  obtain ⟨Dm, hDm⟩ : ∃ m, depth hT r v₀ = m := ⟨_, rfl⟩
  rw [hDm] at hmax hD4
  have hv₀r : v₀ ≠ r := ne_root_of_depth_pos (by omega)
  set v₁ := par hT r v₀ with hv₁
  have hd1 : depth hT r v₁ + 1 = depth hT r v₀ := depth_par hv₀r
  have hv₁r : v₁ ≠ r := ne_root_of_depth_pos (by omega)
  set v₂ := par hT r v₁ with hv₂
  have hd2 : depth hT r v₂ + 1 = depth hT r v₁ := depth_par hv₁r
  have hv₂r : v₂ ≠ r := ne_root_of_depth_pos (by omega)
  set v₃ := par hT r v₂ with hv₃
  have hd3 : depth hT r v₃ + 1 = depth hT r v₂ := depth_par hv₂r
  have hv₃r : v₃ ≠ r := ne_root_of_depth_pos (by omega)
  set v₄ := par hT r v₃ with hv₄
  have hd4 : depth hT r v₄ + 1 = depth hT r v₃ := depth_par hv₃r
  have h01 : T.Adj v₁ v₀ := par_adj hv₀r
  have h12 : T.Adj v₂ v₁ := par_adj hv₁r
  have h23 : T.Adj v₃ v₂ := par_adj hv₂r
  have h34 : T.Adj v₄ v₃ := par_adj hv₃r
  have hdeg0 : T.degree v₀ = 1 := deep_degree hmax (by omega) hDm
  obtain ⟨c₁, hc₁, hc₁d, -, hdeg1, hnb1'⟩ := pendant_P2 hmax H1 hv₁r (by omega)
    (by have := two_le_degree h12.symm h01 (ne_of_depth_ne hT r (by omega)); omega)
  have hnb1 : ∀ z, T.Adj v₁ z → z = v₂ ∨ z = v₀ := by
    intro z hz
    rcases hnb1' z hz with h | h
    · exact Or.inl h
    · right
      rw [h]
      exact H1 v₁ c₁ v₀ hc₁ h01 (deep_degree hmax (by omega) hc₁d) hdeg0
  have hnb0 : ∀ z, T.Adj v₀ z → z = v₁ := fun z hz => eq_of_adj_of_degree_one hdeg0 hz h01.symm
  have hwd : depth hT r w = depth hT r v₂ + 1 := depth_child hv₂r hw hw3
  have hwv₁ : w ≠ v₁ := fun h => by rw [h] at hdw; omega
  have hnb2 : ∀ z, T.Adj v₂ z → z = v₁ ∨ z = w ∨ z = v₃ := by
    intro z hz
    by_cases hz3 : z = v₃
    · exact Or.inr (Or.inr hz3)
    by_cases hz1 : z = v₁
    · exact Or.inl hz1
    exact Or.inr (Or.inl (H1 v₂ z w hz hw (hno2 z hz hz3 hz1) hdw))
  have hdeg2 : T.degree v₂ = 3 := degree_eq_three_of_nbrs h12 hw h23.symm (Ne.symm hwv₁)
    (ne_of_depth_ne hT r (by omega)) hw3 hnb2
  have hdeg3 : 2 ≤ T.degree v₃ := two_le_degree h23 h34.symm (ne_of_depth_ne hT r (by omega))
  -- `T' = T - {v₀, v₁}`
  set X : Finset V := {v₀, v₁} with hX
  set S : Finset V := Xᶜ with hS
  have hmemX : ∀ v, v ∈ X ↔ v = v₀ ∨ v = v₁ := fun v => by simp [hX]
  have hv₀v₁ : v₀ ≠ v₁ := h01.ne.symm
  have hgen : ∀ v, v ∉ X → v ≠ v₂ → nbrIn T X v = 0 := by
    intro v hvX hv2
    apply nbrIn_eq_zero
    intro x hx hvx
    rcases (hmemX x).mp hx with rfl | rfl
    · exact hvX ((hmemX v).mpr (Or.inr (hnb0 v hvx.symm)))
    · rcases hnb1 v hvx.symm with h | h
      · exact hv2 h
      · exact hvX ((hmemX v).mpr (Or.inl h))
  have hnotX : ∀ v, depth hT r v + 2 ≤ Dm → v ∉ X := by
    intro v hv hvX
    rcases (hmemX v).mp hvX with rfl | rfl <;> omega
  have hwX : w ∉ X := by
    rw [hmemX]
    rintro (h | h)
    · exact ne_of_depth_ne hT r (by omega) h
    · exact hwv₁ h
  have hv₂X : v₂ ∉ X := hnotX v₂ (by omega)
  have hv₃X : v₃ ∉ X := hnotX v₃ (by omega)
  have hv₂n : nbrIn T X v₂ = 1 := by
    refine nbrIn_eq_one_of ((hmemX v₁).mpr (Or.inr rfl)) h12 fun x hx h => ?_
    rcases (hmemX x).mp hx with rfl | rfl
    · exact absurd (hnb0 v₂ h.symm) (ne_of_depth_ne hT r (by omega))
    · rfl
  have hconn : (T.induce (S : Set V)).Connected := by
    refine conn_rooted (hT := hT) (r := r) X (hnotX r (by rw [depth_self]; omega)) ?_
    intro z hz c hzc hcd
    rcases (hmemX z).mp hz with rfl | rfl
    · have := hmax c; omega
    · rcases hnb1 c hzc with h | h
      · rw [h] at hcd; omega
      · exact (hmemX c).mpr (Or.inl h)
  have hcardS : S.card + 2 = Fintype.card V := by
    rw [hS, card_compl, hX, card_pair hv₀v₁]
    have := card_le_univ ({v₀, v₁} : Finset V)
    rw [card_pair hv₀v₁] at this
    omega
  have hS3 : 3 ≤ S.card := by
    have hsub : ({w, v₂, v₃} : Finset V) ⊆ S := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rw [hS, mem_compl]
      rcases hv with rfl | rfl | rfl <;> assumption
    have := card_le_card hsub
    rwa [card_three (ne_of_depth_ne hT r (by omega)) (ne_of_depth_ne hT r (by omega))
      (ne_of_depth_ne hT r (by omega))] at this
  have hlift : ∀ D' : Finset (S : Set V), IsTotalDominating (T.induce (S : Set V)) D' →
      ∃ D : Finset V, IsTotalDominating T D ∧ D.card ≤ D'.card + 1 := by
    intro D' hD'
    have hnw : nbrIn T S w = 1 := by
      rw [hS, nbrIn_compl_of_zero (hgen w hwX (ne_of_depth_ne hT r (by omega))), hdw]
    have hv₂D := mem_tds_sub S hD' (mem_compl.mpr hwX) (mem_compl.mpr hv₂X) hnw hw.symm
    obtain ⟨h1, h2⟩ := lift_tds S hD' {v₁} (fun v hv => by
      rcases (hmemX v).mp (by simpa [hS] using hv) with rfl | rfl
      · exact ⟨v₁, mem_union_right _ (mem_singleton_self _), h01.symm⟩
      · exact ⟨v₂, mem_union_left _ hv₂D, h12.symm⟩)
    rw [card_singleton] at h2
    exact ⟨_, h1, h2⟩
  have hred := reduce hT IH (S := S) (by omega) hS3 hconn 1 hlift
  -- components
  set C := (degTwo T).erase v₁ with hC
  have hT2 : degTwo T = insert v₁ C := (insert_erase (mem_degTwo.mpr hdeg1)).symm
  have hκT : kappa T (degTwo T) = kappa T C + 1 := by
    rw [hT2]
    refine kappa_insert_of_isolated hA (notMem_erase _ _) fun x hx h => ?_
    have hx2 := mem_degTwo.mp (mem_of_mem_erase hx)
    rcases hnb1 x h with rfl | rfl <;> omega
  have hv₂C : v₂ ∉ C := fun h => by have := mem_degTwo.mp (mem_of_mem_erase h); omega
  have hD2 : D2in T S = insert v₂ C := by
    ext v
    by_cases hv2 : v = v₂
    · rw [hv2, hS, mem_D2in_compl_of_one hv₂X hv₂n]; simp [hdeg2]
    · rw [mem_insert, or_iff_right hv2]
      by_cases hvX : v ∈ X
      · simp only [hS, not_mem_D2in_compl hvX, false_iff, hC, mem_erase, mem_degTwo]
        rcases (hmemX v).mp hvX with rfl | rfl
        · omega
        · simp
      · rw [hS, mem_D2in_compl_of_zero hvX (hgen v hvX hv2), hC, mem_erase, mem_degTwo]
        exact ⟨fun h => ⟨fun e => hvX ((hmemX v).mpr (Or.inr e)), h⟩, fun h => h.2⟩
  have hins := kappa_insert hA hv₂C
  rw [← hD2] at hins
  rw [numCompDegTwo_eq_kappa]
  unfold epsIn at hred
  split_ifs at hred with hexc
  · -- `T'` exceptional: `v₃ ∈ C`, so `κ(C) ≥ 1` and `κ(T) ≥ 2`
    have hκ1 := kappa_D2in_of_path hT hS3 hconn hexc.2
    have hn3 : nbrIn T S v₃ = T.degree v₃ := by
      rw [hS]; exact nbrIn_compl_of_zero (hgen v₃ hv₃X (ne_of_depth_ne hT r (by omega)))
    have h3 : T.degree v₃ = 2 := by
      have := hexc.2 v₃ (mem_compl.mpr hv₃X); omega
    have hv₃C : v₃ ∈ C := mem_erase.mpr ⟨ne_of_depth_ne hT r (by omega), mem_degTwo.mpr h3⟩
    have := nbrIn_pos hv₃C h23.symm
    omega
  · omega

/-! ### Case 3A-i -/

/-- **Case 3A-i.** `deg v₁ = deg v₂ = deg v₃ = 2`; `T' = T - {v₀, v₁, v₂, v₃}`, `k = 2`, with
`T = P₅` and `T = P₆` (`n' ≤ 2`) treated directly. -/
theorem case3A_i (hT : T.IsTree) (IH : BoundBelow.{u} (Fintype.card V)) {r v₀ : V}
    (hmax : ∀ y, depth hT r y ≤ depth hT r v₀) (hD4 : 4 ≤ depth hT r v₀)
    (hdeg1 : T.degree (par hT r v₀) = 2) (hdeg2 : T.degree (par hT r (par hT r v₀)) = 2)
    (hdeg3 : T.degree (par hT r (par hT r (par hT r v₀))) = 2) :
    2 * totalDominationNumber T ≤ Fintype.card V + numCompDegTwo T + epsilon T := by
  have hA := hT.isAcyclic
  obtain ⟨Dm, hDm⟩ : ∃ m, depth hT r v₀ = m := ⟨_, rfl⟩
  rw [hDm] at hmax hD4
  have hv₀r : v₀ ≠ r := ne_root_of_depth_pos (by omega)
  set v₁ := par hT r v₀ with hv₁
  have hd1 : depth hT r v₁ + 1 = depth hT r v₀ := depth_par hv₀r
  have hv₁r : v₁ ≠ r := ne_root_of_depth_pos (by omega)
  set v₂ := par hT r v₁ with hv₂
  have hd2 : depth hT r v₂ + 1 = depth hT r v₁ := depth_par hv₁r
  have hv₂r : v₂ ≠ r := ne_root_of_depth_pos (by omega)
  set v₃ := par hT r v₂ with hv₃
  have hd3 : depth hT r v₃ + 1 = depth hT r v₂ := depth_par hv₂r
  have hv₃r : v₃ ≠ r := ne_root_of_depth_pos (by omega)
  set v₄ := par hT r v₃ with hv₄
  have hd4 : depth hT r v₄ + 1 = depth hT r v₃ := depth_par hv₃r
  have h01 : T.Adj v₁ v₀ := par_adj hv₀r
  have h12 : T.Adj v₂ v₁ := par_adj hv₁r
  have h23 : T.Adj v₃ v₂ := par_adj hv₂r
  have h34 : T.Adj v₄ v₃ := par_adj hv₃r
  have hdeg0 : T.degree v₀ = 1 := deep_degree hmax (by omega) hDm
  have hnb0 : ∀ z, T.Adj v₀ z → z = v₁ := fun z hz => eq_of_adj_of_degree_one hdeg0 hz h01.symm
  have hnb1 : ∀ z, T.Adj v₁ z → z = v₂ ∨ z = v₀ := fun z hz =>
    eq_or_eq_of_degree_two hdeg1 h12.symm h01 (ne_of_depth_ne hT r (by omega)) hz
  have hnb2 : ∀ z, T.Adj v₂ z → z = v₃ ∨ z = v₁ := fun z hz =>
    eq_or_eq_of_degree_two hdeg2 h23.symm h12 (ne_of_depth_ne hT r (by omega)) hz
  have hnb3 : ∀ z, T.Adj v₃ z → z = v₄ ∨ z = v₂ := fun z hz =>
    eq_or_eq_of_degree_two hdeg3 h34.symm h23 (ne_of_depth_ne hT r (by omega)) hz
  -- `T' = T - {v₀, v₁, v₂, v₃}`
  set X : Finset V := {v₀, v₁, v₂, v₃} with hX
  set S : Finset V := Xᶜ with hS
  have hmemX : ∀ v, v ∈ X ↔ v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ := fun v => by simp [hX]
  have hgen : ∀ v, v ∉ X → v ≠ v₄ → nbrIn T X v = 0 := by
    intro v hvX hv4
    apply nbrIn_eq_zero
    intro x hx hvx
    rcases (hmemX x).mp hx with rfl | rfl | rfl | rfl
    · exact hvX ((hmemX v).mpr (Or.inr (Or.inl (hnb0 v hvx.symm))))
    · rcases hnb1 v hvx.symm with h | h
      · exact hvX ((hmemX v).mpr (Or.inr (Or.inr (Or.inl h))))
      · exact hvX ((hmemX v).mpr (Or.inl h))
    · rcases hnb2 v hvx.symm with h | h
      · exact hvX ((hmemX v).mpr (Or.inr (Or.inr (Or.inr h))))
      · exact hvX ((hmemX v).mpr (Or.inr (Or.inl h)))
    · rcases hnb3 v hvx.symm with h | h
      · exact hv4 h
      · exact hvX ((hmemX v).mpr (Or.inr (Or.inr (Or.inl h))))
  have hnotX : ∀ v, depth hT r v + 4 ≤ Dm → v ∉ X := by
    intro v hv hvX
    rcases (hmemX v).mp hvX with rfl | rfl | rfl | rfl <;> omega
  have hv₄X : v₄ ∉ X := hnotX v₄ (by omega)
  have hv₄S : v₄ ∈ S := mem_compl.mpr hv₄X
  have hv₄n : nbrIn T X v₄ = 1 := by
    refine nbrIn_eq_one_of ((hmemX v₃).mpr (Or.inr (Or.inr (Or.inr rfl)))) h34 fun x hx h => ?_
    rcases (hmemX x).mp hx with rfl | rfl | rfl | rfl
    · exact absurd (hnb0 v₄ h.symm) (ne_of_depth_ne hT r (by omega))
    · rcases hnb1 v₄ h.symm with h' | h' <;> exact absurd h' (ne_of_depth_ne hT r (by omega))
    · rcases hnb2 v₄ h.symm with h' | h' <;> exact absurd h' (ne_of_depth_ne hT r (by omega))
    · rfl
  have hconn : (T.induce (S : Set V)).Connected := by
    refine conn_rooted (hT := hT) (r := r) X (hnotX r (by rw [depth_self]; omega)) ?_
    intro z hz c hzc hcd
    rcases (hmemX z).mp hz with rfl | rfl | rfl | rfl
    · have := hmax c; omega
    · rcases hnb1 c hzc with h | h
      · rw [h] at hcd; omega
      · exact (hmemX c).mpr (Or.inl h)
    · rcases hnb2 c hzc with h | h
      · rw [h] at hcd; omega
      · exact (hmemX c).mpr (Or.inr (Or.inl h))
    · rcases hnb3 c hzc with h | h
      · rw [h] at hcd; omega
      · exact (hmemX c).mpr (Or.inr (Or.inr (Or.inl h)))
  have hcardX : X.card = 4 := card_four (ne_of_depth_ne hT r (by omega))
    (ne_of_depth_ne hT r (by omega)) (ne_of_depth_ne hT r (by omega))
    (ne_of_depth_ne hT r (by omega)) (ne_of_depth_ne hT r (by omega))
    (ne_of_depth_ne hT r (by omega))
  have hcardS : S.card + 4 = Fintype.card V := by
    rw [hS, card_compl, hcardX]
    have := card_le_univ X
    omega
  have hκpos : 1 ≤ numCompDegTwo T := numCompDegTwo_pos ⟨v₁, mem_degTwo.mpr hdeg1⟩
  -- dominating the deleted path by `v₁, v₂`
  have hdomX : ∀ v ∈ X, ∃ w ∈ ({v₁, v₂} : Finset V), T.Adj v w := by
    intro v hv
    rcases (hmemX v).mp hv with rfl | rfl | rfl | rfl
    · exact ⟨v₁, by simp, h01.symm⟩
    · exact ⟨v₂, by simp, h12.symm⟩
    · exact ⟨v₁, by simp, h12⟩
    · exact ⟨v₂, by simp, h23⟩
  by_cases hS3 : 3 ≤ S.card
  swap
  · -- `n' ≤ 2`: `T = P₅` or `T = P₆`
    have hS1 : 1 ≤ S.card := card_pos.mpr ⟨v₄, hv₄S⟩
    rcases (by omega : S.card = 1 ∨ S.card = 2) with h1 | h2
    · -- `T = P₅`: `{v₁, v₂, v₃}` is a TDS
      have hS : ∀ v ∈ S, v = v₄ := fun v hv => card_le_one.mp (by omega) v hv v₄ hv₄S
      have hdom : IsTotalDominating T {v₁, v₂, v₃} := by
        intro v
        by_cases hvX : v ∈ X
        · obtain ⟨w, hw, hvw⟩ := hdomX v hvX
          exact ⟨w, by simp only [mem_insert, mem_singleton] at hw ⊢; tauto, hvw⟩
        · rw [hS v (mem_compl.mpr hvX)]
          exact ⟨v₃, by simp, h34⟩
      have := (totalDominationNumber_le hdom).trans card_le_three
      omega
    · -- `T = P₆`: `{v₁, v₂, v₃, v₄}` is a TDS and `ε(T) = 1`
      obtain ⟨y, hyS, hyv₄⟩ := exists_mem_ne (by omega : 1 < S.card) v₄
      have hS : ∀ v ∈ S, v = v₄ ∨ v = y := by
        intro v hv
        by_contra hne
        push Not at hne
        have hsub : ({v₄, y, v} : Finset V) ⊆ S := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have := card_le_card hsub
        rw [card_three (Ne.symm hyv₄) (Ne.symm hne.1) (Ne.symm hne.2)] at this
        omega
      have hyX : y ∉ X := mem_compl.mp hyS
      have hyv : T.Adj y v₄ := by
        obtain ⟨z, hz⟩ := card_pos.mp (nbrIn_pos_of_conn (by omega) hconn hyS)
        rw [mem_filter] at hz
        rcases hS z hz.1 with rfl | rfl
        · exact hz.2
        · exact absurd hz.2 (T.loopless.irrefl _)
      have hdom : IsTotalDominating T {v₁, v₂, v₃, v₄} := by
        intro v
        by_cases hvX : v ∈ X
        · obtain ⟨w, hw, hvw⟩ := hdomX v hvX
          exact ⟨w, by simp only [mem_insert, mem_singleton] at hw ⊢; tauto, hvw⟩
        · rcases hS v (mem_compl.mpr hvX) with rfl | rfl
          · exact ⟨v₃, by simp, h34⟩
          · exact ⟨v₄, by simp, hyv⟩
      have hγ := (totalDominationNumber_le hdom).trans card_le_four
      have heps : epsilon T = 1 := by
        unfold epsilon
        rw [ite_eq_left]
        refine ⟨by omega, fun v => ?_⟩
        by_cases hvX : v ∈ X
        · rcases (hmemX v).mp hvX with rfl | rfl | rfl | rfl <;> omega
        rcases hS v (mem_compl.mpr hvX) with h | h
        · rw [h]
          refine degree_le_two_of_nbrs (a := v₃) (b := y) fun z hz => ?_
          by_cases hzX : z ∈ X
          · left
            rcases (hmemX z).mp hzX with rfl | rfl | rfl | rfl
            · exact absurd (hnb0 v₄ hz.symm) (ne_of_depth_ne hT r (by omega))
            · rcases hnb1 v₄ hz.symm with h' | h' <;>
                exact absurd h' (ne_of_depth_ne hT r (by omega))
            · rcases hnb2 v₄ hz.symm with h' | h' <;>
                exact absurd h' (ne_of_depth_ne hT r (by omega))
            · rfl
          · rcases hS z (mem_compl.mpr hzX) with h' | h'
            · rw [h'] at hz; exact absurd hz (T.loopless.irrefl _)
            · exact Or.inr h'
        · rw [h]
          have := degree_le_one_of_nbrs (T := T) (x := y) (a := v₄) fun z hz => by
            by_cases hzX : z ∈ X
            · exfalso
              have := hgen y hyX hyv₄
              exact absurd (nbrIn_pos hzX hz) (by omega)
            · rcases hS z (mem_compl.mpr hzX) with h' | h'
              · exact h'
              · rw [h'] at hz; exact absurd hz (T.loopless.irrefl _)
          omega
      omega
  -- `n' ≥ 3`
  have hlift : ∀ D' : Finset (S : Set V), IsTotalDominating (T.induce (S : Set V)) D' →
      ∃ D : Finset V, IsTotalDominating T D ∧ D.card ≤ D'.card + 2 := by
    intro D' hD'
    obtain ⟨h1, h2⟩ := lift_tds S hD' {v₁, v₂} (fun v hv => by
      obtain ⟨w, hw, hvw⟩ := hdomX v (by simpa [hS] using hv)
      exact ⟨w, mem_union_right _ hw, hvw⟩)
    have := card_le_two (a := v₁) (b := v₂)
    exact ⟨_, h1, by omega⟩
  have hred := reduce hT IH (S := S) (by omega) hS3 hconn 2 hlift
  have hn4 : nbrIn T S v₄ + 1 = T.degree v₄ := by
    have := nbrIn_compl_of_one hv₄n; rwa [← hS] at this
  have hn4pos := nbrIn_pos_of_conn (by omega) hconn hv₄S
  -- components: `C = D₂(T) ∖ {v₁, v₂, v₃, v₄}`
  set C := (degTwo T).filter (fun v => v ∉ X ∧ v ≠ v₄) with hC
  have hmemC : ∀ v, v ∈ C ↔ T.degree v = 2 ∧ v ∉ X ∧ v ≠ v₄ := fun v => by
    simp [hC, mem_degTwo]
  have hXC : ∀ v ∈ X, v ∉ C := fun v hv h => ((hmemC v).mp h).2.1 hv
  have hv₄C : v₄ ∉ C := fun h => ((hmemC _).mp h).2.2 rfl
  have key : ∀ v, v ≠ v₄ → (v ∈ D2in T S ↔ v ∈ C) := by
    intro v hv4
    by_cases hvX : v ∈ X
    · simp only [hS, not_mem_D2in_compl hvX, false_iff]
      exact hXC v hvX
    · rw [hS, mem_D2in_compl_of_zero hvX (hgen v hvX hv4), hmemC]
      exact ⟨fun h => ⟨h, hvX, hv4⟩, fun h => h.1⟩
  have hD2 : D2in T S = if T.degree v₄ = 3 then insert v₄ C else C := by
    ext v
    by_cases hv4 : v = v₄
    · rw [hv4, hS, mem_D2in_compl_of_one hv₄X hv₄n]
      split_ifs with h3
      · simp [h3]
      · simp only [h3, false_iff]; exact hv₄C
    · split_ifs
      · rw [key v hv4, mem_insert]; simp [hv4]
      · exact key v hv4
  have hv₀m : v₀ ∈ X := (hmemX _).mpr (Or.inl rfl)
  have hv₁m : v₁ ∈ X := (hmemX _).mpr (Or.inr (Or.inl rfl))
  have hv₂m : v₂ ∈ X := (hmemX _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hv₃m : v₃ ∈ X := (hmemX _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  -- lower bound on `κ(T)` by inserting `v₃, v₂, v₁` (and `v₄` if `deg v₄ = 2`)
  have hup : ∀ B : Finset V, (∀ v ∈ X, v ∉ B) →
      degTwo T = insert v₁ (insert v₂ (insert v₃ B)) →
      kappa T B ≤ kappa T (insert v₃ B) → kappa T (insert v₃ B) ≤ kappa T (degTwo T) := by
    intro B hB hT2 _
    have hv₂B : v₂ ∉ insert v₃ B := by
      rw [mem_insert, not_or]; exact ⟨ne_of_depth_ne hT r (by omega), hB _ hv₂m⟩
    have hv₁B : v₁ ∉ insert v₂ (insert v₃ B) := by
      simp only [mem_insert, not_or]
      exact ⟨ne_of_depth_ne hT r (by omega), ne_of_depth_ne hT r (by omega), hB _ hv₁m⟩
    have e2 := le_kappa_insert_of_out hA hv₂B hdeg2 h12 (by
      simp only [mem_insert, not_or]
      exact ⟨ne_of_depth_ne hT r (by omega), hB _ hv₁m⟩)
    have e1 := le_kappa_insert_of_out hA hv₁B hdeg1 h01 (by
      simp only [mem_insert, not_or]
      exact ⟨ne_of_depth_ne hT r (by omega), ne_of_depth_ne hT r (by omega), hB _ hv₀m⟩)
    rw [hT2]
    omega
  have hlow : (T.degree v₄ = 2 → kappa T C ≤ kappa T (degTwo T)) ∧
      (T.degree v₄ ≠ 2 → kappa T C + 1 ≤ kappa T (degTwo T)) := by
    constructor
    · intro h2
      set B := insert v₄ C with hB
      have hBX : ∀ v ∈ X, v ∉ B := by
        intro v hv hvB
        rcases mem_insert.mp hvB with h | h
        · exact hv₄X (h ▸ hv)
        · exact hXC v hv h
      have hT2 : degTwo T = insert v₁ (insert v₂ (insert v₃ B)) := by
        ext v
        simp only [mem_degTwo, mem_insert, hB, hmemC]
        constructor
        · intro h
          by_cases hvX : v ∈ X
          · rcases (hmemX v).mp hvX with rfl | rfl | rfl | rfl
            · omega
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
          · by_cases hv4 : v = v₄
            · exact Or.inr (Or.inr (Or.inr (Or.inl hv4)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hvX, hv4⟩)))
        · rintro (rfl | rfl | rfl | rfl | h)
          · exact hdeg1
          · exact hdeg2
          · exact hdeg3
          · exact h2
          · exact h.1
      have e4 := le_kappa_insert_of_out hA hv₄C h2 h34 (hXC _ hv₃m)
      rw [← hB] at e4
      have hv₃B : v₃ ∉ B := hBX _ hv₃m
      have e3 := le_kappa_insert_of_out hA hv₃B hdeg3 h23 (hBX _ hv₂m)
      have := hup B hBX hT2 e3
      omega
    · intro h2
      have hT2 : degTwo T = insert v₁ (insert v₂ (insert v₃ C)) := by
        ext v
        simp only [mem_degTwo, mem_insert, hmemC]
        constructor
        · intro h
          by_cases hvX : v ∈ X
          · rcases (hmemX v).mp hvX with rfl | rfl | rfl | rfl
            · omega
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
          · have hv4 : v ≠ v₄ := by rintro rfl; exact h2 h
            exact Or.inr (Or.inr (Or.inr ⟨h, hvX, hv4⟩))
        · rintro (rfl | rfl | rfl | h)
          · exact hdeg1
          · exact hdeg2
          · exact hdeg3
          · exact h.1
      have e3 : kappa T (insert v₃ C) = kappa T C + 1 :=
        kappa_insert_of_isolated hA (hXC _ hv₃m) fun x hx h => by
          rcases hnb3 x h with rfl | rfl
          · exact hv₄C hx
          · exact hXC _ hv₂m hx
      have := hup C hXC hT2 (by omega)
      omega
  rw [numCompDegTwo_eq_kappa] at hκpos ⊢
  unfold epsIn at hred
  split_ifs at hred with hexc
  · -- `T'` exceptional
    have hκ1 := kappa_D2in_of_path hT hS3 hconn hexc.2
    have hS6 : 6 ≤ S.card := by omega
    by_cases h42 : T.degree v₄ = 2
    · -- `v₄` is an end of `T'`: `T = P_{n}` with `n ≡ 2 (mod 4)`, so `ε(T) = 1`
      have heps : epsilon T = 1 := by
        unfold epsilon
        rw [ite_eq_left]
        refine ⟨by omega, fun v => ?_⟩
        by_cases hvX : v ∈ X
        · rcases (hmemX v).mp hvX with rfl | rfl | rfl | rfl <;> omega
        by_cases hv4 : v = v₄
        · rw [hv4, h42]
        · have := hexc.2 v (mem_compl.mpr hvX)
          rw [hS, nbrIn_compl_of_zero (hgen v hvX hv4)] at this
          exact this
      omega
    · -- `deg v₄ = 3`: `κ(C) = #(N(v₄) ∩ C) ≥ 1`
      have h43 : T.degree v₄ = 3 := by have := hexc.2 v₄ hv₄S; omega
      rw [ite_eq_left h43] at hD2
      have hins := kappa_insert hA hv₄C
      rw [← hD2, hκ1] at hins
      have hne : 0 < nbrIn T C v₄ := by
        obtain ⟨p, q, hpq, hpqe⟩ := card_eq_two.mp (show (S.filter (T.Adj v₄)).card = 2 by
          have := hexc.2 v₄ hv₄S
          have e : nbrIn T S v₄ = 2 := by omega
          exact e)
        have hp : p ∈ S.filter (T.Adj v₄) := by rw [hpqe]; simp
        have hq : q ∈ S.filter (T.Adj v₄) := by rw [hpqe]; simp
        rw [mem_filter] at hp hq
        have hpX := mem_compl.mp hp.1
        have hqX := mem_compl.mp hq.1
        have hp4 : p ≠ v₄ := hp.2.ne.symm
        have hq4 : q ≠ v₄ := hq.2.ne.symm
        have hpd : nbrIn T S p = T.degree p := by
          rw [hS]; exact nbrIn_compl_of_zero (hgen p hpX hp4)
        have hqd : nbrIn T S q = T.degree q := by
          rw [hS]; exact nbrIn_compl_of_zero (hgen q hqX hq4)
        by_cases hp2 : T.degree p = 2
        · exact nbrIn_pos ((hmemC p).mpr ⟨hp2, hpX, hp4⟩) hp.2
        by_cases hq2 : T.degree q = 2
        · exact nbrIn_pos ((hmemC q).mpr ⟨hq2, hqX, hq4⟩) hq.2
        exfalso
        have hp1 : T.degree p = 1 := by
          have := hexc.2 p hp.1
          have := (T.degree_pos_iff_exists_adj p).mpr ⟨v₄, hp.2.symm⟩
          omega
        have hq1 : T.degree q = 1 := by
          have := hexc.2 q hq.1
          have := (T.degree_pos_iff_exists_adj q).mpr ⟨v₄, hq.2.symm⟩
          omega
        have hsub := subset_of_closed_sub hconn (X := {p, v₄, q}) (mem_insert_self _ _)
          (by
            intro y hy
            simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact hp.1
            · exact hv₄S
            · exact hq.1)
          (by
            intro y hy z hz hyz
            simp only [mem_insert, mem_singleton] at hy ⊢
            rcases hy with rfl | rfl | rfl
            · exact Or.inr (Or.inl (eq_of_adj_of_degree_one hp1 hyz hp.2.symm))
            · rcases eq_or_eq_of_nbrIn_le_two (hexc.2 _ hv₄S) hp.1 hq.1 hpq hp.2 hq.2 hz hyz
                with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl (eq_of_adj_of_degree_one hq1 hyz hq.2.symm)))
        have := card_le_card hsub
        have := card_le_three (a := p) (b := v₄) (c := q)
        omega
      have := hlow.2 h42
      omega
  · -- `T'` not exceptional: `κ(T') ≤ κ(T)`
    have hκ' : kappa T (D2in T S) ≤ kappa T (degTwo T) := by
      by_cases h3 : T.degree v₄ = 3
      · rw [hD2, ite_eq_left h3]
        have := kappa_insert_le hA hv₄C (T := T)
        have := hlow.2 (by omega)
        omega
      · rw [hD2, ite_eq_right h3]
        by_cases h2 : T.degree v₄ = 2
        · exact hlow.1 h2
        · have := hlow.2 h2; omega
    omega

/-! ### Case 3A-ii (α) -/

/-- **Case 3A-ii (α).** `deg v₁ = deg v₂ = 2`, `deg v₃ ≥ 3`, and `v₃` has a leaf child `w`;
`T' = T - {v₀, w}`, `k = 1`. -/
theorem case3A_alpha (hT : T.IsTree) (IH : BoundBelow.{u} (Fintype.card V)) {r v₀ : V}
    (hmax : ∀ y, depth hT r y ≤ depth hT r v₀) (hD4 : 4 ≤ depth hT r v₀)
    (hdeg1 : T.degree (par hT r v₀) = 2) (hdeg2 : T.degree (par hT r (par hT r v₀)) = 2)
    (hdeg3 : 3 ≤ T.degree (par hT r (par hT r (par hT r v₀))))
    {w : V} (hw : T.Adj (par hT r (par hT r (par hT r v₀))) w)
    (hw2 : w ≠ par hT r (par hT r v₀))
    (hw4 : w ≠ par hT r (par hT r (par hT r (par hT r v₀)))) (hdw : T.degree w = 1) :
    2 * totalDominationNumber T ≤ Fintype.card V + numCompDegTwo T + epsilon T := by
  have hA := hT.isAcyclic
  obtain ⟨Dm, hDm⟩ : ∃ m, depth hT r v₀ = m := ⟨_, rfl⟩
  rw [hDm] at hmax hD4
  have hv₀r : v₀ ≠ r := ne_root_of_depth_pos (by omega)
  set v₁ := par hT r v₀ with hv₁
  have hd1 : depth hT r v₁ + 1 = depth hT r v₀ := depth_par hv₀r
  have hv₁r : v₁ ≠ r := ne_root_of_depth_pos (by omega)
  set v₂ := par hT r v₁ with hv₂
  have hd2 : depth hT r v₂ + 1 = depth hT r v₁ := depth_par hv₁r
  have hv₂r : v₂ ≠ r := ne_root_of_depth_pos (by omega)
  set v₃ := par hT r v₂ with hv₃
  have hd3 : depth hT r v₃ + 1 = depth hT r v₂ := depth_par hv₂r
  have hv₃r : v₃ ≠ r := ne_root_of_depth_pos (by omega)
  set v₄ := par hT r v₃ with hv₄
  have hd4 : depth hT r v₄ + 1 = depth hT r v₃ := depth_par hv₃r
  have h01 : T.Adj v₁ v₀ := par_adj hv₀r
  have h12 : T.Adj v₂ v₁ := par_adj hv₁r
  have h23 : T.Adj v₃ v₂ := par_adj hv₂r
  have h34 : T.Adj v₄ v₃ := par_adj hv₃r
  have hdeg0 : T.degree v₀ = 1 := deep_degree hmax (by omega) hDm
  have hnb0 : ∀ z, T.Adj v₀ z → z = v₁ := fun z hz => eq_of_adj_of_degree_one hdeg0 hz h01.symm
  have hnb1 : ∀ z, T.Adj v₁ z → z = v₂ ∨ z = v₀ := fun z hz =>
    eq_or_eq_of_degree_two hdeg1 h12.symm h01 (ne_of_depth_ne hT r (by omega)) hz
  have hnb2 : ∀ z, T.Adj v₂ z → z = v₃ ∨ z = v₁ := fun z hz =>
    eq_or_eq_of_degree_two hdeg2 h23.symm h12 (ne_of_depth_ne hT r (by omega)) hz
  have hwd : depth hT r w = depth hT r v₃ + 1 := depth_child hv₃r hw hw4
  have hnbw : ∀ z, T.Adj w z → z = v₃ := fun z hz => eq_of_adj_of_degree_one hdw hz hw.symm
  -- `T' = T - {v₀, w}`
  set X : Finset V := {v₀, w} with hX
  set S : Finset V := Xᶜ with hS
  have hmemX : ∀ v, v ∈ X ↔ v = v₀ ∨ v = w := fun v => by simp [hX]
  have hv₀w : v₀ ≠ w := ne_of_depth_ne hT r (by omega)
  have hgen : ∀ v, v ∉ X → v ≠ v₁ → v ≠ v₃ → nbrIn T X v = 0 := by
    intro v hvX hv1 hv3
    apply nbrIn_eq_zero
    intro x hx hvx
    rcases (hmemX x).mp hx with rfl | rfl
    · exact hv1 (hnb0 v hvx.symm)
    · exact hv3 (hnbw v hvx.symm)
  have hnotX : ∀ v, depth hT r v + 3 ≤ Dm → v ∉ X := by
    intro v hv hvX
    rcases (hmemX v).mp hvX with rfl | rfl <;> omega
  have hv₁X : v₁ ∉ X := by
    rw [hmemX]; rintro (h | h) <;> exact ne_of_depth_ne hT r (by omega) h
  have hv₂X : v₂ ∉ X := by
    rw [hmemX]; rintro (h | h)
    · exact ne_of_depth_ne hT r (by omega) h
    · exact hw2 h.symm
  have hv₃X : v₃ ∉ X := hnotX v₃ (by omega)
  have hv₄X : v₄ ∉ X := hnotX v₄ (by omega)
  have hv₁n : nbrIn T X v₁ = 1 := by
    refine nbrIn_eq_one_of ((hmemX v₀).mpr (Or.inl rfl)) h01 fun x hx h => ?_
    rcases (hmemX x).mp hx with rfl | rfl
    · rfl
    · exact absurd (hnbw v₁ h.symm) (ne_of_depth_ne hT r (by omega))
  have hv₃n : nbrIn T X v₃ = 1 := by
    refine nbrIn_eq_one_of ((hmemX w).mpr (Or.inr rfl)) hw fun x hx h => ?_
    rcases (hmemX x).mp hx with rfl | rfl
    · exact absurd (hnb0 v₃ h.symm) (ne_of_depth_ne hT r (by omega))
    · rfl
  have hconn : (T.induce (S : Set V)).Connected := by
    refine conn_rooted (hT := hT) (r := r) X (hnotX r (by rw [depth_self]; omega)) ?_
    intro z hz c hzc hcd
    rcases (hmemX z).mp hz with rfl | rfl
    · have := hmax c; omega
    · rw [hnbw c hzc] at hcd; omega
  have hcardS : S.card + 2 = Fintype.card V := by
    rw [hS, card_compl, hX, card_pair hv₀w]
    have := card_le_univ ({v₀, w} : Finset V)
    rw [card_pair hv₀w] at this
    omega
  have hS3 : 3 ≤ S.card := by
    have hsub : ({v₁, v₂, v₃} : Finset V) ⊆ S := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rw [hS, mem_compl]
      rcases hv with rfl | rfl | rfl <;> assumption
    have := card_le_card hsub
    rwa [card_three (ne_of_depth_ne hT r (by omega)) (ne_of_depth_ne hT r (by omega))
      (ne_of_depth_ne hT r (by omega))] at this
  have hn1 : nbrIn T S v₁ = 1 := by
    have := nbrIn_compl_of_one hv₁n; rw [← hS] at this; omega
  have hn2 : nbrIn T S v₂ = 2 := by
    rw [hS, nbrIn_compl_of_zero (hgen v₂ hv₂X (ne_of_depth_ne hT r (by omega))
      (ne_of_depth_ne hT r (by omega))), hdeg2]
  have hn3 : nbrIn T S v₃ + 1 = T.degree v₃ := by
    have := nbrIn_compl_of_one hv₃n; rwa [← hS] at this
  have hlift : ∀ D' : Finset (S : Set V), IsTotalDominating (T.induce (S : Set V)) D' →
      ∃ D : Finset V, IsTotalDominating T D ∧ D.card ≤ D'.card + 1 := by
    intro D' hD'
    obtain ⟨D₂, hD₂, hc₂, -, hv₃D⟩ := exists_tds_swap_sub S hD' (l := v₁) (s := v₂) (t := v₃)
      (mem_compl.mpr hv₁X) (mem_compl.mpr hv₂X) (mem_compl.mpr hv₃X) hn1 h12.symm hn2
      h23.symm (ne_of_depth_ne hT r (by omega))
    obtain ⟨h1, h2⟩ := lift_tds S hD₂ {v₁} (fun v hv => by
      rcases (hmemX v).mp (by simpa [hS] using hv) with rfl | rfl
      · exact ⟨v₁, mem_union_right _ (mem_singleton_self _), h01.symm⟩
      · exact ⟨v₃, mem_union_left _ hv₃D, hw.symm⟩)
    rw [card_singleton] at h2
    exact ⟨_, h1, by omega⟩
  have hred := reduce hT IH (S := S) (by omega) hS3 hconn 1 hlift
  -- components: `C = D₂(T) ∖ {v₁}`
  set C := (degTwo T).erase v₁ with hC
  have hT2 : degTwo T = insert v₁ C := (insert_erase (mem_degTwo.mpr hdeg1)).symm
  have hv₂C : v₂ ∈ C := mem_erase.mpr ⟨ne_of_depth_ne hT r (by omega), mem_degTwo.mpr hdeg2⟩
  have hv₃C : v₃ ∉ C := fun h => by have := mem_degTwo.mp (mem_of_mem_erase h); omega
  have hκT : kappa T (degTwo T) = kappa T C := by
    have := kappa_insert hA (notMem_erase v₁ (degTwo T))
    have h1 : nbrIn T C v₁ = 1 := by
      refine nbrIn_eq_one_of hv₂C h12.symm fun x hx h => ?_
      rcases hnb1 x h with rfl | rfl
      · rfl
      · have := mem_degTwo.mp (mem_of_mem_erase hx); omega
    rw [← hC, ← hT2, h1] at this
    omega
  have key : ∀ v, v ≠ v₃ → (v ∈ D2in T S ↔ v ∈ C) := by
    intro v hv3
    by_cases hvX : v ∈ X
    · simp only [hS, not_mem_D2in_compl hvX, false_iff, hC, mem_erase, mem_degTwo]
      rcases (hmemX v).mp hvX with rfl | rfl <;> omega
    by_cases hv1 : v = v₁
    · rw [hv1, hS, mem_D2in_compl_of_one hv₁X hv₁n]
      simp [hC, hdeg1]
    · rw [hS, mem_D2in_compl_of_zero hvX (hgen v hvX hv1 hv3), hC, mem_erase, mem_degTwo]
      exact ⟨fun h => ⟨hv1, h⟩, fun h => h.2⟩
  have hD3 : T.degree v₃ = 3 → D2in T S = insert v₃ C := by
    intro h3
    ext v
    by_cases hv3 : v = v₃
    · rw [hv3, hS, mem_D2in_compl_of_one hv₃X hv₃n]; simp [h3]
    · rw [key v hv3, mem_insert]; simp [hv3]
  have hκ' : kappa T (D2in T S) ≤ kappa T C := by
    by_cases h3 : T.degree v₃ = 3
    · rw [hD3 h3]; exact kappa_insert_le_of_adj hA hv₃C hv₂C h23
    · have : D2in T S = C := by
        ext v
        by_cases hv3 : v = v₃
        · rw [hv3, hS, mem_D2in_compl_of_one hv₃X hv₃n]
          simp only [h3, false_iff]
          exact hv₃C
        · exact key v hv3
      rw [this]
  rw [numCompDegTwo_eq_kappa]
  unfold epsIn at hred
  split_ifs at hred with hexc
  · -- `T'` exceptional: `deg v₃ = 3`, and `v₂, v₄ ∈ C`, so `κ(T) = κ(C) ≥ 2`
    have hκ1 := kappa_D2in_of_path hT hS3 hconn hexc.2
    have h3 : T.degree v₃ = 3 := by have := hexc.2 v₃ (mem_compl.mpr hv₃X); omega
    have hins := kappa_insert hA hv₃C
    rw [← hD3 h3, hκ1] at hins
    have hv₄0 := hgen v₄ hv₄X (ne_of_depth_ne hT r (by omega)) (ne_of_depth_ne hT r (by omega))
    have hn4 : nbrIn T S v₄ = T.degree v₄ := by rw [hS]; exact nbrIn_compl_of_zero hv₄0
    have hS6 : 6 ≤ S.card := by omega
    have h4 : T.degree v₄ = 2 := by
      have hle := hexc.2 v₄ (mem_compl.mpr hv₄X)
      have hpos := (T.degree_pos_iff_exists_adj v₄).mpr ⟨v₃, h34⟩
      by_contra hne
      have h41 : T.degree v₄ = 1 := by omega
      have hsub := subset_of_closed_sub hconn (X := {v₁, v₂, v₃, v₄}) (mem_insert_self _ _)
        (by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rw [hS, mem_compl]
          rcases hy with rfl | rfl | rfl | rfl <;> assumption)
        (by
          intro y hy z hz hyz
          simp only [mem_insert, mem_singleton] at hy ⊢
          rcases hy with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (eq_of_nbrIn_eq_one hn1 (mem_compl.mpr hv₂X) h12.symm hz hyz))
          · rcases hnb2 z hyz with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl h
          · rcases eq_or_eq_of_nbrIn_le_two (hexc.2 _ (mem_compl.mpr hv₃X))
              (mem_compl.mpr hv₂X) (mem_compl.mpr hv₄X) (ne_of_depth_ne hT r (by omega))
              h23 h34.symm hz hyz with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl (eq_of_adj_of_degree_one h41 hyz h34))))
      have := card_le_card hsub
      have := card_le_four (a := v₁) (b := v₂) (c := v₃) (d := v₄)
      omega
    have hv₄C : v₄ ∈ C := mem_erase.mpr ⟨ne_of_depth_ne hT r (by omega), mem_degTwo.mpr h4⟩
    have := two_le_nbrIn hv₂C hv₄C (ne_of_depth_ne hT r (by omega)) h23 h34.symm
    omega
  · omega

/-! ### Case 3A-ii (β) -/

/-- **Case 3A-ii (β).** `deg v₁ = deg v₂ = 2`, `deg v₃ ≥ 3`, and `v₃` has a child `u₂` that is
the top of a pendant `P₃` `u₂u₁u₀`; `T' = T - {u₀, u₁, u₂}`, `k = 2`. -/
theorem case3A_beta (hT : T.IsTree) (IH : BoundBelow.{u} (Fintype.card V)) {r v₀ : V}
    (hmax : ∀ y, depth hT r y ≤ depth hT r v₀) (hD4 : 4 ≤ depth hT r v₀)
    (hdeg1 : T.degree (par hT r v₀) = 2) (hdeg2 : T.degree (par hT r (par hT r v₀)) = 2)
    (hdeg3 : 3 ≤ T.degree (par hT r (par hT r (par hT r v₀))))
    {u₂ u₁ u₀ : V} (hu₂ : T.Adj (par hT r (par hT r (par hT r v₀))) u₂)
    (hu₂2 : u₂ ≠ par hT r (par hT r v₀))
    (hu₂4 : u₂ ≠ par hT r (par hT r (par hT r (par hT r v₀))))
    (hu₁ : T.Adj u₂ u₁) (hu₁3 : u₁ ≠ par hT r (par hT r (par hT r v₀)))
    (hu₀ : T.Adj u₁ u₀) (hu₀2 : u₀ ≠ u₂)
    (hdegu₁ : T.degree u₁ = 2) (hdegu₂ : T.degree u₂ = 2) :
    2 * totalDominationNumber T ≤ Fintype.card V + numCompDegTwo T + epsilon T := by
  have hA := hT.isAcyclic
  obtain ⟨Dm, hDm⟩ : ∃ m, depth hT r v₀ = m := ⟨_, rfl⟩
  rw [hDm] at hmax hD4
  have hv₀r : v₀ ≠ r := ne_root_of_depth_pos (by omega)
  set v₁ := par hT r v₀ with hv₁
  have hd1 : depth hT r v₁ + 1 = depth hT r v₀ := depth_par hv₀r
  have hv₁r : v₁ ≠ r := ne_root_of_depth_pos (by omega)
  set v₂ := par hT r v₁ with hv₂
  have hd2 : depth hT r v₂ + 1 = depth hT r v₁ := depth_par hv₁r
  have hv₂r : v₂ ≠ r := ne_root_of_depth_pos (by omega)
  set v₃ := par hT r v₂ with hv₃
  have hd3 : depth hT r v₃ + 1 = depth hT r v₂ := depth_par hv₂r
  have hv₃r : v₃ ≠ r := ne_root_of_depth_pos (by omega)
  set v₄ := par hT r v₃ with hv₄
  have hd4 : depth hT r v₄ + 1 = depth hT r v₃ := depth_par hv₃r
  have h01 : T.Adj v₁ v₀ := par_adj hv₀r
  have h12 : T.Adj v₂ v₁ := par_adj hv₁r
  have h23 : T.Adj v₃ v₂ := par_adj hv₂r
  have h34 : T.Adj v₄ v₃ := par_adj hv₃r
  have hdeg0 : T.degree v₀ = 1 := deep_degree hmax (by omega) hDm
  have hnb0 : ∀ z, T.Adj v₀ z → z = v₁ := fun z hz => eq_of_adj_of_degree_one hdeg0 hz h01.symm
  have hnb1 : ∀ z, T.Adj v₁ z → z = v₂ ∨ z = v₀ := fun z hz =>
    eq_or_eq_of_degree_two hdeg1 h12.symm h01 (ne_of_depth_ne hT r (by omega)) hz
  have hnb2 : ∀ z, T.Adj v₂ z → z = v₃ ∨ z = v₁ := fun z hz =>
    eq_or_eq_of_degree_two hdeg2 h23.symm h12 (ne_of_depth_ne hT r (by omega)) hz
  have hu₂d : depth hT r u₂ = depth hT r v₃ + 1 := depth_child hv₃r hu₂ hu₂4
  have hu₂r : u₂ ≠ r := ne_root_of_depth_pos (by omega)
  have hpu₂ : par hT r u₂ = v₃ := par_of_child hu₂ hu₂d
  have hu₁d : depth hT r u₁ = depth hT r u₂ + 1 := depth_child hu₂r hu₁ (by rw [hpu₂]; exact hu₁3)
  have hu₁r : u₁ ≠ r := ne_root_of_depth_pos (by omega)
  have hpu₁ : par hT r u₁ = u₂ := par_of_child hu₁ hu₁d
  have hu₀d : depth hT r u₀ = depth hT r u₁ + 1 := depth_child hu₁r hu₀ (by rw [hpu₁]; exact hu₀2)
  have hpu₀ : par hT r u₀ = u₁ := par_of_child hu₀ hu₀d
  have hdegu₀ : T.degree u₀ = 1 := deep_degree hmax (by omega) (by omega)
  have hnbu₀ : ∀ z, T.Adj u₀ z → z = u₁ := fun z hz => eq_of_adj_of_degree_one hdegu₀ hz hu₀.symm
  have hnbu₁ : ∀ z, T.Adj u₁ z → z = u₂ ∨ z = u₀ := fun z hz =>
    eq_or_eq_of_degree_two hdegu₁ hu₁.symm hu₀ (Ne.symm hu₀2) hz
  have hnbu₂ : ∀ z, T.Adj u₂ z → z = v₃ ∨ z = u₁ := fun z hz =>
    eq_or_eq_of_degree_two hdegu₂ hu₂.symm hu₁ (ne_of_depth_ne hT r (by omega)) hz
  have hv₁u₁ : v₁ ≠ u₁ := fun h => hu₂2 (by rw [← hpu₁, ← h])
  have hv₀u₀ : v₀ ≠ u₀ := fun h => hv₁u₁ (by rw [← hpu₀, ← h])
  -- `T' = T - {u₀, u₁, u₂}`
  set X : Finset V := {u₀, u₁, u₂} with hX
  set S : Finset V := Xᶜ with hS
  have hmemX : ∀ v, v ∈ X ↔ v = u₀ ∨ v = u₁ ∨ v = u₂ := fun v => by simp [hX]
  have hgen : ∀ v, v ∉ X → v ≠ v₃ → nbrIn T X v = 0 := by
    intro v hvX hv3
    apply nbrIn_eq_zero
    intro x hx hvx
    rcases (hmemX x).mp hx with rfl | rfl | rfl
    · exact hvX ((hmemX v).mpr (Or.inr (Or.inl (hnbu₀ v hvx.symm))))
    · rcases hnbu₁ v hvx.symm with h | h
      · exact hvX ((hmemX v).mpr (Or.inr (Or.inr h)))
      · exact hvX ((hmemX v).mpr (Or.inl h))
    · rcases hnbu₂ v hvx.symm with h | h
      · exact hv3 h
      · exact hvX ((hmemX v).mpr (Or.inr (Or.inl h)))
  have hnotX : ∀ v, depth hT r v + 3 ≤ Dm → v ∉ X := by
    intro v hv hvX
    rcases (hmemX v).mp hvX with rfl | rfl | rfl <;> omega
  have hv₀X : v₀ ∉ X := by
    rw [hmemX]; rintro (h | h | h)
    · exact hv₀u₀ h
    all_goals exact ne_of_depth_ne hT r (by omega) h
  have hv₁X : v₁ ∉ X := by
    rw [hmemX]; rintro (h | h | h)
    · exact ne_of_depth_ne hT r (by omega) h
    · exact hv₁u₁ h
    · exact ne_of_depth_ne hT r (by omega) h
  have hv₂X : v₂ ∉ X := by
    rw [hmemX]; rintro (h | h | h)
    · exact ne_of_depth_ne hT r (by omega) h
    · exact ne_of_depth_ne hT r (by omega) h
    · exact hu₂2 h.symm
  have hv₃X : v₃ ∉ X := hnotX v₃ (by omega)
  have hv₄X : v₄ ∉ X := hnotX v₄ (by omega)
  have hv₃n : nbrIn T X v₃ = 1 := by
    refine nbrIn_eq_one_of ((hmemX u₂).mpr (Or.inr (Or.inr rfl))) hu₂ fun x hx h => ?_
    rcases (hmemX x).mp hx with rfl | rfl | rfl
    · exact absurd (hnbu₀ v₃ h.symm) (ne_of_depth_ne hT r (by omega))
    · rcases hnbu₁ v₃ h.symm with h' | h' <;> exact absurd h' (ne_of_depth_ne hT r (by omega))
    · rfl
  have hconn : (T.induce (S : Set V)).Connected := by
    refine conn_rooted (hT := hT) (r := r) X (hnotX r (by rw [depth_self]; omega)) ?_
    intro z hz c hzc hcd
    rcases (hmemX z).mp hz with rfl | rfl | rfl
    · have := hmax c; omega
    · rcases hnbu₁ c hzc with h | h
      · rw [h] at hcd; omega
      · exact (hmemX c).mpr (Or.inl h)
    · rcases hnbu₂ c hzc with h | h
      · rw [h] at hcd; omega
      · exact (hmemX c).mpr (Or.inr (Or.inl h))
  have hcardX : X.card = 3 := card_three (ne_of_depth_ne hT r (by omega))
    (ne_of_depth_ne hT r (by omega)) (ne_of_depth_ne hT r (by omega))
  have hcardS : S.card + 3 = Fintype.card V := by
    rw [hS, card_compl, hcardX]
    have := card_le_univ X
    omega
  have hS3 : 3 ≤ S.card := by
    have hsub : ({v₀, v₁, v₂} : Finset V) ⊆ S := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rw [hS, mem_compl]
      rcases hv with rfl | rfl | rfl <;> assumption
    have := card_le_card hsub
    rwa [card_three (ne_of_depth_ne hT r (by omega)) (ne_of_depth_ne hT r (by omega))
      (ne_of_depth_ne hT r (by omega))] at this
  have hlift : ∀ D' : Finset (S : Set V), IsTotalDominating (T.induce (S : Set V)) D' →
      ∃ D : Finset V, IsTotalDominating T D ∧ D.card ≤ D'.card + 2 := by
    intro D' hD'
    obtain ⟨h1, h2⟩ := lift_tds S hD' {u₁, u₂} (fun v hv => by
      rcases (hmemX v).mp (by simpa [hS] using hv) with rfl | rfl | rfl
      · exact ⟨u₁, mem_union_right _ (by simp), hu₀.symm⟩
      · exact ⟨u₂, mem_union_right _ (by simp), hu₁.symm⟩
      · exact ⟨u₁, mem_union_right _ (by simp), hu₁⟩)
    have := card_le_two (a := u₁) (b := u₂)
    exact ⟨_, h1, by omega⟩
  have hred := reduce hT IH (S := S) (by omega) hS3 hconn 2 hlift
  -- components: `C = D₂(T) ∖ {u₁, u₂}`
  set C := (degTwo T).filter (fun v => v ≠ u₁ ∧ v ≠ u₂) with hC
  have hmemC : ∀ v, v ∈ C ↔ T.degree v = 2 ∧ v ≠ u₁ ∧ v ≠ u₂ := fun v => by
    simp [hC, mem_degTwo]
  have hu₂C : u₂ ∉ C := fun h => ((hmemC _).mp h).2.2 rfl
  have hu₁C : u₁ ∉ insert u₂ C := by
    rw [mem_insert, not_or]
    exact ⟨ne_of_depth_ne hT r (by omega), fun h => ((hmemC _).mp h).2.1 rfl⟩
  have hT2 : degTwo T = insert u₁ (insert u₂ C) := by
    ext v
    rw [mem_degTwo, mem_insert, mem_insert, hmemC]
    constructor
    · intro h
      by_cases h1 : v = u₁
      · exact Or.inl h1
      by_cases h2 : v = u₂
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨h, h1, h2⟩)
    · rintro (rfl | rfl | h)
      · exact hdegu₁
      · exact hdegu₂
      · exact h.1
  have hκT : kappa T (degTwo T) = kappa T C + 1 := by
    have e1 : kappa T (insert u₂ C) = kappa T C + 1 :=
      kappa_insert_of_isolated hA hu₂C fun x hx h => by
        rcases hnbu₂ x h with rfl | rfl
        · have := ((hmemC _).mp hx).1; omega
        · exact ((hmemC _).mp hx).2.1 rfl
    have e2 := kappa_insert hA hu₁C
    have h1 : nbrIn T (insert u₂ C) u₁ = 1 := by
      refine nbrIn_eq_one_of (mem_insert_self _ _) hu₁.symm fun x hx h => ?_
      rcases hnbu₁ x h with rfl | rfl
      · rfl
      · rcases mem_insert.mp hx with h' | h'
        · exact absurd h' hu₀2
        · have := ((hmemC _).mp h').1; omega
    rw [h1] at e2
    rw [hT2]
    omega
  have hv₂C : v₂ ∈ C := (hmemC _).mpr ⟨hdeg2, ne_of_depth_ne hT r (by omega), Ne.symm hu₂2⟩
  have hv₃C : v₃ ∉ C := fun h => by have := ((hmemC _).mp h).1; omega
  have key : ∀ v, v ≠ v₃ → (v ∈ D2in T S ↔ v ∈ C) := by
    intro v hv3
    by_cases hvX : v ∈ X
    · simp only [hS, not_mem_D2in_compl hvX, false_iff, hmemC]
      rcases (hmemX v).mp hvX with rfl | rfl | rfl
      · omega
      · simp
      · simp
    · rw [hS, mem_D2in_compl_of_zero hvX (hgen v hvX hv3), hmemC]
      exact ⟨fun h => ⟨h, fun e => hvX ((hmemX v).mpr (Or.inr (Or.inl e))),
        fun e => hvX ((hmemX v).mpr (Or.inr (Or.inr e)))⟩, fun h => h.1⟩
  have hD3 : T.degree v₃ = 3 → D2in T S = insert v₃ C := by
    intro h3
    ext v
    by_cases hv3 : v = v₃
    · rw [hv3, hS, mem_D2in_compl_of_one hv₃X hv₃n]; simp [h3]
    · rw [key v hv3, mem_insert]; simp [hv3]
  have hκ' : kappa T (D2in T S) ≤ kappa T C := by
    by_cases h3 : T.degree v₃ = 3
    · rw [hD3 h3]; exact kappa_insert_le_of_adj hA hv₃C hv₂C h23
    · have : D2in T S = C := by
        ext v
        by_cases hv3 : v = v₃
        · rw [hv3, hS, mem_D2in_compl_of_one hv₃X hv₃n]
          simp only [h3, false_iff]
          exact hv₃C
        · exact key v hv3
      rw [this]
  rw [numCompDegTwo_eq_kappa]
  unfold epsIn at hred
  split_ifs at hred with hexc
  · -- `T'` exceptional: `deg v₃ = 3` and `v₂, v₄ ∈ C`, so `κ(T) = κ(C) + 1 ≥ 3`
    have hκ1 := kappa_D2in_of_path hT hS3 hconn hexc.2
    have hn3 : nbrIn T S v₃ + 1 = T.degree v₃ := by
      have := nbrIn_compl_of_one hv₃n; rwa [← hS] at this
    have h3 : T.degree v₃ = 3 := by have := hexc.2 v₃ (mem_compl.mpr hv₃X); omega
    have hins := kappa_insert hA hv₃C
    rw [← hD3 h3, hκ1] at hins
    have hv₄0 := hgen v₄ hv₄X (ne_of_depth_ne hT r (by omega))
    have hn4 : nbrIn T S v₄ = T.degree v₄ := by rw [hS]; exact nbrIn_compl_of_zero hv₄0
    have hS6 : 6 ≤ S.card := by omega
    have h4 : T.degree v₄ = 2 := by
      have hle := hexc.2 v₄ (mem_compl.mpr hv₄X)
      have hpos := (T.degree_pos_iff_exists_adj v₄).mpr ⟨v₃, h34⟩
      by_contra hne
      have h41 : T.degree v₄ = 1 := by omega
      have hsub := subset_of_closed_sub hconn (X := {v₀, v₁, v₂, v₃, v₄}) (mem_insert_self _ _)
        (by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rw [hS, mem_compl]
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by
          intro y hy z hz hyz
          simp only [mem_insert, mem_singleton] at hy ⊢
          rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (hnb0 z hyz))
          · rcases hnb1 z hyz with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl h
          · rcases hnb2 z hyz with h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inl h)
          · rcases eq_or_eq_of_nbrIn_le_two (hexc.2 _ (mem_compl.mpr hv₃X))
              (mem_compl.mpr hv₂X) (mem_compl.mpr hv₄X) (ne_of_depth_ne hT r (by omega))
              h23 h34.symm hz hyz with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_of_adj_of_degree_one h41 hyz h34)))))
      have := card_le_card hsub
      have := card_le_five (a := v₀) (b := v₁) (c := v₂) (d := v₃) (e := v₄)
      omega
    have hv₄C : v₄ ∈ C := (hmemC _).mpr ⟨h4, ne_of_depth_ne hT r (by omega),
      ne_of_depth_ne hT r (by omega)⟩
    have := two_le_nbrIn hv₂C hv₄C (ne_of_depth_ne hT r (by omega)) h23 h34.symm
    omega
  · omega

/-! ### Case 3A-ii (γ) -/

/-- **Case 3A-ii (γ).** `deg v₁ = deg v₂ = 2`, `deg v₃ ≥ 3`, and `v₃` has a child `u₁ ≠ v₂`
that is the top of a pendant `P₂` `u₁u₀`; `T' = T - {v₀, v₁, v₂}`, `k = 2`. -/
theorem case3A_gamma (hT : T.IsTree) (IH : BoundBelow.{u} (Fintype.card V)) {r v₀ : V}
    (hmax : ∀ y, depth hT r y ≤ depth hT r v₀) (hD4 : 4 ≤ depth hT r v₀)
    (hdeg1 : T.degree (par hT r v₀) = 2) (hdeg2 : T.degree (par hT r (par hT r v₀)) = 2)
    (hdeg3 : 3 ≤ T.degree (par hT r (par hT r (par hT r v₀))))
    {u₁ u₀ : V} (hu₁ : T.Adj (par hT r (par hT r (par hT r v₀))) u₁)
    (hu₁2 : u₁ ≠ par hT r (par hT r v₀))
    (hu₁4 : u₁ ≠ par hT r (par hT r (par hT r (par hT r v₀))))
    (hu₀ : T.Adj u₁ u₀) (hu₀3 : u₀ ≠ par hT r (par hT r (par hT r v₀)))
    (hdegu₀ : T.degree u₀ = 1) (hdegu₁ : T.degree u₁ = 2) :
    2 * totalDominationNumber T ≤ Fintype.card V + numCompDegTwo T + epsilon T := by
  have hA := hT.isAcyclic
  obtain ⟨Dm, hDm⟩ : ∃ m, depth hT r v₀ = m := ⟨_, rfl⟩
  rw [hDm] at hmax hD4
  have hv₀r : v₀ ≠ r := ne_root_of_depth_pos (by omega)
  set v₁ := par hT r v₀ with hv₁
  have hd1 : depth hT r v₁ + 1 = depth hT r v₀ := depth_par hv₀r
  have hv₁r : v₁ ≠ r := ne_root_of_depth_pos (by omega)
  set v₂ := par hT r v₁ with hv₂
  have hd2 : depth hT r v₂ + 1 = depth hT r v₁ := depth_par hv₁r
  have hv₂r : v₂ ≠ r := ne_root_of_depth_pos (by omega)
  set v₃ := par hT r v₂ with hv₃
  have hd3 : depth hT r v₃ + 1 = depth hT r v₂ := depth_par hv₂r
  have hv₃r : v₃ ≠ r := ne_root_of_depth_pos (by omega)
  set v₄ := par hT r v₃ with hv₄
  have hd4 : depth hT r v₄ + 1 = depth hT r v₃ := depth_par hv₃r
  have h01 : T.Adj v₁ v₀ := par_adj hv₀r
  have h12 : T.Adj v₂ v₁ := par_adj hv₁r
  have h23 : T.Adj v₃ v₂ := par_adj hv₂r
  have h34 : T.Adj v₄ v₃ := par_adj hv₃r
  have hdeg0 : T.degree v₀ = 1 := deep_degree hmax (by omega) hDm
  have hnb0 : ∀ z, T.Adj v₀ z → z = v₁ := fun z hz => eq_of_adj_of_degree_one hdeg0 hz h01.symm
  have hnb1 : ∀ z, T.Adj v₁ z → z = v₂ ∨ z = v₀ := fun z hz =>
    eq_or_eq_of_degree_two hdeg1 h12.symm h01 (ne_of_depth_ne hT r (by omega)) hz
  have hnb2 : ∀ z, T.Adj v₂ z → z = v₃ ∨ z = v₁ := fun z hz =>
    eq_or_eq_of_degree_two hdeg2 h23.symm h12 (ne_of_depth_ne hT r (by omega)) hz
  have hu₁d : depth hT r u₁ = depth hT r v₃ + 1 := depth_child hv₃r hu₁ hu₁4
  have hu₁r : u₁ ≠ r := ne_root_of_depth_pos (by omega)
  have hpu₁ : par hT r u₁ = v₃ := par_of_child hu₁ hu₁d
  have hu₀d : depth hT r u₀ = depth hT r u₁ + 1 := depth_child hu₁r hu₀ (by rw [hpu₁]; exact hu₀3)
  have hpu₀ : par hT r u₀ = u₁ := par_of_child hu₀ hu₀d
  have hnbu₀ : ∀ z, T.Adj u₀ z → z = u₁ := fun z hz => eq_of_adj_of_degree_one hdegu₀ hz hu₀.symm
  have hnbu₁ : ∀ z, T.Adj u₁ z → z = v₃ ∨ z = u₀ := fun z hz =>
    eq_or_eq_of_degree_two hdegu₁ hu₁.symm hu₀ (Ne.symm hu₀3) hz
  have hu₀v₁ : u₀ ≠ v₁ := fun h => hu₁2 (by rw [← hpu₀, h])
  -- `T' = T - {v₀, v₁, v₂}`
  set X : Finset V := {v₀, v₁, v₂} with hX
  set S : Finset V := Xᶜ with hS
  have hmemX : ∀ v, v ∈ X ↔ v = v₀ ∨ v = v₁ ∨ v = v₂ := fun v => by simp [hX]
  have hgen : ∀ v, v ∉ X → v ≠ v₃ → nbrIn T X v = 0 := by
    intro v hvX hv3
    apply nbrIn_eq_zero
    intro x hx hvx
    rcases (hmemX x).mp hx with rfl | rfl | rfl
    · exact hvX ((hmemX v).mpr (Or.inr (Or.inl (hnb0 v hvx.symm))))
    · rcases hnb1 v hvx.symm with h | h
      · exact hvX ((hmemX v).mpr (Or.inr (Or.inr h)))
      · exact hvX ((hmemX v).mpr (Or.inl h))
    · rcases hnb2 v hvx.symm with h | h
      · exact hv3 h
      · exact hvX ((hmemX v).mpr (Or.inr (Or.inl h)))
  have hnotX : ∀ v, depth hT r v + 3 ≤ Dm → v ∉ X := by
    intro v hv hvX
    rcases (hmemX v).mp hvX with rfl | rfl | rfl <;> omega
  have hu₀X : u₀ ∉ X := by
    rw [hmemX]; rintro (h | h | h)
    · exact ne_of_depth_ne hT r (by omega) h
    · exact hu₀v₁ h
    · exact ne_of_depth_ne hT r (by omega) h
  have hu₁X : u₁ ∉ X := by
    rw [hmemX]; rintro (h | h | h)
    · exact ne_of_depth_ne hT r (by omega) h
    · exact ne_of_depth_ne hT r (by omega) h
    · exact hu₁2 h
  have hv₃X : v₃ ∉ X := hnotX v₃ (by omega)
  have hv₄X : v₄ ∉ X := hnotX v₄ (by omega)
  have hv₃n : nbrIn T X v₃ = 1 := by
    refine nbrIn_eq_one_of ((hmemX v₂).mpr (Or.inr (Or.inr rfl))) h23 fun x hx h => ?_
    rcases (hmemX x).mp hx with rfl | rfl | rfl
    · exact absurd (hnb0 v₃ h.symm) (ne_of_depth_ne hT r (by omega))
    · rcases hnb1 v₃ h.symm with h' | h' <;> exact absurd h' (ne_of_depth_ne hT r (by omega))
    · rfl
  have hconn : (T.induce (S : Set V)).Connected := by
    refine conn_rooted (hT := hT) (r := r) X (hnotX r (by rw [depth_self]; omega)) ?_
    intro z hz c hzc hcd
    rcases (hmemX z).mp hz with rfl | rfl | rfl
    · have := hmax c; omega
    · rcases hnb1 c hzc with h | h
      · rw [h] at hcd; omega
      · exact (hmemX c).mpr (Or.inl h)
    · rcases hnb2 c hzc with h | h
      · rw [h] at hcd; omega
      · exact (hmemX c).mpr (Or.inr (Or.inl h))
  have hcardX : X.card = 3 := card_three (ne_of_depth_ne hT r (by omega))
    (ne_of_depth_ne hT r (by omega)) (ne_of_depth_ne hT r (by omega))
  have hcardS : S.card + 3 = Fintype.card V := by
    rw [hS, card_compl, hcardX]
    have := card_le_univ X
    omega
  have hS3 : 3 ≤ S.card := by
    have hsub : ({u₀, u₁, v₃} : Finset V) ⊆ S := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rw [hS, mem_compl]
      rcases hv with rfl | rfl | rfl <;> assumption
    have := card_le_card hsub
    rwa [card_three (ne_of_depth_ne hT r (by omega)) (ne_of_depth_ne hT r (by omega))
      (ne_of_depth_ne hT r (by omega))] at this
  have hlift : ∀ D' : Finset (S : Set V), IsTotalDominating (T.induce (S : Set V)) D' →
      ∃ D : Finset V, IsTotalDominating T D ∧ D.card ≤ D'.card + 2 := by
    intro D' hD'
    obtain ⟨h1, h2⟩ := lift_tds S hD' {v₁, v₂} (fun v hv => by
      rcases (hmemX v).mp (by simpa [hS] using hv) with rfl | rfl | rfl
      · exact ⟨v₁, mem_union_right _ (by simp), h01.symm⟩
      · exact ⟨v₂, mem_union_right _ (by simp), h12.symm⟩
      · exact ⟨v₁, mem_union_right _ (by simp), h12⟩)
    have := card_le_two (a := v₁) (b := v₂)
    exact ⟨_, h1, by omega⟩
  have hred := reduce hT IH (S := S) (by omega) hS3 hconn 2 hlift
  -- components: `C = D₂(T) ∖ {v₁, v₂}`
  set C := (degTwo T).filter (fun v => v ≠ v₁ ∧ v ≠ v₂) with hC
  have hmemC : ∀ v, v ∈ C ↔ T.degree v = 2 ∧ v ≠ v₁ ∧ v ≠ v₂ := fun v => by
    simp [hC, mem_degTwo]
  have hv₂C' : v₂ ∉ C := fun h => ((hmemC _).mp h).2.2 rfl
  have hv₁C' : v₁ ∉ insert v₂ C := by
    rw [mem_insert, not_or]
    exact ⟨ne_of_depth_ne hT r (by omega), fun h => ((hmemC _).mp h).2.1 rfl⟩
  have hT2 : degTwo T = insert v₁ (insert v₂ C) := by
    ext v
    rw [mem_degTwo, mem_insert, mem_insert, hmemC]
    constructor
    · intro h
      by_cases h1 : v = v₁
      · exact Or.inl h1
      by_cases h2 : v = v₂
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨h, h1, h2⟩)
    · rintro (rfl | rfl | h)
      · exact hdeg1
      · exact hdeg2
      · exact h.1
  have hκT : kappa T (degTwo T) = kappa T C + 1 := by
    have e1 : kappa T (insert v₂ C) = kappa T C + 1 :=
      kappa_insert_of_isolated hA hv₂C' fun x hx h => by
        rcases hnb2 x h with rfl | rfl
        · have := ((hmemC _).mp hx).1; omega
        · exact ((hmemC _).mp hx).2.1 rfl
    have e2 := kappa_insert hA hv₁C'
    have h1 : nbrIn T (insert v₂ C) v₁ = 1 := by
      refine nbrIn_eq_one_of (mem_insert_self _ _) h12.symm fun x hx h => ?_
      rcases hnb1 x h with rfl | rfl
      · rfl
      · rcases mem_insert.mp hx with h' | h'
        · exact absurd h' (ne_of_depth_ne hT r (by omega))
        · have := ((hmemC _).mp h').1; omega
    rw [h1] at e2
    rw [hT2]
    omega
  have hu₁C : u₁ ∈ C := (hmemC _).mpr ⟨hdegu₁, ne_of_depth_ne hT r (by omega), hu₁2⟩
  have hv₃C : v₃ ∉ C := fun h => by have := ((hmemC _).mp h).1; omega
  have key : ∀ v, v ≠ v₃ → (v ∈ D2in T S ↔ v ∈ C) := by
    intro v hv3
    by_cases hvX : v ∈ X
    · simp only [hS, not_mem_D2in_compl hvX, false_iff, hmemC]
      rcases (hmemX v).mp hvX with rfl | rfl | rfl
      · omega
      · simp
      · simp
    · rw [hS, mem_D2in_compl_of_zero hvX (hgen v hvX hv3), hmemC]
      exact ⟨fun h => ⟨h, fun e => hvX ((hmemX v).mpr (Or.inr (Or.inl e))),
        fun e => hvX ((hmemX v).mpr (Or.inr (Or.inr e)))⟩, fun h => h.1⟩
  have hD3 : T.degree v₃ = 3 → D2in T S = insert v₃ C := by
    intro h3
    ext v
    by_cases hv3 : v = v₃
    · rw [hv3, hS, mem_D2in_compl_of_one hv₃X hv₃n]; simp [h3]
    · rw [key v hv3, mem_insert]; simp [hv3]
  have hκ' : kappa T (D2in T S) ≤ kappa T C := by
    by_cases h3 : T.degree v₃ = 3
    · rw [hD3 h3]; exact kappa_insert_le_of_adj hA hv₃C hu₁C hu₁
    · have : D2in T S = C := by
        ext v
        by_cases hv3 : v = v₃
        · rw [hv3, hS, mem_D2in_compl_of_one hv₃X hv₃n]
          simp only [h3, false_iff]
          exact hv₃C
        · exact key v hv3
      rw [this]
  rw [numCompDegTwo_eq_kappa]
  unfold epsIn at hred
  split_ifs at hred with hexc
  · -- `T'` exceptional: `deg v₃ = 3` and `u₁, v₄ ∈ C`, so `κ(T) = κ(C) + 1 ≥ 3`
    have hκ1 := kappa_D2in_of_path hT hS3 hconn hexc.2
    have hn3 : nbrIn T S v₃ + 1 = T.degree v₃ := by
      have := nbrIn_compl_of_one hv₃n; rwa [← hS] at this
    have h3 : T.degree v₃ = 3 := by have := hexc.2 v₃ (mem_compl.mpr hv₃X); omega
    have hins := kappa_insert hA hv₃C
    rw [← hD3 h3, hκ1] at hins
    have hv₄0 := hgen v₄ hv₄X (ne_of_depth_ne hT r (by omega))
    have hn4 : nbrIn T S v₄ = T.degree v₄ := by rw [hS]; exact nbrIn_compl_of_zero hv₄0
    have hS6 : 6 ≤ S.card := by omega
    have h4 : T.degree v₄ = 2 := by
      have hle := hexc.2 v₄ (mem_compl.mpr hv₄X)
      have hpos := (T.degree_pos_iff_exists_adj v₄).mpr ⟨v₃, h34⟩
      by_contra hne
      have h41 : T.degree v₄ = 1 := by omega
      have hsub := subset_of_closed_sub hconn (X := {u₀, u₁, v₃, v₄}) (mem_insert_self _ _)
        (by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rw [hS, mem_compl]
          rcases hy with rfl | rfl | rfl | rfl <;> assumption)
        (by
          intro y hy z hz hyz
          simp only [mem_insert, mem_singleton] at hy ⊢
          rcases hy with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (hnbu₀ z hyz))
          · rcases hnbu₁ z hyz with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl h
          · rcases eq_or_eq_of_nbrIn_le_two (hexc.2 _ (mem_compl.mpr hv₃X))
              (mem_compl.mpr hu₁X) (mem_compl.mpr hv₄X) (ne_of_depth_ne hT r (by omega))
              hu₁ h34.symm hz hyz with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl (eq_of_adj_of_degree_one h41 hyz h34))))
      have := card_le_card hsub
      have := card_le_four (a := u₀) (b := u₁) (c := v₃) (d := v₄)
      omega
    have hv₄C : v₄ ∈ C := (hmemC _).mpr ⟨h4, ne_of_depth_ne hT r (by omega),
      ne_of_depth_ne hT r (by omega)⟩
    have := two_le_nbrIn hu₁C hv₄C (ne_of_depth_ne hT r (by omega)) hu₁ h34.symm
    omega
  · omega

/-! ### The induction step -/

/-- One step of the induction: Theorem B for `T`, assuming it for all smaller trees. -/
theorem theorem_B_step (hT : T.IsTree) (hn : 2 < Fintype.card V)
    (IH : BoundBelow.{u} (Fintype.card V)) :
    2 * totalDominationNumber T ≤ Fintype.card V + numCompDegTwo T + epsilon T := by
  have : Nonempty V := ⟨Classical.choice (Fintype.card_pos_iff.mp (by omega))⟩
  -- a pair `(r, v₀)` at maximum distance
  obtain ⟨⟨r, v₀⟩, -, hmaxp⟩ := exists_max_image (univ : Finset (V × V))
    (fun p => depth hT p.1 p.2) univ_nonempty
  have hpair : ∀ a b, depth hT a b ≤ depth hT r v₀ := fun a b => hmaxp (a, b) (mem_univ _)
  by_cases hD : depth hT r v₀ ≤ 3
  · exact base_case hT hn hpair hD
  have hD4 : 4 ≤ depth hT r v₀ := by omega
  have hmax : ∀ y, depth hT r y ≤ depth hT r v₀ := fun y => hpair r y
  have hn5 : 5 ≤ Fintype.card V := by have := depth_lt_card hT r v₀; omega
  -- Case 1
  by_cases C1 : ∃ s x x', x ≠ x' ∧ T.degree x = 1 ∧ T.degree x' = 1 ∧ T.Adj s x ∧ T.Adj s x'
  · obtain ⟨s, x, x', h1, h2, h3, h4, h5⟩ := C1
    exact case1 hT IH hn5 h1 h2 h3 h4 h5
  have H1 : OneLeaf T := fun s a b hsa hsb ha hb => by
    by_contra hab
    exact C1 ⟨s, a, b, hab, ha, hb, hsa, hsb⟩
  -- every vertex of maximum depth gives a longest path ending at `r`
  have hdeep : ∀ y, depth hT r y = depth hT r v₀ → (∀ z, depth hT r z ≤ depth hT r y) ∧
      4 ≤ depth hT r y := fun y hy => ⟨fun z => hy ▸ hmax z, hy ▸ hD4⟩
  -- Case 2
  by_cases C2 : ∃ y, depth hT r y = depth hT r v₀ ∧ ∃ u, T.Adj (par hT r (par hT r y)) u ∧
      u ≠ par hT r (par hT r (par hT r y)) ∧ u ≠ par hT r y ∧ T.degree u ≠ 1
  · obtain ⟨y, hy, u, h1, h2, h3, h4⟩ := C2
    exact case2 hT IH (hdeep y hy).1 (hdeep y hy).2 H1 h1 h2 h3 h4
  push Not at C2
  -- Case 3B
  by_cases C3 : ∃ y, depth hT r y = depth hT r v₀ ∧ ∃ w, T.Adj (par hT r (par hT r y)) w ∧
      w ≠ par hT r (par hT r (par hT r y)) ∧ T.degree w = 1
  · obtain ⟨y, hy, w, h1, h2, h3⟩ := C3
    exact case3B hT IH (hdeep y hy).1 (hdeep y hy).2 H1 (C2 y hy) h1 h2 h3
  push Not at C3
  -- Case 3A: `deg v₁ = deg v₂ = 2` for every vertex `v₀` of maximum depth
  have h3A : ∀ y, depth hT r y = depth hT r v₀ →
      T.degree (par hT r y) = 2 ∧ T.degree (par hT r (par hT r y)) = 2 := by
    intro y hy
    have hyr : y ≠ r := ne_root_of_depth_pos (by omega)
    have hd1 : depth hT r (par hT r y) + 1 = depth hT r y := depth_par hyr
    have h1r : par hT r y ≠ r := ne_root_of_depth_pos (by omega)
    have hd2 : depth hT r (par hT r (par hT r y)) + 1 = depth hT r (par hT r y) := depth_par h1r
    have h2r : par hT r (par hT r y) ≠ r := ne_root_of_depth_pos (by omega)
    have hd3 := depth_par (hT := hT) h2r
    have hdeg1 : T.degree (par hT r y) = 2 := by
      obtain ⟨-, -, -, -, h, -⟩ := pendant_P2 (Dm := depth hT r v₀) hmax H1 h1r (by omega) (by
        have := two_le_degree (par_adj (hT := hT) h1r).symm (par_adj (hT := hT) hyr)
          (ne_of_depth_ne hT r (by omega))
        omega)
      exact h
    refine ⟨hdeg1, degree_eq_two_of_nbrs (par_adj (hT := hT) h2r).symm (par_adj (hT := hT) h1r)
      (ne_of_depth_ne hT r (by omega)) fun z hz => ?_⟩
    by_cases hz3 : z = par hT r (par hT r (par hT r y))
    · exact Or.inl hz3
    by_cases hz1 : z = par hT r y
    · exact Or.inr hz1
    exact absurd (C2 y hy z hz hz3 hz1) (C3 y hy z hz hz3)
  obtain ⟨hdeg1, hdeg2⟩ := h3A v₀ rfl
  have hv₀r : v₀ ≠ r := ne_root_of_depth_pos (by omega)
  set v₁ := par hT r v₀ with hv₁
  have hd1 : depth hT r v₁ + 1 = depth hT r v₀ := depth_par hv₀r
  have hv₁r : v₁ ≠ r := ne_root_of_depth_pos (by omega)
  set v₂ := par hT r v₁ with hv₂
  have hd2 : depth hT r v₂ + 1 = depth hT r v₁ := depth_par hv₁r
  have hv₂r : v₂ ≠ r := ne_root_of_depth_pos (by omega)
  set v₃ := par hT r v₂ with hv₃
  have hd3 : depth hT r v₃ + 1 = depth hT r v₂ := depth_par hv₂r
  have hv₃r : v₃ ≠ r := ne_root_of_depth_pos (by omega)
  set v₄ := par hT r v₃ with hv₄
  have hd4 : depth hT r v₄ + 1 = depth hT r v₃ := depth_par hv₃r
  -- Case 3A-i
  by_cases hdeg3 : T.degree v₃ = 2
  · exact case3A_i hT IH hmax hD4 hdeg1 hdeg2 hdeg3
  -- Case 3A-ii: a child `c ≠ v₂` of `v₃`
  have hdeg3' : 3 ≤ T.degree v₃ := by
    have h34 : T.Adj v₄ v₃ := par_adj hv₃r
    have h23 : T.Adj v₃ v₂ := par_adj hv₂r
    have := two_le_degree h34.symm h23 (ne_of_depth_ne hT r (by omega))
    omega
  obtain ⟨c, hc, hc2, hc4⟩ := exists_adj_ne_ne (a := v₂) (b := v₄) hdeg3'
  have hcd : depth hT r c = depth hT r v₃ + 1 := depth_child hv₃r hc hc4
  have hcr : c ≠ r := ne_root_of_depth_pos (by omega)
  have hpc : par hT r c = v₃ := par_of_child hc hcd
  -- (α): `c` is a leaf
  by_cases hc1 : T.degree c = 1
  · exact case3A_alpha hT IH hmax hD4 hdeg1 hdeg2 hdeg3' hc hc2 hc4 hc1
  -- (β): `c` has a grandchild
  by_cases hβ : ∃ c₁ c₀, T.Adj c c₁ ∧ c₁ ≠ v₃ ∧ T.Adj c₁ c₀ ∧ c₀ ≠ c
  · obtain ⟨c₁, c₀, h1, h2, h3, h4⟩ := hβ
    have hc₁d : depth hT r c₁ = depth hT r c + 1 := depth_child hcr h1 (by rw [hpc]; exact h2)
    have hc₁r : c₁ ≠ r := ne_root_of_depth_pos (by omega)
    have hpc₁ : par hT r c₁ = c := par_of_child h1 hc₁d
    have hc₀d : depth hT r c₀ = depth hT r c₁ + 1 := depth_child hc₁r h3 (by rw [hpc₁]; exact h4)
    have hpc₀ : par hT r c₀ = c₁ := par_of_child h3 hc₀d
    obtain ⟨e1, e2⟩ := h3A c₀ (by have := hmax c₀; omega)
    rw [hpc₀] at e1 e2
    rw [hpc₁] at e2
    exact case3A_beta hT IH hmax hD4 hdeg1 hdeg2 hdeg3' hc hc2 hc4 h1 h2 h3 h4 e1 e2
  -- (γ): every child of `c` is a leaf, so `c` is the top of a pendant `P₂`
  push Not at hβ
  have hc2' : 2 ≤ T.degree c := by
    have := (T.degree_pos_iff_exists_adj c).mpr ⟨v₃, hc.symm⟩
    omega
  obtain ⟨u₀, hu₀, hu₀3⟩ := exists_adj_ne (a := v₃) hc2'
  have hleaf : ∀ x, T.Adj c x → x ≠ v₃ → T.degree x = 1 := fun x hx hx3 =>
    degree_eq_one_of_nbrs hx.symm fun z hz => hβ x z hx hx3 hz
  have hdegu₀ := hleaf u₀ hu₀ hu₀3
  have hdegc : T.degree c = 2 := degree_eq_two_of_nbrs hc.symm hu₀ (Ne.symm hu₀3) fun z hz => by
    by_cases hz3 : z = v₃
    · exact Or.inl hz3
    · exact Or.inr (H1 c z u₀ hz hu₀ (hleaf z hz hz3) hdegu₀)
  exact case3A_gamma hT IH hmax hD4 hdeg1 hdeg2 hdeg3' hc hc2 hc4 hu₀ hu₀3 hdegu₀ hdegc

/-- Theorem B for every tree on `n` vertices, by strong induction on `n`. -/
theorem theorem_B_induction_aux (n : ℕ) : ∀ (W : Type u) [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj], Fintype.card W = n → G.IsTree → 2 < n →
      2 * totalDominationNumber G ≤ Fintype.card W + numCompDegTwo G + epsilon G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ G _ hW hG hn
    refine theorem_B_step hG (by omega) fun W' _ _ G' _ hlt hG' hn' => ?_
    exact ih _ (by omega) W' G' rfl hG' hn'

/-- **Theorem B, second proof** (Appendix A, induction along longest paths). For every tree `T`
on `n ≥ 3` vertices, `2 γt(T) ≤ n + c(<D₂(T)>) + ε(T)`. -/
theorem theorem_B_induction (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    2 * totalDominationNumber T ≤ Fintype.card V + numCompDegTwo T + epsilon T :=
  theorem_B_induction_aux _ V T rfl hT hn

/-- `theorem_B_induction` has exactly the statement of `theorem_B`. -/
example : type_of% @theorem_B_induction.{u} = type_of% @theorem_B.{u} := rfl

end Graffiti343
