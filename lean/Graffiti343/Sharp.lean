import Graffiti343.CorollaryC
import Graffiti343.Complement
import Graffiti343.PathLower

/-!
# Paths, the exception in Theorem B, and Proposition `prop:sharp`

"`T` is a path" is encoded as in `TheoremB.lean`: `∀ v, T.degree v ≤ 2`, which for a tree on
`n ≥ 2` vertices is equivalent to `T ≃g pathGraph n` (`forall_degree_le_two_iff_iso_pathGraph`).

* Path facts. For a tree `T` on `n ≥ 3` vertices with every degree `≤ 2`: `c(<D₂>) = 1`
  (`numCompDegTwo_eq_one_of_path`), `T` has exactly two leaves (`card_leaves_of_path`),
  `n ≤ 2 γt` (`card_le_two_mul_totalDominationNumber_of_path`), `n + 2 ≤ 2 γt` when
  `n ≡ 2 (mod 4)` (`add_two_le_two_mul_totalDominationNumber_of_path`), and the exact value
  `γt = ⌊n/2⌋ + [n ≡ 2 (mod 4)] + [n odd]` (`totalDominationNumber_of_path`).
  The lower bound for `n ≡ 2 (mod 4)` is transferred from `exceptional_path_lower` (stated for
  `pathGraph`) through the isomorphism, using `totalDominationNumber_congr`.
* Necessity of the exception in Theorem B (`two_mul_totalDominationNumber_of_exceptional`).
* Proposition `prop:sharp` (a)–(d) (`sharp_a`, `sharp_b`, `sharp_c`, `sharp_d`), for arbitrary
  path trees; `pathGraph` instances follow (`sharp_a_pathGraph`, …).
-/

namespace Graffiti343

open Finset SimpleGraph

/-! ### Invariance of `γt` under graph isomorphism -/

theorem IsTotalDominating.map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {D : Finset V} (hD : IsTotalDominating G D) :
    IsTotalDominating H (D.map e.toEquiv.toEmbedding) := by
  intro w
  obtain ⟨x, hx, hadj⟩ := hD (e.symm w)
  refine ⟨e x, mem_map_of_mem _ hx, ?_⟩
  have := e.map_adj_iff.mpr hadj
  rwa [RelIso.apply_symm_apply] at this

/-- `γt` is invariant under graph isomorphism. -/
theorem totalDominationNumber_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : totalDominationNumber G = totalDominationNumber H := by
  unfold totalDominationNumber
  congr 1
  ext k
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact ⟨_, hD.map_iso e, card_map _⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨_, hD.map_iso e.symm, card_map _⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

set_option linter.unusedSectionVars false

/-! ### Trees of maximum degree two, rooted at a leaf -/

section LeafRoot

variable (hT : T.IsTree) {r : V} (hr : T.degree r = 1) (hdeg : ∀ v, T.degree v ≤ 2)
include hT hr hdeg

/-- A non-root vertex that is not at the last depth has degree two. -/
theorem degree_eq_two_of_interior {y : V} (hy : y ≠ r)
    (hd : depth hT r y + 1 < Fintype.card V) : T.degree y = 2 := by
  obtain ⟨a, hay, hda, -⟩ := exists_parent hT r hy
  obtain ⟨b, hyb, hdb⟩ := exists_child hT hr hdeg hd
  have hab : a ≠ b := by rintro rfl; omega
  have hsub : ({a, b} : Finset V) ⊆ T.neighborFinset y := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [mem_neighborFinset, hay.symm, hyb]
  have hc := card_le_card hsub
  rw [card_pair hab, card_neighborFinset_eq_degree] at hc
  have := hdeg y
  omega

/-- A vertex at the last depth `n - 1` has degree one. -/
theorem degree_eq_one_of_depth_last {z : V} (hz : depth hT r z + 1 = Fintype.card V) :
    T.degree z = 1 := by
  by_cases hzr : z = r
  · rw [hzr]; exact hr
  obtain ⟨a, haz, -, hchild⟩ := exists_parent hT r hzr
  exact degree_eq_one_iff_existsUnique_adj.mpr ⟨a, haz.symm, fun b hb => by
    by_contra hba
    have := hchild b hb hba
    have := depth_lt_card hT r b
    omega⟩

/-- The leaves are the root and the vertex at depth `n - 1`. -/
theorem degree_eq_one_iff_depth (y : V) :
    T.degree y = 1 ↔ y = r ∨ depth hT r y + 1 = Fintype.card V := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have := depth_lt_card hT r y
    have := degree_eq_two_of_interior hT hr hdeg hne.1 (by omega)
    omega
  · rintro (rfl | h)
    · exact hr
    · exact degree_eq_one_of_depth_last hT hr hdeg h

/-- `<D₂>` is connected and nonempty, so it has one component. -/
theorem numCompDegTwo_eq_one_of_leafRoot (hn : 2 < Fintype.card V) : numCompDegTwo T = 1 := by
  obtain ⟨c, hc⟩ := exists_depth_eq hT hr hdeg (d := 1) (by omega)
  have hcr : c ≠ r := by rintro rfl; rw [depth_self] at hc; omega
  have hcD : c ∈ degTwo T :=
    mem_degTwo.mpr (degree_eq_two_of_interior hT hr hdeg hcr (by omega))
  have reach : ∀ d, ∀ x (hx : x ∈ degTwo T), depth hT r x = d →
      (T.induce (degTwo T : Set V)).Reachable ⟨x, hx⟩ ⟨c, hcD⟩ := by
    intro d
    induction d with
    | zero =>
      intro x hx h0
      rw [eq_of_depth_eq_zero hT r h0, mem_degTwo, hr] at hx
      omega
    | succ d ih =>
      intro x hx hd
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · have : x = c := depth_injective hT hr hdeg (by omega)
        subst this
        rfl
      · have hxr : x ≠ r := by rintro rfl; rw [depth_self] at hd; omega
        obtain ⟨a, hax, hda, -⟩ := exists_parent hT r hxr
        have har : a ≠ r := by rintro rfl; rw [depth_self] at hda; omega
        have haD : a ∈ degTwo T := mem_degTwo.mpr (degree_eq_two_of_interior hT hr hdeg har
          (by have := depth_lt_card hT r x; omega))
        have hadj : (T.induce (degTwo T : Set V)).Adj ⟨x, hx⟩ ⟨a, haD⟩ := hax.symm
        exact hadj.reachable.trans (ih a haD (by omega))
  unfold numCompDegTwo
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun C₁ C₂ => ?_⟩, ⟨(T.induce (degTwo T : Set V)).connectedComponentMk ⟨c, hcD⟩⟩⟩
  induction C₁ using ConnectedComponent.ind with | h u =>
  induction C₂ using ConnectedComponent.ind with | h v =>
  exact ConnectedComponent.sound ((reach _ u.1 u.2 rfl).trans (reach _ v.1 v.2 rfl).symm)

/-- Exactly two leaves. -/
theorem card_leaves_of_leafRoot (hn : 1 < Fintype.card V) :
    (univ.filter fun v => T.degree v = 1).card = 2 := by
  obtain ⟨z, hz⟩ := exists_depth_eq hT hr hdeg (d := Fintype.card V - 1) (by omega)
  have hzr : z ≠ r := by rintro rfl; rw [depth_self] at hz; omega
  have he : univ.filter (fun v => T.degree v = 1) = {r, z} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      degree_eq_one_iff_depth hT hr hdeg y]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (depth_injective hT hr hdeg (by omega))
    · rintro (h | rfl)
      · exact Or.inl h
      · exact Or.inr (by omega)
  rw [he, card_pair hzr.symm]

end LeafRoot

/-! ### Path trees -/

section Path

variable (hT : T.IsTree) (hn : 2 < Fintype.card V) (hdeg : ∀ v, T.degree v ≤ 2)
include hT hn hdeg

/-- **Path fact.** A path tree on `n ≥ 3` vertices has `c(<D₂>) = 1`. -/
theorem numCompDegTwo_eq_one_of_path : numCompDegTwo T = 1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
  exact numCompDegTwo_eq_one_of_leafRoot hT hr hdeg hn

/-- A path tree on `n ≥ 3` vertices has exactly two leaves. -/
theorem card_leaves_of_path : (univ.filter fun v => T.degree v = 1).card = 2 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
  exact card_leaves_of_leafRoot hT hr hdeg (by omega)

/-- `n ≤ 2 γt` for a path tree (`card_le_twice_totalDominationNumber`). -/
theorem card_le_two_mul_totalDominationNumber_of_path :
    Fintype.card V ≤ 2 * totalDominationNumber T :=
  card_le_twice_totalDominationNumber T
    (fun v => (T.degree_pos_iff_exists_adj v).mp (degree_pos hT.connected (by omega) v)) hdeg

/-- `n + 2 ≤ 2 γt` for a path tree with `n ≡ 2 (mod 4)`: `exceptional_path_lower`, transferred
along `T ≃g pathGraph n`. -/
theorem add_two_le_two_mul_totalDominationNumber_of_path (h4 : Fintype.card V % 4 = 2) :
    Fintype.card V + 2 ≤ 2 * totalDominationNumber T := by
  obtain ⟨e⟩ := (forall_degree_le_two_iff_iso_pathGraph hT (by omega)).mp hdeg
  rw [totalDominationNumber_congr e]
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = 4 * k + 2 := ⟨Fintype.card V / 4, by omega⟩
  rw [hk]
  have := exceptional_path_lower k
  omega

/-- **Exact value, doubled.** For a path tree on `n ≥ 3` vertices,
`2 γt = n + [n odd] + 2 [n ≡ 2 (mod 4)]`. -/
theorem two_mul_totalDominationNumber_of_path :
    2 * totalDominationNumber T = Fintype.card V + (if Fintype.card V % 2 = 1 then 1 else 0) +
      (if Fintype.card V % 4 = 2 then 2 else 0) := by
  obtain ⟨h2, h1⟩ := two_mul_totalDominationNumber_le_path hT hn hdeg
  have hl := card_le_two_mul_totalDominationNumber_of_path hT hn hdeg
  by_cases h4 : Fintype.card V % 4 = 2
  · have := add_two_le_two_mul_totalDominationNumber_of_path hT hn hdeg h4
    rw [ite_eq_right (by omega), ite_eq_left h4]
    omega
  · have := h1 h4
    rw [ite_eq_right h4]
    by_cases h0 : Fintype.card V % 4 = 0
    · have := two_mul_totalDominationNumber_le_of_path hT hn hdeg h0
      rw [ite_eq_right (by omega)]
      omega
    · rw [ite_eq_left (by omega)]
      omega

/-- **Exact value.** For a path tree on `n ≥ 3` vertices,
`γt = ⌊n/2⌋ + [n ≡ 2 (mod 4)] + [n odd]`. -/
theorem totalDominationNumber_of_path :
    totalDominationNumber T = Fintype.card V / 2 + (if Fintype.card V % 4 = 2 then 1 else 0) +
      (if Fintype.card V % 2 = 1 then 1 else 0) := by
  have h := two_mul_totalDominationNumber_of_path hT hn hdeg
  split_ifs at h ⊢ <;> omega

/-- The same, in the form `2 γt = n + 1 + [n ≡ 2 (mod 4)]` for `n` odd or `n ≡ 2 (mod 4)`. -/
theorem two_mul_totalDominationNumber_of_path_of_odd_or_two
    (h : Fintype.card V % 2 = 1 ∨ Fintype.card V % 4 = 2) :
    2 * totalDominationNumber T =
      Fintype.card V + 1 + (if Fintype.card V % 4 = 2 then 1 else 0) := by
  have h' := two_mul_totalDominationNumber_of_path hT hn hdeg
  split_ifs at h' ⊢ <;> omega

/-- The same, for `n ≡ 0 (mod 4)`: `2 γt = n`. -/
theorem two_mul_totalDominationNumber_of_path_of_zero (h : Fintype.card V % 4 = 0) :
    2 * totalDominationNumber T = Fintype.card V := by
  have h' := two_mul_totalDominationNumber_of_path hT hn hdeg
  split_ifs at h' <;> omega

/-- `A(T̄)` for a path tree: `⌊n/2⌋`, plus one exactly for `n ∈ {3, 5}`. -/
theorem annihilationNumber_compl_of_path :
    annihilationNumber Tᶜ = Fintype.card V / 2 +
      (if Fintype.card V % 2 = 1 ∧ Fintype.card V ≤ 5 then 1 else 0) := by
  rw [annihilationNumber_compl_tree T hT hn, card_leaves_of_path hT hn hdeg]
  split_ifs <;> omega

/-- **Necessity of the exception in Theorem B.** For a path tree with `n ≡ 2 (mod 4)`,
`2 γt = n + c(<D₂>) + 1`, so `2 γt ≤ n + c(<D₂>)` fails. -/
theorem two_mul_totalDominationNumber_of_exceptional (h4 : Fintype.card V % 4 = 2) :
    2 * totalDominationNumber T = Fintype.card V + numCompDegTwo T + 1 := by
  have h := two_mul_totalDominationNumber_of_path hT hn hdeg
  rw [numCompDegTwo_eq_one_of_path hT hn hdeg, ite_eq_right (by omega), ite_eq_left h4] at *
  omega

/-- The same, as equality in Theorem B: `2 γt = n + c(<D₂>) + ε(T)` with `ε(T) = 1`. -/
theorem theorem_B_eq_of_exceptional (h4 : Fintype.card V % 4 = 2) :
    epsilon T = 1 ∧
      2 * totalDominationNumber T = Fintype.card V + numCompDegTwo T + epsilon T :=
  have he : epsilon T = 1 := ite_eq_left ⟨h4, hdeg⟩
  ⟨he, by rw [he]; exact two_mul_totalDominationNumber_of_exceptional hT hn hdeg h4⟩

end Path

/-! ### Proposition `prop:sharp` -/

/-- **Prop. `prop:sharp`(a).** A path tree on `n = 4k + 2` vertices, `k ≥ 1`, attains equality in
Conjecture 343, `γt = 2k + 2 = A(T̄) + ⌈c(<D₂>)/2⌉`, and attains `2 γt = n + c(<D₂>) + 1` in
Theorem B. -/
theorem sharp_a (hT : T.IsTree) (hdeg : ∀ v, T.degree v ≤ 2) {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card V = 4 * k + 2) :
    totalDominationNumber T = 2 * k + 2 ∧
      annihilationNumber Tᶜ + ⌈((numCompDegTwo T : ℕ) : ℚ) / 2⌉₊ = 2 * k + 2 ∧
      2 * totalDominationNumber T = Fintype.card V + numCompDegTwo T + 1 := by
  have hn : 2 < Fintype.card V := by omega
  have hγ := totalDominationNumber_of_path hT hn hdeg
  have hA := annihilationNumber_compl_of_path hT hn hdeg
  have hB := two_mul_totalDominationNumber_of_exceptional hT hn hdeg (by omega)
  rw [natCeil_half, numCompDegTwo_eq_one_of_path hT hn hdeg]
  rw [numCompDegTwo_eq_one_of_path hT hn hdeg] at hB
  split_ifs at hγ hA <;> omega

/-- **Prop. `prop:sharp`(b).** A path tree on `n = 2m + 1` vertices, `m ≥ 3`, attains equality in
Conjecture 343: `γt = m + 1 = A(T̄) + ⌈c(<D₂>)/2⌉`. -/
theorem sharp_b (hT : T.IsTree) (hdeg : ∀ v, T.degree v ≤ 2) {m : ℕ} (hm : 3 ≤ m)
    (hcard : Fintype.card V = 2 * m + 1) :
    totalDominationNumber T = m + 1 ∧
      annihilationNumber Tᶜ + ⌈((numCompDegTwo T : ℕ) : ℚ) / 2⌉₊ = m + 1 := by
  have hn : 2 < Fintype.card V := by omega
  have hγ := totalDominationNumber_of_path hT hn hdeg
  have hA := annihilationNumber_compl_of_path hT hn hdeg
  rw [natCeil_half, numCompDegTwo_eq_one_of_path hT hn hdeg]
  split_ifs at hγ hA <;> omega

/-- **Prop. `prop:sharp`(c).** The ceiling cannot be replaced by the floor: a path tree on `6`
vertices has `γt = 4 > 3 = A(T̄) + ⌊c(<D₂>)/2⌋`. -/
theorem sharp_c (hT : T.IsTree) (hdeg : ∀ v, T.degree v ≤ 2) (hcard : Fintype.card V = 6) :
    totalDominationNumber T = 4 ∧
      annihilationNumber Tᶜ + ⌊((numCompDegTwo T : ℕ) : ℚ) / 2⌋₊ = 3 ∧
      annihilationNumber Tᶜ + ⌊((numCompDegTwo T : ℕ) : ℚ) / 2⌋₊ < totalDominationNumber T := by
  have hn : 2 < Fintype.card V := by omega
  have hγ := totalDominationNumber_of_path hT hn hdeg
  have hA := annihilationNumber_compl_of_path hT hn hdeg
  have hfl : ⌊((numCompDegTwo T : ℕ) : ℚ) / 2⌋₊ = 0 := by
    rw [numCompDegTwo_eq_one_of_path hT hn hdeg, Nat.floor_eq_zero]
    norm_num
  rw [hfl]
  split_ifs at hγ hA <;> omega

/-- **Prop. `prop:sharp`(d)**, without the hypothesis `D₂ ≠ ∅` (not needed). Let `n` be even and
`T` not a path on `n ≡ 2 (mod 4)` vertices. Then `γt = A(T̄) + ⌈c(<D₂>)/2⌉ ↔ 2 γt = n + c(<D₂>)`. -/
theorem sharp_d' (hT : T.IsTree) (hn : 2 < Fintype.card V) (heven : Fintype.card V % 2 = 0)
    (hne : ¬ (Fintype.card V % 4 = 2 ∧ ∀ v, T.degree v ≤ 2)) :
    totalDominationNumber T = annihilationNumber Tᶜ + ⌈((numCompDegTwo T : ℕ) : ℚ) / 2⌉₊ ↔
      2 * totalDominationNumber T = Fintype.card V + numCompDegTwo T := by
  have hB := theorem_B_of_not_exceptional hT hn hne
  have hA := annihilationNumber_compl_tree T hT hn
  rw [ite_eq_right (by omega)] at hA
  rw [natCeil_half, hA]
  omega

/-- **Prop. `prop:sharp`(d)**, as stated in the paper (with `D₂ ≠ ∅`). -/
theorem sharp_d (hT : T.IsTree) (hn : 2 < Fintype.card V) (heven : Fintype.card V % 2 = 0)
    (hne : ¬ (Fintype.card V % 4 = 2 ∧ ∀ v, T.degree v ≤ 2)) (_hD2 : (degTwo T).Nonempty) :
    totalDominationNumber T = annihilationNumber Tᶜ + ⌈((numCompDegTwo T : ℕ) : ℚ) / 2⌉₊ ↔
      2 * totalDominationNumber T = Fintype.card V + numCompDegTwo T :=
  sharp_d' hT hn heven hne

/-! ### Instances for `pathGraph` -/

theorem sharp_a_pathGraph {k : ℕ} (hk : 1 ≤ k) :
    totalDominationNumber (pathGraph (4 * k + 2)) = 2 * k + 2 ∧
      annihilationNumber (pathGraph (4 * k + 2))ᶜ +
        ⌈((numCompDegTwo (pathGraph (4 * k + 2)) : ℕ) : ℚ) / 2⌉₊ = 2 * k + 2 ∧
      2 * totalDominationNumber (pathGraph (4 * k + 2)) =
        (4 * k + 2) + numCompDegTwo (pathGraph (4 * k + 2)) + 1 := by
  have h := sharp_a (isTree_pathGraph.mpr (by omega)) (pathGraph_degree_le_two _) hk
    (Fintype.card_fin _)
  rwa [Fintype.card_fin] at h

theorem sharp_b_pathGraph {m : ℕ} (hm : 3 ≤ m) :
    totalDominationNumber (pathGraph (2 * m + 1)) = m + 1 ∧
      annihilationNumber (pathGraph (2 * m + 1))ᶜ +
        ⌈((numCompDegTwo (pathGraph (2 * m + 1)) : ℕ) : ℚ) / 2⌉₊ = m + 1 :=
  sharp_b (isTree_pathGraph.mpr (by omega)) (pathGraph_degree_le_two _) hm (Fintype.card_fin _)

theorem sharp_c_pathGraph :
    totalDominationNumber (pathGraph 6) = 4 ∧
      annihilationNumber (pathGraph 6)ᶜ + ⌊((numCompDegTwo (pathGraph 6) : ℕ) : ℚ) / 2⌋₊ = 3 ∧
      annihilationNumber (pathGraph 6)ᶜ + ⌊((numCompDegTwo (pathGraph 6) : ℕ) : ℚ) / 2⌋₊ <
        totalDominationNumber (pathGraph 6) :=
  sharp_c (isTree_pathGraph.mpr (by omega)) (pathGraph_degree_le_two _) (Fintype.card_fin _)

/-- The exact value of `γt(Pₙ)` for `n ≥ 3`. -/
theorem totalDominationNumber_pathGraph {n : ℕ} (hn : 2 < n) :
    totalDominationNumber (pathGraph n) =
      n / 2 + (if n % 4 = 2 then 1 else 0) + (if n % 2 = 1 then 1 else 0) := by
  have h := totalDominationNumber_of_path (isTree_pathGraph.mpr (by omega))
    (by rwa [Fintype.card_fin]) (pathGraph_degree_le_two n)
  rwa [Fintype.card_fin] at h

/-- `c(<D₂(Pₙ)>) = 1` for `n ≥ 3`. -/
theorem numCompDegTwo_pathGraph {n : ℕ} (hn : 2 < n) : numCompDegTwo (pathGraph n) = 1 :=
  numCompDegTwo_eq_one_of_path (isTree_pathGraph.mpr (by omega)) (by rwa [Fintype.card_fin])
    (pathGraph_degree_le_two n)

end Graffiti343
