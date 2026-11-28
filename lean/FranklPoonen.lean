/-
Poonen's characterisation of FC-families (B. Poonen, "Union-closed families", J. Combin. Theory
Ser. A 59 (1992) 253–268), in the form of Bruhn–Schaudt, "The journey of the union-closed sets
conjecture", Theorem 16.

* `FCFamily X 𝔅` : every union-closed family `F` that contains the members of `𝔅` (on any ground
  type `γ : Type` into which `α` embeds injectively) has an element of `X` lying in at least half
  of the members of `F`.
* `poonen` : for `𝔅 ⊆ 2^X`, `FCFamily X 𝔅 ↔ ∃ c, Certified X 𝔅 c` (the certificate of
  `FranklLocal`: `c ≥ 0` on `X`, `c(X) > 0`, and `∑_{G ∈ 𝒢} (2 c(G) - c(X)) ≥ 0` for every
  union-closed `𝒢 ⊆ 2^X` closed under union with the members of `𝔅`).  The certificate can be
  taken rational (`poonen_rat`).
  ⇐: transport the certificate along the embedding and apply `exists_of_certified` with `ω ≡ 1`.
  ⇒: Ville's theorem (`LPF.ville_finset` over `ℚ`) gives, if no certificate exists, nonnegative
  integers `n_𝒢` with `∑_𝒢 n_𝒢 (2|𝒢_x| - |𝒢|) < 0` for every `x ∈ X`.  Poonen's construction then
  glues `m · n_𝒢` tagged copies of each `𝒢` (tags `I ∖ {j}` on fresh points `I`), the union
  closure of `𝔅` (tag `∅`) and `2^X` (tag `I`) into one union-closed family on `α ⊕ ι` in which no
  element of `X` is abundant.
* `poonen_theorem` : the Bruhn–Schaudt form, with universe `X = ⋃ ℒ`, `∑ c_i = 1`, the condition
  `𝒦 = ℒ ⊎ 𝒦` and the inequality `∑_i c_i |𝒦_i| ≥ |𝒦|/2`, under the hypothesis `∅ ∈ ℒ`.
* `poonen_eq_form_needs_empty` : without `∅ ∈ ℒ` the "=" form is false: `ℒ = {{0,1,2}}` satisfies
  the weight condition with `𝒦 = ℒ ⊎ 𝒦` but is not an FC-family.
* `weighted_of_fcFamily` : weighted FUNC holds (with an element of `X`) for every union-closed
  family containing an FC-family (paper, Section 7).

Nothing here proves Frankl's conjecture.
-/
import FranklLocal

open Finset

namespace FranklPoonen

open FranklA

variable {α : Type} [DecidableEq α]

/-- `𝔅` is an FC-family relative to `X`: every union-closed family containing the members of `𝔅`,
on any ground type into which `α` embeds, has an element of `X` in at least half of its
members. -/
def FCFamily (X : Finset α) (𝔅 : Finset (Finset α)) : Prop :=
  ∀ (γ : Type) [DecidableEq γ] (e : α → γ), Function.Injective e →
    ∀ F : Finset (Finset γ), UnionClosed F → (∀ B ∈ 𝔅, B.image e ∈ F) →
      ∃ x ∈ X, F.card ≤ 2 * (F.filter (fun A => e x ∈ A)).card

/-! ### Imbalance -/

/-- `imb 𝒢 z = ∑_{A ∈ 𝒢} (±1) = 2 |𝒢_z| - |𝒢|`. -/
def imb {β : Type} [DecidableEq β] (𝒢 : Finset (Finset β)) (z : β) : ℤ :=
  ∑ A ∈ 𝒢, if z ∈ A then 1 else -1

theorem imb_eq {β : Type} [DecidableEq β] (𝒢 : Finset (Finset β)) (z : β) :
    imb 𝒢 z = 2 * ((𝒢.filter (fun A => z ∈ A)).card : ℤ) - 𝒢.card := by
  have h := card_filter_add_card_filter_not (s := 𝒢) (fun A => z ∈ A)
  unfold imb
  rw [sum_ite, sum_const, sum_const]
  simp only [nsmul_eq_mul, mul_one, mul_neg]
  have h' : ((𝒢.filter (fun A => z ∈ A)).card : ℤ) + ((𝒢.filter (fun A => ¬ z ∈ A)).card : ℤ)
      = 𝒢.card := by exact_mod_cast h
  linarith

theorem imb_le {β : Type} [DecidableEq β] (𝒢 : Finset (Finset β)) (z : β) :
    imb 𝒢 z ≤ 𝒢.card := by
  rw [imb_eq]
  have : (𝒢.filter (fun A => z ∈ A)).card ≤ 𝒢.card := card_filter_le _ _
  have : ((𝒢.filter (fun A => z ∈ A)).card : ℤ) ≤ 𝒢.card := by exact_mod_cast this
  linarith

theorem le_iff_imb {β : Type} [DecidableEq β] (𝒢 : Finset (Finset β)) (z : β) :
    𝒢.card ≤ 2 * (𝒢.filter (fun A => z ∈ A)).card ↔ 0 ≤ imb 𝒢 z := by
  rw [imb_eq]
  constructor
  · intro h
    have : (𝒢.card : ℤ) ≤ 2 * ((𝒢.filter (fun A => z ∈ A)).card : ℤ) := by exact_mod_cast h
    linarith
  · intro h
    have : (𝒢.card : ℤ) ≤ 2 * ((𝒢.filter (fun A => z ∈ A)).card : ℤ) := by linarith
    exact_mod_cast this

/-- For `G ⊆ X`: `∑_{x ∈ X} (±1) c_x = 2 c(G) - c(X)`. -/
theorem sum_sign (X G : Finset α) (hG : G ⊆ X) (c : α → ℝ) :
    ∑ x ∈ X, (((if x ∈ G then 1 else -1 : ℤ)) : ℝ) * c x = 2 * ∑ x ∈ G, c x - ∑ x ∈ X, c x := by
  have : ∀ x ∈ X, (((if x ∈ G then 1 else -1 : ℤ)) : ℝ) * c x =
      2 * (if x ∈ G then c x else 0) - c x := by
    intro x _
    split_ifs <;> push_cast <;> ring
  rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.2 hG]

/-- For `𝒢 ⊆ 2^X`: `∑_{G ∈ 𝒢} (2 c(G) - c(X)) = ∑_{x ∈ X} imb 𝒢 x · c_x`. -/
theorem sum_share_eq (X : Finset α) (𝒢 : Finset (Finset α)) (h𝒢 : 𝒢 ⊆ X.powerset) (c : α → ℝ) :
    ∑ G ∈ 𝒢, (2 * ∑ x ∈ G, c x - ∑ x ∈ X, c x) = ∑ x ∈ X, (imb 𝒢 x : ℝ) * c x := by
  unfold imb
  push_cast
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun G hG => ?_
  rw [← sum_sign X G (mem_powerset.1 (h𝒢 hG)) c]
  push_cast
  rfl

/-! ### Transport of a certificate along an injective map -/

theorem certified_map {γ : Type} [DecidableEq γ] (e : α → γ) (he : Function.Injective e)
    {X : Finset α} {𝔅 : Finset (Finset α)} {c : α → ℝ} (hc : Certified X 𝔅 c) :
    Certified (X.image e) (𝔅.image (image e))
      (fun y => ∑ x ∈ X.filter (fun x => e x = y), c x) := by
  set c' : γ → ℝ := fun y => ∑ x ∈ X.filter (fun x => e x = y), c x
  have hce : ∀ a ∈ X, c' (e a) = c a := by
    intro a ha
    simp only [c', he.eq_iff]
    rw [filter_eq' X a]
    simp [ha]
  have hsum : ∀ A ⊆ X, ∑ y ∈ A.image e, c' y = ∑ x ∈ A, c x := by
    intro A hA
    rw [sum_image fun x _ y _ h => he h]
    exact sum_congr rfl fun a ha => hce a (hA ha)
  obtain ⟨hc0, hcpos, h𝔅X, hcrit⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
    rw [hce a ha]
    exact hc0 a ha
  · rw [hsum X Subset.rfl]
    exact hcpos
  · intro B' hB'
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
    exact image_subset_image (h𝔅X B hB)
  · intro 𝒢' h𝒢' hUC' hcl'
    let pre : Finset γ → Finset α := fun G' => X.filter (fun x => e x ∈ G')
    have hpre : ∀ G' ∈ 𝒢', (pre G').image e = G' := by
      intro G' hG'
      have hsub := mem_powerset.1 (h𝒢' hG')
      ext y
      simp only [pre, mem_image, mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩
        exact hx
      · intro hy
        obtain ⟨x, hx, rfl⟩ := mem_image.1 (hsub hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    have hpreinj : Set.InjOn pre (𝒢' : Set (Finset γ)) := fun G₁ h₁ G₂ h₂ h => by
      rw [← hpre G₁ h₁, ← hpre G₂ h₂, h]
    have key := hcrit (𝒢'.image pre) (fun G hG => by
        obtain ⟨G', _, rfl⟩ := mem_image.1 hG
        exact mem_powerset.2 (filter_subset _ _))
      (by
        intro G₁ h₁ G₂ h₂
        obtain ⟨G₁', h₁', rfl⟩ := mem_image.1 h₁
        obtain ⟨G₂', h₂', rfl⟩ := mem_image.1 h₂
        refine mem_image.2 ⟨G₁' ∪ G₂', hUC' G₁' h₁' G₂' h₂', ?_⟩
        ext x
        simp only [pre, mem_union, mem_filter]
        tauto)
      (by
        intro G hG B hB
        obtain ⟨G', hG', rfl⟩ := mem_image.1 hG
        refine mem_image.2 ⟨G' ∪ B.image e, hcl' G' hG' _ (mem_image_of_mem _ hB), ?_⟩
        ext x
        simp only [pre, mem_union, mem_filter, he.mem_finset_image]
        have := @h𝔅X B hB x
        tauto)
    rw [sum_image fun G₁ h₁ G₂ h₂ h => hpreinj h₁ h₂ h] at key
    rw [hsum X Subset.rfl]
    refine le_of_le_of_eq key (sum_congr rfl fun G' hG' => ?_)
    rw [← hpre G' hG', hsum _ (filter_subset _ _), hpre G' hG']

/-! ### The easy direction -/

theorem fcFamily_of_certified {X : Finset α} {𝔅 : Finset (Finset α)} {c : α → ℝ}
    (hc : Certified X 𝔅 c) : FCFamily X 𝔅 := by
  intro γ _ e he F hUC h𝔅
  have hc' := certified_map e he hc
  obtain ⟨y, hy, h⟩ := exists_of_certified hc' F hUC
    (fun B' hB' => by obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'; exact h𝔅 B hB)
    (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ _ _ _ => le_rfl)
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  refine ⟨x, hx, ?_⟩
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-! ### Poonen's construction -/

section Construction

/-- The index type of the tags. -/
abbrev Tag (α : Type) := Σ _ : Finset (Finset α), ℕ

/-- The union closure of `𝔅` (with `∅`, the union of the empty subfamily). -/
def unionClosure (𝔅 : Finset (Finset α)) : Finset (Finset α) := 𝔅.powerset.image (fun S => S.sup id)

theorem union_sup_mem {𝒢 𝔅 : Finset (Finset α)}
    (hcl : ∀ A ∈ 𝒢, ∀ B ∈ 𝔅, A ∪ B ∈ 𝒢) (S : Finset (Finset α)) (hS : S ⊆ 𝔅) :
    ∀ G ∈ 𝒢, G ∪ S.sup id ∈ 𝒢 := by
  induction S using Finset.induction_on with
  | empty => intro G hG; simpa using hG
  | insert b S hb ih =>
    intro G hG
    have hbB : b ∈ 𝔅 := hS (mem_insert_self b S)
    have h1 := ih ((subset_insert b S).trans hS) G hG
    rw [sup_insert, id]
    have := hcl _ h1 b hbB
    have e : G ∪ (b ⊔ S.sup id) = G ∪ S.sup id ∪ b := by
      rw [sup_eq_union, union_comm b, union_assoc]
    rw [e]
    exact this

variable (X : Finset α) (𝔅 : Finset (Finset α)) (I : Finset (Tag α))

/-- Poonen's family: the union closure of `𝔅` with tag `∅`, the copy `j` of `j.1` with tag
`I ∖ {j}` for every `j ∈ I`, and `2^X` with tag `I`. -/
def poonenFamily : Finset (Finset (α ⊕ Tag α)) :=
  ((unionClosure 𝔅).image (fun B => B.disjSum (∅ : Finset (Tag α))) ∪
    I.biUnion (fun j => j.1.image (fun G => G.disjSum (I.erase j)))) ∪
    X.powerset.image (fun A => A.disjSum I)

variable {X 𝔅 I}

theorem disjSum_union' (s s' : Finset α) (t t' : Finset (Tag α)) :
    s.disjSum t ∪ s'.disjSum t' = (s ∪ s').disjSum (t ∪ t') := by
  ext z
  cases z <;> simp

theorem erase_union_erase {j j' : Tag α} (hne : j ≠ j') :
    I.erase j ∪ I.erase j' = I := by
  ext k
  simp only [mem_union, mem_erase]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · intro hk
    by_cases hkj : k = j
    · exact Or.inr ⟨hkj ▸ hne, hk⟩
    · exact Or.inl ⟨hkj, hk⟩

/-- The admissible families: union-closed `𝒢 ⊆ 2^X` closed under union with `𝔅`. -/
def admissible (X : Finset α) (𝔅 : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  X.powerset.powerset.filter (fun 𝒢 =>
    (∀ A ∈ 𝒢, ∀ A' ∈ 𝒢, A ∪ A' ∈ 𝒢) ∧ ∀ A ∈ 𝒢, ∀ B ∈ 𝔅, A ∪ B ∈ 𝒢)

theorem poonenFamily_unionClosed (h𝔅X : ∀ B ∈ 𝔅, B ⊆ X)
    (hI : ∀ j ∈ I, j.1 ∈ admissible X 𝔅) : UnionClosed (poonenFamily X 𝔅 I) := by
  have hbotX : ∀ B ∈ unionClosure 𝔅, B ⊆ X := by
    intro B hB
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hB
    exact Finset.sup_le fun b hb => h𝔅X b (mem_powerset.1 hS hb)
  have hbotUC : ∀ B ∈ unionClosure 𝔅, ∀ B' ∈ unionClosure 𝔅, B ∪ B' ∈ unionClosure 𝔅 := by
    intro B hB B' hB'
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hB
    obtain ⟨S', hS', rfl⟩ := mem_image.1 hB'
    refine mem_image.2 ⟨S ∪ S', mem_powerset.2 (union_subset (mem_powerset.1 hS)
      (mem_powerset.1 hS')), ?_⟩
    rw [sup_union, sup_eq_union]
  have hadm : ∀ j ∈ I, (j.1 ⊆ X.powerset) ∧ (∀ A ∈ j.1, ∀ A' ∈ j.1, A ∪ A' ∈ j.1) ∧
      ∀ A ∈ j.1, ∀ B ∈ unionClosure 𝔅, A ∪ B ∈ j.1 := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 (hI j hj)
    refine ⟨mem_powerset.1 h1, h2, fun A hA B hB => ?_⟩
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hB
    exact union_sup_mem h3 S (mem_powerset.1 hS) A hA
  have mbot : ∀ B ∈ unionClosure 𝔅, B.disjSum (∅ : Finset (Tag α)) ∈ poonenFamily X 𝔅 I :=
    fun B hB => mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hB))
  have mmid : ∀ j ∈ I, ∀ G ∈ j.1, G.disjSum (I.erase j) ∈ poonenFamily X 𝔅 I :=
    fun j hj G hG => mem_union_left _ (mem_union_right _
      (mem_biUnion.2 ⟨j, hj, mem_image_of_mem _ hG⟩))
  have mtop : ∀ A ⊆ X, A.disjSum I ∈ poonenFamily X 𝔅 I :=
    fun A hA => mem_union_right _ (mem_image_of_mem _ (mem_powerset.2 hA))
  have hmem : ∀ P ∈ poonenFamily X 𝔅 I,
      (∃ B ∈ unionClosure 𝔅, P = B.disjSum ∅) ∨ (∃ j ∈ I, ∃ G ∈ j.1, P = G.disjSum (I.erase j)) ∨
        (∃ A ⊆ X, P = A.disjSum I) := by
    intro P hP
    simp only [poonenFamily, mem_union, mem_image, mem_biUnion, mem_powerset] at hP
    rcases hP with (⟨B, hB, rfl⟩ | ⟨j, hj, G, hG, rfl⟩) | ⟨A, hA, rfl⟩
    · exact Or.inl ⟨B, hB, rfl⟩
    · exact Or.inr (Or.inl ⟨j, hj, G, hG, rfl⟩)
    · exact Or.inr (Or.inr ⟨A, hA, rfl⟩)
  intro P hP P' hP'
  rcases hmem P hP with ⟨B, hB, rfl⟩ | ⟨j, hj, G, hG, rfl⟩ | ⟨A, hA, rfl⟩ <;>
    rcases hmem P' hP' with ⟨B', hB', rfl⟩ | ⟨j', hj', G', hG', rfl⟩ | ⟨A', hA', rfl⟩ <;>
    rw [disjSum_union']
  · rw [union_empty]; exact mbot _ (hbotUC B hB B' hB')
  · rw [empty_union, union_comm]; exact mmid j' hj' _ ((hadm j' hj').2.2 G' hG' B hB)
  · rw [empty_union]; exact mtop _ (union_subset (hbotX B hB) hA')
  · rw [union_empty]; exact mmid j hj _ ((hadm j hj).2.2 G hG B' hB')
  · by_cases hjj : j = j'
    · subst hjj
      rw [union_self]
      exact mmid j hj _ ((hadm j hj).2.1 G hG G' hG')
    · rw [erase_union_erase hjj]
      exact mtop _ (union_subset (mem_powerset.1 ((hadm j hj).1 hG))
        (mem_powerset.1 ((hadm j' hj').1 hG')))
  · rw [union_eq_right.2 (erase_subset j I)]
    exact mtop _ (union_subset (mem_powerset.1 ((hadm j hj).1 hG)) hA')
  · rw [union_empty]; exact mtop _ (union_subset hA (hbotX B' hB'))
  · rw [union_eq_left.2 (erase_subset j' I)]
    exact mtop _ (union_subset hA (mem_powerset.1 ((hadm j' hj').1 hG')))
  · rw [union_self]; exact mtop _ (union_subset hA hA')

theorem poonenFamily_contains (B : Finset α) (hB : B ∈ 𝔅) :
    B.image Sum.inl ∈ poonenFamily X 𝔅 I := by
  have e : B.image (Sum.inl : α → α ⊕ Tag α) = B.disjSum ∅ := by
    ext z
    cases z <;> simp
  rw [e]
  refine mem_union_left _ (mem_union_left _ (mem_image_of_mem _ ?_))
  exact mem_image.2 ⟨{B}, mem_powerset.2 (singleton_subset_iff.2 hB), by simp⟩

theorem sign_disjSum (x : α) (G : Finset α) (T : Finset (Tag α)) :
    (if (Sum.inl x : α ⊕ Tag α) ∈ G.disjSum T then (1 : ℤ) else -1) =
      if x ∈ G then 1 else -1 := by
  by_cases h : x ∈ G <;> simp [h]

/-- The imbalance of `x ∈ X` in Poonen's family. -/
theorem imb_poonenFamily (hI2 : 2 ≤ I.card) (x : α) :
    imb (poonenFamily X 𝔅 I) (Sum.inl x) =
      imb (unionClosure 𝔅) x + ∑ j ∈ I, imb j.1 x + imb X.powerset x := by
  have hIne : I.Nonempty := card_pos.1 (by omega)
  have herase_ne : ∀ j ∈ I, I.erase j ≠ ∅ := by
    intro j hj h
    have := card_erase_of_mem hj
    rw [h, card_empty] at this
    omega
  have herase_ne' : ∀ j ∈ I, I.erase j ≠ I := fun j hj h => by
    have := notMem_erase j I
    rw [h] at this
    exact this hj
  unfold imb poonenFamily
  rw [sum_union, sum_union]
  · congr 1
    congr 1
    · rw [sum_image fun B _ B' _ h => (disjSum_inj.1 h).1]
      exact sum_congr rfl fun B _ => sign_disjSum x B ∅
    · rw [sum_biUnion]
      · refine sum_congr rfl fun j _ => ?_
        rw [sum_image fun G _ G' _ h => (disjSum_inj.1 h).1]
        exact sum_congr rfl fun G _ => sign_disjSum x G _
      · intro j hj j' hj' hne
        simp only [Function.onFun]
        rw [disjoint_left]
        intro P hP hP'
        obtain ⟨G, _, rfl⟩ := mem_image.1 hP
        obtain ⟨G', _, h⟩ := mem_image.1 hP'
        have := (disjSum_inj.1 h).2
        have hj'e : j' ∈ I.erase j := mem_erase.2 ⟨Ne.symm hne, hj'⟩
        rw [← this] at hj'e
        exact notMem_erase j' I hj'e
    · rw [sum_image fun A _ A' _ h => (disjSum_inj.1 h).1]
      exact sum_congr rfl fun A _ => sign_disjSum x A I
  · rw [disjoint_left]
    intro P hP hP'
    obtain ⟨B, _, rfl⟩ := mem_image.1 hP
    obtain ⟨j, hj, h⟩ := mem_biUnion.1 hP'
    obtain ⟨G, _, h⟩ := mem_image.1 h
    exact herase_ne j hj (disjSum_inj.1 h).2
  · rw [disjoint_left]
    intro P hP hP'
    obtain ⟨A, _, rfl⟩ := mem_image.1 hP'
    rcases mem_union.1 hP with h | h
    · obtain ⟨B, _, h⟩ := mem_image.1 h
      have := (disjSum_inj.1 h).2
      exact (nonempty_iff_ne_empty.1 hIne) this.symm
    · obtain ⟨j, hj, h⟩ := mem_biUnion.1 h
      obtain ⟨G, _, h⟩ := mem_image.1 h
      exact herase_ne' j hj (disjSum_inj.1 h).2

end Construction

/-! ### The hard direction -/

theorem certified_of_fcFamily {X : Finset α} {𝔅 : Finset (Finset α)} (h𝔅X : ∀ B ∈ 𝔅, B ⊆ X)
    (hFC : FCFamily X 𝔅) : ∃ c : α → ℚ, Certified X 𝔅 (fun x => (c x : ℝ)) := by
  classical
  by_cases hX : X.Nonempty
  swap
  · exfalso
    rw [not_nonempty_iff_eq_empty] at hX
    subst hX
    obtain ⟨x, hx, -⟩ := hFC α id Function.injective_id {∅} (by simp [UnionClosed])
      (fun B hB => by
        have := h𝔅X B hB
        rw [subset_empty] at this
        simp [this])
    simp at hx
  set 𝒮 := admissible X 𝔅
  rcases LPF.ville_finset (𝕜 := ℚ) 𝒮 X (fun 𝒢 x => (imb 𝒢 x : ℚ)) with
    ⟨w, hw0, hw1, hw⟩ | ⟨l, hl0, hl⟩
  · refine ⟨w, fun x hx => by dsimp only; exact_mod_cast hw0 x hx, by
      have : ((∑ x ∈ X, w x : ℚ) : ℝ) = 1 := by rw [hw1]; simp
      push_cast at this
      rw [this]; exact one_pos, h𝔅X, ?_⟩
    intro 𝒢 h𝒢 hUC hcl
    have h𝒮 : 𝒢 ∈ 𝒮 := mem_filter.2 ⟨mem_powerset.2 h𝒢, hUC, hcl⟩
    rw [sum_share_eq X 𝒢 h𝒢]
    have := hw 𝒢 h𝒮
    have : (0 : ℝ) ≤ ((∑ x ∈ X, (imb 𝒢 x : ℚ) * w x : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at this
    exact this
  · exfalso
    obtain ⟨N, n, hN, hn⟩ := LP.clear_denoms 𝒮 l hl0
    have hneg : ∀ x ∈ X, ∑ 𝒢 ∈ 𝒮, (n 𝒢 : ℤ) * imb 𝒢 x ≤ -1 := by
      intro x hx
      have h := hl x hx
      have hq : ((∑ 𝒢 ∈ 𝒮, (n 𝒢 : ℤ) * imb 𝒢 x : ℤ) : ℚ) < 0 := by
        push_cast
        rw [sum_congr rfl fun 𝒢 h𝒢 => by rw [hn 𝒢 h𝒢], ]
        simp_rw [mul_assoc]
        rw [← mul_sum]
        exact mul_neg_of_pos_of_neg (by exact_mod_cast hN) h
      have : (∑ 𝒢 ∈ 𝒮, (n 𝒢 : ℤ) * imb 𝒢 x : ℤ) < 0 := by exact_mod_cast hq
      omega
    set m : ℕ := 2 * 2 ^ X.card + 1
    let I : Finset (Tag α) := 𝒮.sigma (fun 𝒢 => range (m * n 𝒢))
    have hIadm : ∀ j ∈ I, j.1 ∈ admissible X 𝔅 := fun j hj => (mem_sigma.1 hj).1
    have hI2 : 2 ≤ I.card := by
      obtain ⟨x₀, hx₀⟩ := hX
      have h := hneg x₀ hx₀
      obtain ⟨𝒢₀, h𝒢₀, hn₀⟩ : ∃ 𝒢 ∈ 𝒮, n 𝒢 ≠ 0 := by
        by_contra hcon
        push Not at hcon
        rw [sum_eq_zero fun 𝒢 h𝒢 => by rw [hcon 𝒢 h𝒢]; simp] at h
        omega
      rw [card_sigma]
      have : m * n 𝒢₀ ≤ ∑ 𝒢 ∈ 𝒮, (range (m * n 𝒢)).card := by
        rw [← card_range (m * n 𝒢₀)]
        exact single_le_sum (f := fun 𝒢 => (range (m * n 𝒢)).card) (fun _ _ => Nat.zero_le _)
          h𝒢₀
      have hm : 2 ≤ m := by simp only [m]; have := Nat.one_le_two_pow (n := X.card); omega
      have : m ≤ m * n 𝒢₀ := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hn₀)
      omega
    obtain ⟨x, hx, hfreq⟩ := hFC (α ⊕ Tag α) Sum.inl Sum.inl_injective (poonenFamily X 𝔅 I)
      (poonenFamily_unionClosed h𝔅X hIadm) (fun B hB => poonenFamily_contains B hB)
    rw [le_iff_imb, imb_poonenFamily hI2] at hfreq
    have h1 : imb (unionClosure 𝔅) x ≤ 2 ^ X.card := by
      refine (imb_le _ _).trans ?_
      have : (unionClosure 𝔅).card ≤ X.powerset.card := by
        refine card_le_card fun B hB => ?_
        obtain ⟨S, hS, rfl⟩ := mem_image.1 hB
        exact mem_powerset.2 (Finset.sup_le fun b hb => h𝔅X b (mem_powerset.1 hS hb))
      rw [card_powerset] at this
      exact_mod_cast this
    have h2 : imb X.powerset x ≤ 2 ^ X.card := by
      refine (imb_le _ _).trans ?_
      rw [card_powerset]
      push_cast
      rfl
    have h3 : ∑ j ∈ I, imb j.1 x = (m : ℤ) * ∑ 𝒢 ∈ 𝒮, (n 𝒢 : ℤ) * imb 𝒢 x := by
      rw [sum_sigma, mul_sum]
      refine sum_congr rfl fun 𝒢 _ => ?_
      simp only [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
    have h4 := hneg x hx
    have hm : (m : ℤ) = 2 * 2 ^ X.card + 1 := by simp [m]
    rw [h3, hm] at hfreq
    nlinarith

/-- **Poonen's theorem** (characterisation of FC-families), for any `𝔅 ⊆ 2^X`. -/
theorem poonen (X : Finset α) (𝔅 : Finset (Finset α)) (h𝔅X : ∀ B ∈ 𝔅, B ⊆ X) :
    FCFamily X 𝔅 ↔ ∃ c : α → ℝ, Certified X 𝔅 c :=
  ⟨fun h => by obtain ⟨c, hc⟩ := certified_of_fcFamily h𝔅X h; exact ⟨_, hc⟩,
   fun ⟨_, hc⟩ => fcFamily_of_certified hc⟩

/-- Poonen's theorem with a rational certificate. -/
theorem poonen_rat (X : Finset α) (𝔅 : Finset (Finset α)) (h𝔅X : ∀ B ∈ 𝔅, B ⊆ X) :
    FCFamily X 𝔅 ↔ ∃ c : α → ℚ, Certified X 𝔅 (fun x => (c x : ℝ)) :=
  ⟨certified_of_fcFamily h𝔅X, fun ⟨_, hc⟩ => fcFamily_of_certified hc⟩

/-- **Weighted FUNC for every union-closed family that contains an FC-family** (paper §7). -/
theorem weighted_of_fcFamily {X : Finset α} {𝔅 : Finset (Finset α)} (h𝔅X : ∀ B ∈ 𝔅, B ⊆ X)
    (hFC : FCFamily X 𝔅) (F : Finset (Finset α)) (hUC : UnionClosed F) (h𝔅 : 𝔅 ⊆ F)
    (ω : Finset α → ℝ) (hω : ∀ A ∈ F, 0 ≤ ω A) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) :
    ∃ x ∈ X, ∑ A ∈ F, ω A ≤ 2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A := by
  obtain ⟨c, hc⟩ := (poonen X 𝔅 h𝔅X).1 hFC
  exact exists_of_certified hc F hUC h𝔅 ω hω hmono

/-! ### The Bruhn–Schaudt formulation -/

/-- `ℒ ⊎ 𝒦 = {L ∪ K : L ∈ ℒ, K ∈ 𝒦}`. -/
def uplus (ℒ 𝒦 : Finset (Finset α)) : Finset (Finset α) := (ℒ ×ˢ 𝒦).image (fun p => p.1 ∪ p.2)

/-- Condition (ii) of Poonen's theorem as stated by Bruhn–Schaudt (Theorem 16), with universe
`X = ⋃ ℒ`: `c ≥ 0`, `∑ c_i = 1`, and `∑_i c_i |𝒦_i| ≥ |𝒦|/2` for every union-closed
`𝒦 ⊆ 2^X` with `𝒦 = ℒ ⊎ 𝒦`. -/
def PoonenWeights (ℒ : Finset (Finset α)) (c : α → ℝ) : Prop :=
  (∀ i ∈ ℒ.biUnion id, 0 ≤ c i) ∧ ∑ i ∈ ℒ.biUnion id, c i = 1 ∧
    ∀ 𝒦 ⊆ (ℒ.biUnion id).powerset, UnionClosed 𝒦 → 𝒦 = uplus ℒ 𝒦 →
      (1 / 2 : ℝ) * 𝒦.card ≤ ∑ i ∈ ℒ.biUnion id, c i * (𝒦.filter (fun K => i ∈ K)).card

theorem sum_count_eq (X : Finset α) (𝒦 : Finset (Finset α)) (h𝒦 : 𝒦 ⊆ X.powerset)
    (c : α → ℝ) :
    ∑ i ∈ X, c i * (𝒦.filter (fun K => i ∈ K)).card = ∑ K ∈ 𝒦, ∑ x ∈ K, c x := by
  have h := sum_weight_inter 𝒦 X c (fun _ => 1)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  rw [← h]
  refine sum_congr rfl fun K hK => ?_
  rw [inter_eq_left.2 (mem_powerset.1 (h𝒦 hK))]

/-- **Poonen's theorem in the Bruhn–Schaudt form** (Theorem 16 there), for `ℒ` with `∅ ∈ ℒ`. -/
theorem poonen_theorem (ℒ : Finset (Finset α)) (h0 : ∅ ∈ ℒ) :
    FCFamily (ℒ.biUnion id) ℒ ↔ ∃ c : α → ℝ, PoonenWeights ℒ c := by
  set X := ℒ.biUnion id
  have hLX : ∀ B ∈ ℒ, B ⊆ X := fun B hB x hx => mem_biUnion.2 ⟨B, hB, hx⟩
  have hcl : ∀ 𝒦 : Finset (Finset α),
      (𝒦 = uplus ℒ 𝒦 ↔ ∀ K ∈ 𝒦, ∀ L ∈ ℒ, K ∪ L ∈ 𝒦) := by
    intro 𝒦
    constructor
    · intro h K hK L hL
      rw [h]
      exact mem_image.2 ⟨(L, K), mem_product.2 ⟨hL, hK⟩, union_comm L K⟩
    · intro h
      ext K
      constructor
      · intro hK
        exact mem_image.2 ⟨(∅, K), mem_product.2 ⟨h0, hK⟩, empty_union K⟩
      · intro hK
        obtain ⟨⟨L, K'⟩, hp, rfl⟩ := mem_image.1 hK
        obtain ⟨hL, hK'⟩ := mem_product.1 hp
        rw [union_comm]
        exact h K' hK' L hL
  rw [poonen X ℒ hLX]
  constructor
  · rintro ⟨c, hc0, hcpos, -, hcrit⟩
    set s := ∑ x ∈ X, c x
    refine ⟨fun x => c x / s, fun i hi => div_nonneg (hc0 i hi) hcpos.le, ?_, ?_⟩
    · rw [← sum_div]; exact div_self hcpos.ne'
    · intro 𝒦 h𝒦 hUC heq
      have h := hcrit 𝒦 h𝒦 hUC ((hcl 𝒦).1 heq)
      have e : ∑ i ∈ X, c i / s * (𝒦.filter (fun K => i ∈ K)).card =
          (∑ K ∈ 𝒦, ∑ x ∈ K, c x) / s := by
        rw [← sum_count_eq X 𝒦 h𝒦 c, sum_div]
        exact sum_congr rfl fun i _ => by ring
      rw [e, le_div_iff₀ hcpos]
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
      linarith
  · rintro ⟨c, hc0, hc1, hcrit⟩
    refine ⟨c, hc0, by rw [hc1]; exact one_pos, hLX, ?_⟩
    intro 𝒢 h𝒢 hUC hcl𝒢
    have h := hcrit 𝒢 h𝒢 hUC ((hcl 𝒢).2 hcl𝒢)
    rw [sum_count_eq X 𝒢 h𝒢 c] at h
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hc1]
    linarith

/-- `{{0,1,2}}` is not an FC-family: the families `{∅, {i}, {0,1,2}}` rule out every weight. -/
theorem not_fcFamily_triangle : ¬ FCFamily ({0, 1, 2} : Finset ℕ) {{0, 1, 2}} := by
  intro hFC
  obtain ⟨c, -, hcpos, -, hcrit⟩ := (poonen ({0, 1, 2} : Finset ℕ) {{0, 1, 2}} (by simp)).1 hFC
  have hs : ∑ x ∈ ({0, 1, 2} : Finset ℕ), c x = c 0 + c 1 + c 2 := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
  have k0 := hcrit {∅, {0}, {0, 1, 2}} (by decide) (by decide) (by decide)
  have k1 := hcrit {∅, {1}, {0, 1, 2}} (by decide) (by decide) (by decide)
  have k2 := hcrit {∅, {2}, {0, 1, 2}} (by decide) (by decide) (by decide)
  simp only [hs] at k0 k1 k2
  rw [sum_insert (s := ({{0}, {0, 1, 2}} : Finset (Finset ℕ))) (by decide),
    sum_insert (s := ({{0, 1, 2}} : Finset (Finset ℕ))) (by decide),
    sum_singleton (a := ({0, 1, 2} : Finset ℕ))] at k0
  rw [sum_insert (s := ({{1}, {0, 1, 2}} : Finset (Finset ℕ))) (by decide),
    sum_insert (s := ({{0, 1, 2}} : Finset (Finset ℕ))) (by decide),
    sum_singleton (a := ({0, 1, 2} : Finset ℕ))] at k1
  rw [sum_insert (s := ({{2}, {0, 1, 2}} : Finset (Finset ℕ))) (by decide),
    sum_insert (s := ({{0, 1, 2}} : Finset (Finset ℕ))) (by decide),
    sum_singleton (a := ({0, 1, 2} : Finset ℕ))] at k2
  simp only [sum_empty, sum_singleton, hs] at k0 k1 k2
  rw [hs] at hcpos
  linarith

/-- **The hypothesis `∅ ∈ ℒ` cannot be dropped from the "=" form.**  For `ℒ = {{0,1,2}}` (a
union-closed family with universe `{0,1,2}`) the weight condition of `PoonenWeights` holds with
`c ≡ 1/3`, but `ℒ` is not an FC-family. -/
theorem poonen_eq_form_needs_empty :
    PoonenWeights ({{0, 1, 2}} : Finset (Finset ℕ)) (fun _ => 1 / 3) ∧
      ¬ FCFamily ({0, 1, 2} : Finset ℕ) {{0, 1, 2}} := by
  set X : Finset ℕ := {0, 1, 2}
  have hX : ({X} : Finset (Finset ℕ)).biUnion id = X := by simp
  constructor
  · refine ⟨fun _ _ => by norm_num, ?_, ?_⟩
    · rw [hX]; simp [X]
    · intro 𝒦 h𝒦 _ heq
      rw [hX] at h𝒦 ⊢
      have hK : ∀ K ∈ 𝒦, K = X := by
        intro K hK
        have hK2 := hK
        rw [heq] at hK2
        obtain ⟨⟨L, K'⟩, hp, hKe⟩ := mem_image.1 hK2
        obtain ⟨hL, hK'⟩ := mem_product.1 hp
        rw [← hKe]
        simp only at hL hK' ⊢
        rw [mem_singleton.1 hL]
        exact union_eq_left.2 (mem_powerset.1 (h𝒦 hK'))
      have hf : ∀ i ∈ X, 𝒦.filter (fun K => i ∈ K) = 𝒦 := fun i hi =>
        filter_true_of_mem fun K hK' => (hK K hK').symm ▸ hi
      rw [sum_congr rfl fun i hi => by rw [hf i hi]]
      simp only [sum_const, nsmul_eq_mul, X]
      have hc : ((({0, 1, 2} : Finset ℕ)).card : ℝ) = 3 := by simp
      rw [hc]
      have : (0 : ℝ) ≤ 𝒦.card := Nat.cast_nonneg _
      linarith
  · exact not_fcFamily_triangle

end FranklPoonen
