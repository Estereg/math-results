import Kazazi.Exits
import Kazazi.Complete

/-!
# From the Key Lemma to the conjecture (PROOF.md §3–§4)

* `KeyLemma`: the Key Lemma of PROOF.md §3, as a proposition.
* `exits_clique` (K2), `keyLemma_any` (K1, both orientations), Proposition 4 (`prop4`), and the
  induction on the number of non-edges (`main_dirac`), ending in
  `main_of_keyLemma : KeyLemma → Conjecture78`.

§4 is proved once for both degree conditions (PROOF.md §4 and §9.2). The lemmas up to `prop4` take
`KeyLemmaAt F` (the Key Lemma for the one graph `F`) and Ore's condition for `F`, which is all they
use; `Dirac F` gives both (`KeyLemma.at`, `Dirac.ore`). The induction `main_of` takes any class of
graphs closed under adding an edge; `main_dirac` is its instance for `δ ≥ n/2`.
-/

namespace Kazazi

universe u

/-- **Key Lemma** (PROOF.md §3). `F` with `δ(F) ≥ n/2`, `u ≁ v`, `P = L ++ R = (p₁,…,pₙ)` a
Hamiltonian path of `F + uv` in canonical orientation (`L = (p₁..p_m)` ends in `u = p_m`,
`R = (p_{m+1}..pₙ)` starts with `v`; `L` and `R` are paths of `F`). Let `A = (p₁..p_{j-1})`,
`B = (p_j..pₙ)` with `2 ≤ j ≤ n` (`A, B ≠ []`), `j ≠ m+1` (`|A| ≠ |L|`) and `p₁ ~ p_j` in `F`, and
`P' = Aᴿ ++ B = (p_{j-1},…,p₁,p_j,…,pₙ)`. Then every exit of `P` is `≈_F` every exit of `P'`. -/
def KeyLemma : Prop :=
  ∀ (V : Type u) [Fintype V] (F : SimpleGraph V), Dirac F →
    ∀ (u v : V), ¬ F.Adj u v → ∀ (L R : List V),
      (L ++ R).Nodup → (∀ x, x ∈ L ++ R) → L.IsChain F.Adj → R.IsChain F.Adj →
      L.getLast? = some u → R.head? = some v →
      ∀ (A B : List V) (a b : V), L ++ R = A ++ B → A.head? = some a → B.head? = some b →
        A.length ≠ L.length → F.Adj a b →
        ∀ E E' : List V, ExitOf F u v (L ++ R) E → ExitOf F u v (A.reverse ++ B) E' →
          Reach F E E'

set_option linter.unusedSectionVars false

variable {V : Type u} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {u v : V}

/-- The Key Lemma for one graph `F` (the body of `KeyLemma`). -/
def KeyLemmaAt (F : SimpleGraph V) : Prop :=
  ∀ (u v : V), ¬ F.Adj u v → ∀ (L R : List V),
    (L ++ R).Nodup → (∀ x, x ∈ L ++ R) → L.IsChain F.Adj → R.IsChain F.Adj →
    L.getLast? = some u → R.head? = some v →
    ∀ (A B : List V) (a b : V), L ++ R = A ++ B → A.head? = some a → B.head? = some b →
      A.length ≠ L.length → F.Adj a b →
      ∀ E E' : List V, ExitOf F u v (L ++ R) E → ExitOf F u v (A.reverse ++ B) E' →
        Reach F E E'

theorem KeyLemma.at (hKL : KeyLemma.{u}) (hF : Dirac F) : KeyLemmaAt F := hKL V F hF

theorem reach_of_reverse {x y : List V} (h : Reach F x.reverse y.reverse) : Reach F x y :=
  (reach_reverse x).trans (h.trans (by simpa using reach_reverse (G := F) y.reverse))

/-- `δ ≥ n/2` and a non-edge force `n ≥ 4`. -/
theorem four_le_card (hF : Dirac F) (hne : u ≠ v) (huv : ¬ F.Adj u v) : 4 ≤ Fintype.card V :=
  four_le_card_ore hF.ore hne huv

/-- The pair `(p, p')` is `(u, v)` or `(v, u)`. -/
def IsE (u v p p' : V) : Prop := (p = u ∧ p' = v) ∨ (p = v ∧ p' = u)

theorem not_adj_of_isE (huv : ¬ F.Adj u v) {p p' : V} (h : IsE u v p p') : ¬ F.Adj p p' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact huv
  · exact fun h => huv h.symm

theorem isE_of_J {p p' : V} (h : (F ⊔ SimpleGraph.edge u v).Adj p p') (hF : ¬ F.Adj p p') :
    IsE u v p p' :=
  eq_of_sup_edge_adj h hF

/-- (K1) in both orientations: the Key Lemma for a front backbite `A ++ B → Aᴿ ++ B` of a
Hamiltonian path of `J` containing `e` as the consecutive pair `(p, p')`. -/
theorem keyLemma_any (hKL : KeyLemmaAt F) (huv : ¬ F.Adj u v)
    {P l₁ l₂ A B : List V} {p p' a b : V} (hnd : P.Nodup) (hall : ∀ x, x ∈ P)
    (hch : P.IsChain (F ⊔ SimpleGraph.edge u v).Adj) (hsp : P = l₁ ++ p :: p' :: l₂)
    (he : IsE u v p p') (hAB : P = A ++ B) (ha : A.head? = some a) (hb : B.head? = some b)
    (hlen : A.length ≠ l₁.length + 1) (hab : F.Adj a b) {x y : List V}
    (hx : ExitOf F u v P x) (hy : ExitOf F u v (A.reverse ++ B) y) : Reach F x y := by
  have hP : P = (l₁ ++ [p]) ++ (p' :: l₂) := by simp [hsp]
  have hndP := hnd; rw [hP] at hndP
  have hchP := hch; rw [hP] at hchP
  have hL : (l₁ ++ [p]).IsChain F.Adj := by
    refine chain_F_of_chain_J hchP.left_of_append ?_
    have hp' : p' ∉ l₁ ++ [p] := fun h => (List.nodup_append.1 hndP).2.2 p' h p' (by simp) rfl
    rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> tauto
  have hR : (p' :: l₂).IsChain F.Adj := by
    refine chain_F_of_chain_J hchP.right_of_append ?_
    have hp : p ∉ p' :: l₂ := fun h => (List.nodup_append.1 hndP).2.2 p (by simp) p h rfl
    rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> tauto
  have hall' : ∀ x, x ∈ (l₁ ++ [p]) ++ (p' :: l₂) := fun x => hP ▸ hall x
  have hAB' : (l₁ ++ [p]) ++ (p' :: l₂) = A ++ B := hP.symm.trans hAB
  have hlen' : A.length ≠ (l₁ ++ [p]).length := by simpa using hlen
  rw [hP] at hx
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hKL p p' huv _ _ hndP hall' hL hR (by simp) rfl A B a b hAB' ha hb hlen' hab x y
      hx hy
  · exact reach_of_reverse (hKL p p' (fun h => huv h.symm) _ _ hndP hall' hL hR (by simp)
      rfl A B a b hAB' ha hb hlen' hab x.reverse y.reverse hx.mirror hy.mirror)

/-- Clique property when `e` is not the first pair. -/
theorem exits_clique_aux (hKL : KeyLemmaAt F) (huv : ¬ F.Adj u v)
    {P l₁ l₂ : List V} {p p' : V} (hnd : P.Nodup) (hall : ∀ x, x ∈ P)
    (hch : P.IsChain (F ⊔ SimpleGraph.edge u v).Adj) (hsp : P = l₁ ++ p :: p' :: l₂)
    (he : IsE u v p p') (hl₁ : l₁ ≠ []) {x y : List V}
    (hx : ExitOf F u v P x) (hy : ExitOf F u v P y) : Reach F x y := by
  obtain ⟨a, t, rfl⟩ : ∃ a t, l₁ = a :: t := by
    cases l₁ with
    | nil => exact absurd rfl hl₁
    | cons a t => exact ⟨a, t, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (t ++ p :: p' :: l₂).head? = some b := by
    cases t with
    | nil => exact ⟨p, rfl⟩
    | cons c t => exact ⟨c, rfl⟩
  have hab : F.Adj a b := by
    obtain ⟨r, hr⟩ := List.head?_eq_some_iff.1 hb
    have hP2 : P = [] ++ a :: b :: r := by rw [hsp, List.cons_append, hr]; rfl
    have hJ := chain_of_split hch hP2
    by_contra hF'
    have hnd' := hnd; rw [hsp] at hnd'
    have ha : a ∉ t ++ p :: p' :: l₂ := (List.nodup_cons.1 (by simpa using hnd')).1
    rcases isE_of_J hJ hF' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  refine keyLemma_any hKL huv hnd hall hch hsp he (A := [a]) (B := t ++ p :: p' :: l₂)
    (by simp [hsp]) rfl hb (by simp) hab hx ?_
  simpa [hsp] using hy

/-- **(K2)**: any two exits of the same Hamiltonian path of `J` are `≈_F`. -/
theorem exits_clique (hKL : KeyLemmaAt F) (hF : Ore F) (hne : u ≠ v) (huv : ¬ F.Adj u v)
    {P : List V} (hP : IsHamPath (F ⊔ SimpleGraph.edge u v) P) {x y : List V}
    (hx : ExitOf F u v P x) (hy : ExitOf F u v P y) : Reach F x y := by
  obtain ⟨L, R, hP0, hu, hv⟩ := hx.canon
  obtain ⟨l₁, l₂, hsp⟩ := canon_split hu hv
  -- work with the canonical orientation `P0 = L ++ R`
  have key : ∀ P0 : List V, IsHamPath (F ⊔ SimpleGraph.edge u v) P0 → P0 = L ++ R →
      ExitOf F u v P0 x → ExitOf F u v P0 y → Reach F x y := by
    intro P0 hP0' e hx0 hy0
    rcases l₁.eq_nil_or_concat with rfl | ⟨l₁', w, rfl⟩
    · -- `e` is the first pair: use the reversed path
      have hl₂ : l₂ ≠ [] := by
        rintro rfl
        have h4 := four_le_card_ore hF hne huv
        have := length_eq_card P0 hP0'.1 hP0'.2.1
        rw [e, hsp] at this; simp at this; omega
      have hsp' : P0.reverse = l₂.reverse ++ v :: u :: [] := by rw [e, hsp]; simp
      exact exits_clique_aux hKL huv (List.nodup_reverse.2 hP0'.1) (by simpa using hP0'.2.1)
        (chain_reverse_iff.2 hP0'.2.2) hsp' (Or.inr ⟨rfl, rfl⟩) (by simpa using hl₂)
        (exitOf_reverse.2 hx0) (exitOf_reverse.2 hy0)
    · exact exits_clique_aux hKL huv hP0'.1 hP0'.2.1 hP0'.2.2 (e.trans hsp)
        (Or.inl ⟨rfl, rfl⟩) (by simp) hx0 hy0
  rcases hP0 with e | e
  · exact key P hP e hx hy
  · exact key P.reverse (isHamPath_reverse.2 hP) e (exitOf_reverse.2 hx) (exitOf_reverse.2 hy)

/-- The set `S(P)` of PROOF.md §4: `{P, Pᴿ}` if `P` is a path of `F`, `Exits(P)` otherwise. -/
def Rep (F : SimpleGraph V) (u v : V) (P x : List V) : Prop :=
  (P.IsChain F.Adj ∧ (x = P ∨ x = P.reverse)) ∨ ExitOf F u v P x

theorem rep_reverse {P x : List V} : Rep F u v P.reverse x ↔ Rep F u v P x := by
  unfold Rep
  rw [chain_reverse_iff, exitOf_reverse, List.reverse_reverse]
  constructor <;> rintro (⟨h, h' | h'⟩ | h) <;> tauto

theorem rep_exit {P x : List V} (hc : ¬ P.IsChain F.Adj) (h : Rep F u v P x) :
    ExitOf F u v P x := by
  rcases h with ⟨h, -⟩ | h
  · exact absurd h hc
  · exact h

theorem rep_self (huv : ¬ F.Adj u v) {P x : List V} (hc : P.IsChain F.Adj) (h : Rep F u v P x) :
    x = P ∨ x = P.reverse := by
  rcases h with ⟨-, h⟩ | h
  · exact h
  · exact absurd hc (h.not_chain huv)

theorem reach_pair {P x y : List V} (hx : x = P ∨ x = P.reverse) (hy : y = P ∨ y = P.reverse) :
    Reach F x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Reach.rfl'
  · exact reach_reverse _
  · exact reach_reverse' _
  · exact Reach.rfl'

theorem rep_clique (hKL : KeyLemmaAt F) (hF : Ore F) (hne : u ≠ v) (huv : ¬ F.Adj u v)
    {P : List V} (hP : IsHamPath (F ⊔ SimpleGraph.edge u v) P) {x y : List V}
    (hx : Rep F u v P x) (hy : Rep F u v P y) : Reach F x y := by
  by_cases hc : P.IsChain F.Adj
  · exact reach_pair (rep_self huv hc hx) (rep_self huv hc hy)
  · exact exits_clique hKL hF hne huv hP (rep_exit hc hx) (rep_exit hc hy)

/-- `S(P) ≠ ∅` (Lemma 3). -/
theorem rep_nonempty (hF : Ore F) (hne : u ≠ v) (huv : ¬ F.Adj u v) {P : List V}
    (hP : IsHamPath (F ⊔ SimpleGraph.edge u v) P) : ∃ x, Rep F u v P x := by
  by_cases hc : P.IsChain F.Adj
  · exact ⟨P, Or.inl ⟨hc, Or.inl rfl⟩⟩
  obtain ⟨l₁, p, p', l₂, hsp, hF'⟩ := not_chain_split hc
  rcases isE_of_J (chain_of_split hP.2.2 hsp) hF' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : P = (l₁ ++ [p]) ++ (p' :: l₂) := by simp [hsp]
    rw [e] at hP
    obtain ⟨E, hE⟩ := lemma3_ore hF hne huv _ _ hP.1 hP.2.1 (by simp) rfl
    exact ⟨E, Or.inr (e ▸ hE)⟩
  · have e : P.reverse = (l₂.reverse ++ [p']) ++ (p :: l₁.reverse) := by simp [hsp]
    have hP' := isHamPath_reverse.2 hP
    rw [e] at hP'
    obtain ⟨E, hE⟩ := lemma3_ore hF hne huv _ _ hP'.1 hP'.2.1 (by simp) rfl
    exact ⟨E, Or.inr (exitOf_reverse.1 (e ▸ hE))⟩

/-- The claim in the proof of Proposition 4, for a front backbite in block form. -/
theorem block_claim (hKL : KeyLemmaAt F) (hF : Ore F) (hne : u ≠ v) (huv : ¬ F.Adj u v)
    {A B : List V} {a b : V} (hA : 2 ≤ A.length) (ha : A.head? = some a) (hb : B.head? = some b)
    (hJab : (F ⊔ SimpleGraph.edge u v).Adj a b)
    (hP : IsHamPath (F ⊔ SimpleGraph.edge u v) (A ++ B)) {x y : List V}
    (hx : Rep F u v (A ++ B) x) (hy : Rep F u v (A.reverse ++ B) y) : Reach F x y := by
  have hstep : BBStep (F ⊔ SimpleGraph.edge u v) (A ++ B) (A.reverse ++ B) :=
    front_block A B a b hA ha hb hJab
  have hQ : IsHamPath (F ⊔ SimpleGraph.edge u v) (A.reverse ++ B) := hstep.reach.isHamPath hP
  obtain ⟨z, hz⟩ : ∃ z, A.getLast? = some z := by
    cases h : A.getLast? with
    | none => simp at h; subst h; simp at hA
    | some z => exact ⟨z, rfl⟩
  have hJzb : (F ⊔ SimpleGraph.edge u v).Adj z b := (List.isChain_append.1 hP.2.2).2.2 z hz b hb
  have hndA : A.Nodup := (List.nodup_append.1 hP.1).1
  have haz : a ≠ z := head_ne_getLast hndA hA ha hz
  have hbA : b ∉ A := fun h => (List.nodup_append.1 hP.1).2.2 b h b (List.mem_of_head? hb) rfl
  have hzB : z ∉ B := fun h => (List.nodup_append.1 hP.1).2.2 z (List.mem_of_getLast? hz) z h rfl
  have hzr : A.reverse.head? = some z := by rw [List.head?_reverse, hz]
  have hza : A.reverse.getLast? = some a := by rw [List.getLast?_reverse, ha]
  by_cases hcP : (A ++ B).IsChain F.Adj <;> by_cases hcQ : (A.reverse ++ B).IsChain F.Adj
  · -- (i) both are paths of `F`: a backbite of `F`
    have hab : F.Adj a b := (List.isChain_append.1 hcQ).2.2 a hza b hb
    have hs : Reach F (A ++ B) (A.reverse ++ B) := (front_block A B a b hA ha hb hab).reach
    have h1 := rep_self huv hcP hx
    have h2 := rep_self huv hcQ hy
    exact (reach_pair h1 (Or.inl rfl)).trans (hs.trans (reach_pair (Or.inl rfl) h2))
  · -- (ii) only `Aᴿ ++ B` uses `e`: its junction `(a, b)` is `e`
    have hab : ¬ F.Adj a b := fun hab => hcQ (chain_block ha hb hab hcP)
    have he := isE_of_J hJab hab
    have hrem := exit_of_junction (F := F) (A := A.reverse) (B := B) (by simpa using hA) hzr hb
      (hJzb) hQ.1 (by rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> simp [hza, h1, h2])
    simp only [List.reverse_reverse] at hrem
    have hyE := rep_exit hcQ hy
    have hxP := rep_self huv hcP hx
    rcases hrem with hw | hw
    · exact (reach_pair hxP (Or.inl rfl)).trans (exits_clique hKL hF hne huv hQ hw hyE)
    · exact (reach_pair hxP (Or.inr rfl)).trans (exits_clique hKL hF hne huv hQ hw hyE)
  · -- (iii) only `A ++ B` uses `e`: its junction `(z, b)` is `e`
    have hAc : A.IsChain F.Adj := by
      have := (List.isChain_append.1 hcQ).1; exact chain_reverse_iff.1 this
    have hBc : B.IsChain F.Adj := (List.isChain_append.1 hcQ).2.1
    have hzb : ¬ F.Adj z b := fun h => hcP (List.isChain_append.2 ⟨hAc, hBc, fun x hx y hy => by
      rw [hz] at hx; rw [hb] at hy; cases hx; cases hy; exact h⟩)
    have he := isE_of_J hJzb hzb
    have hrem := exit_of_junction (F := F) hA ha hb hJab hP.1
      (by rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> simp [hz, h1, h2])
    have hxE := rep_exit hcP hx
    have hyQ := rep_self huv hcQ hy
    rcases hrem with hw | hw
    · exact (exits_clique hKL hF hne huv hP hxE hw).trans (reach_pair (Or.inl rfl) hyQ)
    · exact (exits_clique hKL hF hne huv hP hxE hw).trans (reach_pair (Or.inr rfl) hyQ)
  · -- (iv) both use `e`: the Key Lemma
    obtain ⟨l₁, p, p', l₂, hsp, hF'⟩ := not_chain_split hcP
    have he := isE_of_J (chain_of_split hP.2.2 hsp) hF'
    have hxE := rep_exit hcP hx
    have hyE := rep_exit hcQ hy
    have hpp : p ≠ p' := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2
      · exact hne
      · exact hne.symm
    -- the deleted edge `(z, b)` is not `e`
    have hlen : A.length ≠ l₁.length + 1 := by
      intro hl
      have hsp' : A ++ B = (l₁ ++ [p]) ++ (p' :: l₂) := by simp [hsp]
      obtain ⟨rfl, rfl⟩ := List.append_inj hsp' (by simpa using hl)
      apply hcQ
      have hzp : p = z := by simpa using hz
      have hbp : p' = b := by simpa using hb
      have hndAB := (List.nodup_append.1 hP.1)
      have hp'A : p' ∉ l₁ ++ [p] := fun h => hndAB.2.2 p' h p' (by simp) rfl
      have hpB : p ∉ p' :: l₂ := fun h => hndAB.2.2 p (by simp) p h rfl
      refine List.isChain_append.2 ⟨chain_reverse_iff.2 ?_, ?_, ?_⟩
      · refine chain_F_of_chain_J (List.isChain_append.1 hP.2.2).1 ?_
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (h2 ▸ hp'A)
        · exact Or.inl (h2 ▸ hp'A)
      · refine chain_F_of_chain_J (List.isChain_append.1 hP.2.2).2.1 ?_
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h1 ▸ hpB)
        · exact Or.inr (h1 ▸ hpB)
      · intro x hx' y hy'
        rw [hza] at hx'; rw [hb] at hy'; cases hx'; cases hy'
        by_contra hF2
        have he2 := isE_of_J hJab hF2
        unfold IsE at he he2
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          subst_vars <;> simp_all
    -- the added edge `(a, b)` is an edge of `F`
    have hab : F.Adj a b := by
      by_contra hF2
      have he2 := isE_of_J hJab hF2
      obtain ⟨At, hAt⟩ := List.head?_eq_some_iff.1 ha
      have hndP := hP.1
      have hP2 : A ++ B = [] ++ a :: (At ++ B) := by simp [hAt]
      have hAt0 : At ≠ [] := by rintro rfl; simp [hAt] at hA
      have cases2 : (a = p ∧ b = p') ∨ (a = p' ∧ b = p) := by
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
      rcases cases2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨h1, h2⟩ := pos_unique (hP2 ▸ hndP) (hP2.symm.trans hsp)
        obtain ⟨c, At', rfl⟩ : ∃ c At', At = c :: At' := by
          cases At with
          | nil => exact absurd rfl hAt0
          | cons c t => exact ⟨c, t, rfl⟩
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        exact hbA (by simp [hAt])
      · have hsp2 : A ++ B = (l₁ ++ [b]) ++ a :: l₂ := by simp [hsp]
        obtain ⟨h1, -⟩ := pos_unique (hP2 ▸ hndP) (hP2.symm.trans hsp2)
        simp at h1
    exact keyLemma_any hKL huv hP.1 hP.2.1 hP.2.2 hsp he rfl ha hb hlen hab hxE hyE

/-- The claim of Proposition 4 for one step of `R(J)`. -/
theorem step_claim (hKL : KeyLemmaAt F) (hF : Ore F) (hne : u ≠ v) (huv : ¬ F.Adj u v)
    {P Q : List V} (hs : BBStep (F ⊔ SimpleGraph.edge u v) P Q)
    (hP : IsHamPath (F ⊔ SimpleGraph.edge u v) P) {x y : List V}
    (hx : Rep F u v P x) (hy : Rep F u v Q y) : Reach F x y := by
  rcases hs.cases_block with rfl | ⟨A, B, a, b, hA, ha, hb, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact rep_clique hKL hF hne huv hP hx (rep_reverse.1 hy)
  · exact block_claim hKL hF hne huv hA ha hb hab hP hx hy
  · have hP' : IsHamPath (F ⊔ SimpleGraph.edge u v) (A ++ B) := by
      simpa using isHamPath_reverse.2 hP
    refine block_claim hKL hF hne huv hA ha hb hab hP' ?_ ?_
    · simpa using rep_reverse.2 hx
    · simpa using rep_reverse.2 hy

/-- **Proposition 4** (edge deletion). -/
theorem prop4 (hKL : KeyLemmaAt F) (hF : Ore F) (hne : u ≠ v) (huv : ¬ F.Adj u v)
    {P Q : List V} (h : Reach (F ⊔ SimpleGraph.edge u v) P Q) (hP : IsHamPath F P)
    (hQ : IsHamPath F Q) : Reach F P Q := by
  have hPJ : IsHamPath (F ⊔ SimpleGraph.edge u v) P :=
    ⟨hP.1, hP.2.1, hP.2.2.imp (fun _ _ h => Or.inl h)⟩
  have key : ∀ Q', Reach (F ⊔ SimpleGraph.edge u v) P Q' → ∀ y, Rep F u v Q' y → Reach F P y := by
    intro Q' hQ'
    induction hQ' with
    | refl =>
      intro y hy
      exact rep_clique hKL hF hne huv hPJ (Or.inl ⟨hP.2.2, Or.inl rfl⟩) hy
    | tail h₁ hs ih =>
      intro y hy
      obtain ⟨w, hw⟩ := rep_nonempty hF hne huv (Reach.isHamPath h₁ hPJ)
      exact (ih w hw).trans (step_claim hKL hF hne huv hs (Reach.isHamPath h₁ hPJ) hw hy)
  exact key Q h Q (Or.inl ⟨hQ.2.2, Or.inl rfl⟩)

open Classical in
/-- The non-edges of `G` (ordered pairs). -/
noncomputable def nonEdges (G : SimpleGraph V) : Finset (V × V) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)

theorem IsHamPath.mono {G H : SimpleGraph V} (h : G ≤ H) {P : List V} (hP : IsHamPath G P) :
    IsHamPath H P :=
  ⟨hP.1, hP.2.1, hP.2.2.imp (fun _ _ hab => h hab)⟩

/-- The induction of PROOF.md §4 on the number of non-edges, for any class `C` of graphs on `V`
that is closed under adding an edge, satisfies Ore's condition and the Key Lemma. -/
theorem main_of (C : SimpleGraph V → Prop) (hmono : ∀ G x y, C G → C (G ⊔ SimpleGraph.edge x y))
    (hO : ∀ G, C G → Ore G) (hKL : ∀ G, C G → KeyLemmaAt G) :
    ∀ (n : ℕ) (G : SimpleGraph V), (nonEdges G).card = n → C G →
      ∀ P Q, IsHamPath G P → IsHamPath G Q → Reach G P Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hn hG P Q hP hQ
    by_cases hc : ∀ x y, x ≠ y → G.Adj x y
    · exact lemma2 hc P Q hP hQ
    push Not at hc
    obtain ⟨x, y, hxy, hnxy⟩ := hc
    have hsub : nonEdges (G ⊔ SimpleGraph.edge x y) ⊂ nonEdges G := by
      classical
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(x, y), ?_, ?_⟩
        · simp [nonEdges, hxy, hnxy]
        · simp [nonEdges, SimpleGraph.edge_adj, hxy]
      · intro p hp
        simp only [nonEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1, fun h => hp.2 (Or.inl h)⟩
    have := ih _ (hn ▸ Finset.card_lt_card hsub) (G ⊔ SimpleGraph.edge x y) rfl
      (hmono G x y hG) P Q (hP.mono le_sup_left) (hQ.mono le_sup_left)
    exact prop4 (hKL G hG) (hO G hG) hxy hnxy this hP hQ

/-- The theorem of PROOF.md §4 (induction on the number of non-edges), from the Key Lemma. -/
theorem main_dirac (hKL : KeyLemma.{u}) :
    ∀ (n : ℕ) (G : SimpleGraph V), (nonEdges G).card = n → Dirac G →
      ∀ P Q, IsHamPath G P → IsHamPath G Q → Reach G P Q :=
  main_of Dirac (fun _ _ _ hG => hG.mono le_sup_left) (fun _ hG => hG.ore)
    (fun _ hG => hKL.at hG)

/-- **Conjecture 7.8 follows from the Key Lemma.** -/
theorem main_of_keyLemma (hKL : KeyLemma.{u}) : Conjecture78.{u} := by
  intro V _ _ G _ hdeg P Q hP hQ
  exact main_dirac hKL _ G rfl ((dirac_iff G).2 hdeg) P Q hP hQ

end Kazazi
