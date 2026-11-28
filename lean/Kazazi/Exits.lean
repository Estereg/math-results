import Kazazi.Ore.Basic
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Exits (PROOF.md §2): definition, Lemma 3, mirror principle, the Remark

Setting: `F` a graph, `u ≁ v` in `F`, `J = F ⊔ edge u v`, `P` a Hamiltonian path of `J` using `e = uv`.

**Exits.** In the canonical orientation `P = (p₁,…,pₙ)`, `u = p_m`, `v = p_{m+1}`, an exit index
`c < m` requires `v ~ p_{c+1}` and (`c = 0` or `u ~ p_c`), and gives
`E_c(P) = (p₁,…,p_c, p_m,…,p_{c+1}, p_{m+1},…,pₙ)`; an exit index `c > m` requires `u ~ p_c` and
(`c = n` or `v ~ p_{c+1}`), and gives `E_c(P) = (p₁,…,p_m, p_c,…,p_{m+1}, p_{c+1},…,pₙ)`.

`ExitOf F u v P E` encodes this with blocks: the canonical orientation (`P` or `Pᴿ`) is written
`X ++ M ++ Y`, and `E = X ++ Mᴿ ++ Y`, where
* (`c < m`) `X = (p₁..p_c)`, `M = (p_{c+1}..p_m)`, `Y = (p_{m+1}..pₙ)`: `last M = u`, `head Y = v`,
  `u ~ last X` if `X ≠ []`, `v ~ head M`;
* (`c > m`) `X = (p₁..p_m)`, `M = (p_{m+1}..p_c)`, `Y = (p_{c+1}..pₙ)`: `last X = u`, `head M = v`,
  `u ~ last M`, `v ~ head Y` if `Y ≠ []`.
-/

namespace Kazazi

universe u

variable {V : Type u}

section lists

/-- In a duplicate-free list a vertex has only one position. -/
theorem pos_unique {l₁ r₁ l₂ r₂ : List V} {x : V} (hnd : (l₁ ++ x :: r₁).Nodup)
    (h : l₁ ++ x :: r₁ = l₂ ++ x :: r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simpa using h
    | cons y l₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp at hnd
  | cons y l₁ ih =>
    cases l₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp at hnd
    | cons z l₂ =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := ih (List.nodup_cons.1 hnd).2 h
      exact ⟨by rw [this.1], this.2⟩

theorem not_chain_split {R : V → V → Prop} {l : List V} (h : ¬ l.IsChain R) :
    ∃ l₁ a b l₂, l = l₁ ++ a :: b :: l₂ ∧ ¬ R a b := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at h
  push Not at h
  obtain ⟨a, b, l₁, l₂, h1, h2⟩ := h
  exact ⟨l₁, a, b, l₂, h1, h2⟩

theorem chain_of_split {R : V → V → Prop} {l l₁ l₂ : List V} {a b : V} (h : l.IsChain R)
    (e : l = l₁ ++ a :: b :: l₂) : R a b :=
  List.isChain_iff_forall_rel_of_append_cons_cons.1 h e

theorem head_ne_getLast {A : List V} {a z : V} (hnd : A.Nodup) (hA : 2 ≤ A.length)
    (ha : A.head? = some a) (hz : A.getLast? = some z) : a ≠ z := by
  rcases A with _ | ⟨a', t⟩
  · simp at ha
  simp only [List.head?_cons, Option.some.injEq] at ha
  subst ha
  have ht : t ≠ [] := by rintro rfl; simp at hA
  rw [List.getLast?_cons, List.getLast?_eq_some_getLast ht] at hz
  simp only [Option.getD_some, Option.some.injEq] at hz
  have hzt : z ∈ t := hz ▸ List.getLast_mem ht
  rintro rfl
  exact (List.nodup_cons.1 hnd).1 hzt

end lists

section J

variable {F : SimpleGraph V} {u v : V}

theorem sup_edge_adj {a b : V} :
    (F ⊔ SimpleGraph.edge u v).Adj a b ↔ F.Adj a b ∨ ((a = u ∧ b = v ∨ a = v ∧ b = u) ∧ a ≠ b) := by
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]

/-- A `J`-adjacency that is not an `F`-adjacency is `{u, v}`. -/
theorem eq_of_sup_edge_adj {a b : V} (h : (F ⊔ SimpleGraph.edge u v).Adj a b) (hF : ¬ F.Adj a b) :
    a = u ∧ b = v ∨ a = v ∧ b = u := by
  rcases sup_edge_adj.1 h with h | h
  · exact absurd h hF
  · exact h.1

theorem chain_F_of_chain_J {l : List V} (h : l.IsChain (F ⊔ SimpleGraph.edge u v).Adj)
    (hl : u ∉ l ∨ v ∉ l) : l.IsChain F.Adj := by
  refine h.imp_of_mem_imp (fun a b ha hb hab => ?_)
  by_contra hF
  rcases eq_of_sup_edge_adj hab hF with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

end J

/-- `E` is an exit of `P` (PROOF.md §2), see the module docstring. -/
def ExitOf (F : SimpleGraph V) (u v : V) (P E : List V) : Prop :=
  ∃ X M Y : List V, (P = X ++ M ++ Y ∨ P.reverse = X ++ M ++ Y) ∧ E = X ++ M.reverse ++ Y ∧
    ((M.getLast? = some u ∧ Y.head? = some v ∧ (∀ x ∈ X.getLast?, F.Adj u x) ∧
        (∀ m ∈ M.head?, F.Adj v m)) ∨
     (X.getLast? = some u ∧ M.head? = some v ∧ (∀ m ∈ M.getLast?, F.Adj u m) ∧
        (∀ y ∈ Y.head?, F.Adj v y)))

variable {F : SimpleGraph V} {u v : V}

theorem exitOf_reverse {P E : List V} : ExitOf F u v P.reverse E ↔ ExitOf F u v P E := by
  unfold ExitOf
  simp only [List.reverse_reverse]
  constructor <;> rintro ⟨X, M, Y, h1, h2⟩ <;> exact ⟨X, M, Y, h1.symm, h2⟩

/-- **Mirror principle**: exchanging the names of `u` and `v` reverses every exit. -/
theorem ExitOf.mirror {P E : List V} (h : ExitOf F u v P E) : ExitOf F v u P E.reverse := by
  obtain ⟨X, M, Y, hP, rfl, hc⟩ := h
  refine ⟨Y.reverse, M.reverse, X.reverse, ?_, by simp, ?_⟩
  · rcases hP with rfl | h
    · right; simp
    · left; rw [← List.reverse_reverse P, h]; simp
  · rcases hc with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · right
      refine ⟨by simpa using h2, by simpa using h1, by simpa using h4, by simpa using h3⟩
    · left
      refine ⟨by simpa using h2, by simpa using h1, by simpa using h4, by simpa using h3⟩

/-- The canonical decomposition underlying an exit. -/
theorem ExitOf.canon {P E : List V} (h : ExitOf F u v P E) :
    ∃ L R, (P = L ++ R ∨ P.reverse = L ++ R) ∧ L.getLast? = some u ∧ R.head? = some v := by
  obtain ⟨X, M, Y, hP, -, hc⟩ := h
  rcases hc with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩
  · refine ⟨X ++ M, Y, by simpa using hP, ?_, h2⟩
    rw [List.getLast?_append, h1]; rfl
  · refine ⟨X, M ++ Y, by simpa using hP, h1, ?_⟩
    rw [List.head?_append, h2]; rfl

/-- `u, v` are consecutive in the canonical orientation. -/
theorem canon_split {L R : List V} (hu : L.getLast? = some u) (hv : R.head? = some v) :
    ∃ l₁ l₂, L ++ R = l₁ ++ u :: v :: l₂ := by
  obtain ⟨L', rfl⟩ := List.getLast?_eq_some_iff.1 hu
  obtain ⟨R', rfl⟩ := List.head?_eq_some_iff.1 hv
  exact ⟨L', R', by simp⟩

/-- A path having an exit is not a path of `F` (it uses `e`). -/
theorem ExitOf.not_chain (huv : ¬ F.Adj u v) {P E : List V} (h : ExitOf F u v P E) :
    ¬ P.IsChain F.Adj := by
  intro hc
  obtain ⟨L, R, hP, hu, hv⟩ := h.canon
  obtain ⟨l₁, l₂, e⟩ := canon_split hu hv
  rcases hP with hP | hP
  · exact huv (chain_of_split hc (hP.trans e))
  · rw [← chain_reverse_iff] at hc
    exact huv (chain_of_split hc (hP.trans e))

/-- **Lemma 3** (exits exist), for `P = L ++ R` in canonical orientation, from `d(v) + d(u) ≥ n`
(Lemma 1 for the pair `(v, u)`). -/
theorem lemma3_sum [Fintype V] [DecidableEq V]
    (hsum : Fintype.card V ≤ (F.neighborSet v).ncard + (F.neighborSet u).ncard)
    (huv : ¬ F.Adj u v) (L R : List V)
    (hnd : (L ++ R).Nodup) (hall : ∀ x, x ∈ L ++ R) (hu : L.getLast? = some u)
    (hv : R.head? = some v) : ∃ E, ExitOf F u v (L ++ R) E := by
  have hL : L ≠ [] := by rintro rfl; simp at hu
  have hne : L ++ R ≠ [] := by simp [hL]
  rcases lemma1_sum F hsum (L ++ R) hnd hall hne with ⟨y, hy, hvy⟩ | ⟨y, hy, huy⟩ |
    ⟨L1, a, b, L2, hsplit, hua, hvb⟩
  · -- (α): `c = 0`
    refine ⟨[] ++ L.reverse ++ R, [], L, R, Or.inl (by simp), rfl, Or.inl ⟨hu, hv, by simp, ?_⟩⟩
    intro m hm
    rw [List.head?_append_of_ne_nil _ hL] at hy
    rw [hy] at hm; cases hm; exact hvy
  · -- (β): `c = n`
    have hR : R ≠ [] := by rintro rfl; simp at hv
    refine ⟨L ++ R.reverse ++ [], L, R, [], Or.inl (by simp), rfl, Or.inr ⟨hu, hv, ?_, by simp⟩⟩
    intro m hm
    rw [List.getLast?_append_of_ne_nil _ hR] at hy
    rw [hy] at hm; cases hm; exact huy
  · -- (γ): the pair `(a, b)`
    rcases List.append_eq_append_iff.1 hsplit with ⟨W, rfl, hR⟩ | ⟨c', hL', hc'⟩
    · -- the pair lies in `R`: `c > m`
      refine ⟨L ++ (W ++ [a]).reverse ++ (b :: L2), L, W ++ [a], b :: L2, Or.inl (by simp [hR]),
        rfl, Or.inr ⟨hu, ?_, by simpa using hua, by simpa using hvb⟩⟩
      rw [hR] at hv
      rcases W with _ | ⟨w, W⟩ <;> simpa using hv
    · rcases c' with _ | ⟨c1, c'⟩
      · -- `c' = []`: the pair is at the start of `R`
        simp only [List.append_nil, List.nil_append] at hL' hc'
        subst hL'
        refine ⟨L ++ [a].reverse ++ (b :: L2), L, [a], b :: L2, Or.inl (by simp [← hc']),
          rfl, Or.inr ⟨hu, ?_, by simpa using hua, by simpa using hvb⟩⟩
        rw [← hc'] at hv; simpa using hv
      · simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨rfl, hc'⟩ := hc'
        rcases c' with _ | ⟨c2, c''⟩
        · -- the pair is `(u, v)` itself: impossible since `u ≁ u`
          simp only [List.nil_append] at hc'
          subst hL'
          rw [List.getLast?_append, List.getLast?_singleton] at hu
          simp only [Option.some_or, Option.some.injEq] at hu
          subst hu
          exact absurd hua (SimpleGraph.irrefl F)
        · -- the pair lies in `L`: `c < m`
          simp only [List.cons_append, List.cons.injEq] at hc'
          obtain ⟨rfl, rfl⟩ := hc'
          refine ⟨(L1 ++ [a]) ++ (b :: c'').reverse ++ R, L1 ++ [a], b :: c'', R,
            Or.inl (by simp [hL']), rfl, Or.inl ⟨?_, hv, by simpa using hua, by simpa using hvb⟩⟩
          rw [hL', List.getLast?_append_of_ne_nil _ (by simp)] at hu
          exact hu

/-- **Lemma 3** (exits exist) under `δ(F) ≥ n/2`. -/
theorem lemma3 [Fintype V] [DecidableEq V] (hF : Dirac F) (huv : ¬ F.Adj u v) (L R : List V)
    (hnd : (L ++ R).Nodup) (hall : ∀ x, x ∈ L ++ R) (hu : L.getLast? = some u)
    (hv : R.head? = some v) : ∃ E, ExitOf F u v (L ++ R) E :=
  lemma3_sum (by have := hF v; have := hF u; omega) huv L R hnd hall hu hv

/-- **Lemma 3** under Ore's condition (PROOF.md §9.2: Lemma 1′ for the non-adjacent pair
`(v, u)`). -/
theorem lemma3_ore [Fintype V] [DecidableEq V] (hF : Ore F) (hne : u ≠ v) (huv : ¬ F.Adj u v)
    (L R : List V) (hnd : (L ++ R).Nodup) (hall : ∀ x, x ∈ L ++ R) (hu : L.getLast? = some u)
    (hv : R.head? = some v) : ∃ E, ExitOf F u v (L ++ R) E :=
  lemma3_sum (hF v u hne.symm (fun h => huv h.symm)) huv L R hnd hall hu hv

/-- **Remark** of §2 (block form): a backbite `A ++ B → Aᴿ ++ B` whose deleted edge
`(last A, head B)` is `e` yields an exit of `A ++ B` (up to reversal). -/
theorem exit_of_junction {A B : List V} {a b : V} (hA : 2 ≤ A.length) (ha : A.head? = some a)
    (hb : B.head? = some b) (hJ : (F ⊔ SimpleGraph.edge u v).Adj a b) (hnd : (A ++ B).Nodup)
    (hj : (A.getLast? = some u ∧ b = v) ∨ (A.getLast? = some v ∧ b = u)) :
    ExitOf F u v (A ++ B) (A.reverse ++ B) ∨ ExitOf F u v (A ++ B) (A.reverse ++ B).reverse := by
  have hndA : A.Nodup := (List.nodup_append.1 hnd).1
  rcases hj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · have hau : a ≠ u := head_ne_getLast hndA hA ha hu
    have hFab : F.Adj a b := by
      by_contra hF
      rcases eq_of_sup_edge_adj hJ hF with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hau h1
      · exact hJ.ne h1
    left
    refine ⟨[], A, B, Or.inl (by simp), by simp, Or.inl ⟨hu, hb, by simp, ?_⟩⟩
    intro m hm; rw [ha] at hm; cases hm; exact hFab.symm
  · have hav : a ≠ v := head_ne_getLast hndA hA ha hv
    have hFab : F.Adj a b := by
      by_contra hF
      rcases eq_of_sup_edge_adj hJ hF with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hJ.ne h1
      · exact hav h1
    right
    refine ⟨B.reverse, A.reverse, [], Or.inr (by simp), by simp, Or.inr ⟨?_, ?_, ?_, by simp⟩⟩
    · rw [List.getLast?_reverse, hb]
    · rw [List.head?_reverse, hv]
    · intro m hm; rw [List.getLast?_reverse, ha] at hm; cases hm; exact hFab.symm

end Kazazi
