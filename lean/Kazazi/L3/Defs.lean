import Kazazi.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2

/-!
# Edge distance and the statements `(L_k)` (paper, §10.1)

* `pathEdges P`: the edges `{wᵢ, wᵢ₊₁}` of `P = (w₁,…,wₙ)`, as unordered pairs (`Sym2 V`).
* `edgeDist P Q = |E(P) ∖ E(Q)|`, where `E(P)` is the set of undirected edges of `P`
  (paper, §10.1: `d(X,X') := |E(X) ∖ E(X')|`).
* `Lk F k` is `(L_k)` (paper, Definition `def:Lk`): any two Hamiltonian paths `X, X'` of `F` with
  `d(X,X') ≤ k` satisfy `X ≈_F X'`, where `≈_F` is `Reach F` of `Defs.lean`. `L3 F := Lk F 3`.
* `DChain F k r P R`: Hamiltonian paths `P = Z₀, Z₁, …, Z_r = R` of `F` with `d(Z_{i-1}, Z_i) ≤ k`
  (the chains of Theorem A).
-/

namespace Kazazi

universe u

variable {V : Type u}

/-- The edges of a path: `pathEdges (w₁,…,wₙ) = [{w₁,w₂}, …, {wₙ₋₁,wₙ}]`. -/
def pathEdges : List V → List (Sym2 V)
  | a :: b :: l => s(a, b) :: pathEdges (b :: l)
  | _ => []

/-- **Edge distance** `d(P,Q) = |E(P) ∖ E(Q)|`, with `E(P)` the set of undirected edges of `P`. -/
noncomputable def edgeDist (P Q : List V) : ℕ := {e : Sym2 V | e ∈ pathEdges P ∧ e ∉ pathEdges Q}.ncard

/-- **`(L_k)`**: any two Hamiltonian paths of `F` at edge distance at most `k` are connected by
backbite moves. -/
def Lk [Fintype V] (F : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ P Q : List V, IsHamPath F P → IsHamPath F Q → edgeDist P Q ≤ k → Reach F P Q

/-- **`(L_3)`**: two Hamiltonian paths at edge distance at most `3` are connected by backbites. -/
def L3 [Fintype V] (F : SimpleGraph V) : Prop := Lk F 3

/-- `DChain F k r P R`: Hamiltonian paths `P = Z₀, …, Z_r = R` of `F`, consecutive ones at edge
distance at most `k`. -/
inductive DChain [Fintype V] (F : SimpleGraph V) (k : ℕ) : ℕ → List V → List V → Prop
  | refl {P : List V} : IsHamPath F P → DChain F k 0 P P
  | step {r : ℕ} {P Q R : List V} : IsHamPath F P → edgeDist P Q ≤ k → DChain F k r Q R →
      DChain F k (r + 1) P R

section edges

@[simp] theorem pathEdges_nil : pathEdges ([] : List V) = [] := rfl
@[simp] theorem pathEdges_singleton (a : V) : pathEdges [a] = [] := rfl
@[simp] theorem pathEdges_cons_cons (a b : V) (l : List V) :
    pathEdges (a :: b :: l) = s(a, b) :: pathEdges (b :: l) := rfl

theorem pathEdges_append_of {A B : List V} {a b : V} (ha : A.getLast? = some a)
    (hb : B.head? = some b) : pathEdges (A ++ B) = pathEdges A ++ s(a, b) :: pathEdges B := by
  induction A generalizing a with
  | nil => simp at ha
  | cons x A ih =>
    rcases A with _ | ⟨y, A⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at ha
      subst ha
      obtain ⟨B', rfl⟩ := List.head?_eq_some_iff.1 hb
      rfl
    · have ha' : (y :: A).getLast? = some a := by simpa [List.getLast?_cons] using ha
      simp only [List.cons_append, pathEdges_cons_cons]
      rw [← List.cons_append, ih ha']

theorem mem_pathEdges_append {A B : List V} {e : Sym2 V} :
    e ∈ pathEdges (A ++ B) ↔ e ∈ pathEdges A ∨ e ∈ pathEdges B ∨
      ∃ a ∈ A.getLast?, ∃ b ∈ B.head?, e = s(a, b) := by
  cases hA : A.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hA; subst hA; simp
  | some a =>
    cases hB : B.head? with
    | none =>
      rw [List.head?_eq_none_iff] at hB; subst hB; simp
    | some b =>
      rw [pathEdges_append_of hA hB]
      simp only [List.mem_append, List.mem_cons, Option.mem_def, Option.some.injEq,
        exists_eq_left']
      tauto

theorem mem_pathEdges {l : List V} {e : Sym2 V} :
    e ∈ pathEdges l ↔ ∃ L x y R, l = L ++ x :: y :: R ∧ e = s(x, y) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases l with _ | ⟨b, l⟩
    · simp only [pathEdges_singleton, List.not_mem_nil, false_iff, not_exists, not_and]
      intro L x y R h
      have := congrArg List.length h
      simp at this; omega
    · rw [pathEdges_cons_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨L, x, y, R, h, rfl⟩)
        · exact ⟨[], a, b, l, rfl, rfl⟩
        · exact ⟨a :: L, x, y, R, by rw [h]; rfl, rfl⟩
      · rintro ⟨L, x, y, R, h, rfl⟩
        rcases L with _ | ⟨z, L⟩
        · simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact Or.inl rfl
        · simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          exact Or.inr ⟨L, x, y, R, h, rfl⟩

theorem mem_pathEdges_reverse {l : List V} {e : Sym2 V} :
    e ∈ pathEdges l.reverse ↔ e ∈ pathEdges l := by
  rw [mem_pathEdges, mem_pathEdges]
  constructor
  · rintro ⟨L, x, y, R, h, rfl⟩
    refine ⟨R.reverse, y, x, L.reverse, ?_, Sym2.eq_swap⟩
    rw [← List.reverse_reverse l, h]; simp
  · rintro ⟨L, x, y, R, h, rfl⟩
    refine ⟨R.reverse, y, x, L.reverse, ?_, Sym2.eq_swap⟩
    rw [h]; simp

theorem pathEdges_infix {L M : List V} (h : L <:+: M) {e : Sym2 V} (he : e ∈ pathEdges L) :
    e ∈ pathEdges M := by
  obtain ⟨A, C, rfl⟩ := h
  obtain ⟨P, x, y, Q, rfl, rfl⟩ := mem_pathEdges.1 he
  exact mem_pathEdges.2 ⟨A ++ P, x, y, Q ++ C, by simp, rfl⟩

theorem mem_of_mem_pathEdges {l : List V} {x y : V} (h : s(x, y) ∈ pathEdges l) : x ∈ l ∧ y ∈ l := by
  obtain ⟨L, a, b, R, rfl, he⟩ := mem_pathEdges.1 h
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem pathEdges_nodup : ∀ {l : List V}, l.Nodup → (pathEdges l).Nodup
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: l, h => by
    rw [pathEdges_cons_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, pathEdges_nodup (List.nodup_cons.1 h).2⟩
    obtain ⟨L, x, y, R, hl, he⟩ := mem_pathEdges.1 hm
    have hx : x ∈ b :: l := by rw [hl]; simp
    have hy : y ∈ b :: l := by rw [hl]; simp
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (List.nodup_cons.1 h).1 hx
    · exact (List.nodup_cons.1 h).1 hy

theorem edgeDist_reverse_right (P Q : List V) : edgeDist P Q.reverse = edgeDist P Q := by
  unfold edgeDist; congr 1; ext e; simp [mem_pathEdges_reverse]

theorem edgeDist_reverse_left (P Q : List V) : edgeDist P.reverse Q = edgeDist P Q := by
  unfold edgeDist; congr 1; ext e; simp [mem_pathEdges_reverse]

theorem edgeDist_self (P : List V) : edgeDist P P = 0 := by
  unfold edgeDist; simp

end edges

section chains

variable [Fintype V] {F : SimpleGraph V} {k : ℕ}

theorem DChain.ham_left {r : ℕ} {P R : List V} (h : DChain F k r P R) : IsHamPath F P := by
  cases h with
  | refl hP => exact hP
  | step hP _ _ => exact hP

/-- `(L_k)` turns a chain into backbite moves. -/
theorem DChain.reach (hk : Lk F k) {r : ℕ} {P R : List V} (h : DChain F k r P R) : Reach F P R := by
  induction h with
  | refl => exact Reach.rfl'
  | step hP hd hc ih => exact (hk _ _ hP hc.ham_left hd).trans ih

/-- The last path of a chain may be replaced by its reversal (it has the same edges). -/
theorem DChain.rev_end {r : ℕ} {P R : List V} (h : DChain F k r P R) :
    ∃ r', r' ≤ max r 1 ∧ DChain F k r' P R.reverse := by
  induction h with
  | @refl P hP =>
    exact ⟨1, le_refl _, .step hP (by rw [edgeDist_reverse_right, edgeDist_self]; omega)
      (.refl (isHamPath_reverse.2 hP))⟩
  | @step r P Q R hP hd hc ih =>
    cases hc with
    | refl hQ =>
      exact ⟨1, by omega, .step hP (by rwa [edgeDist_reverse_right])
        (.refl (isHamPath_reverse.2 hQ))⟩
    | step hQ hd' hc' =>
      obtain ⟨r', hr', h'⟩ := ih
      exact ⟨r' + 1, by omega, .step hP hd h'⟩

end chains

end Kazazi
