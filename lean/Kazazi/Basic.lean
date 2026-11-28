import Kazazi.Defs
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix

/-!
# Basic facts about backbite steps

* block forms of the two backbites (`front_block`, `back_block`) and the inversion lemma
  `BBStep.cases_block` (every step is a reversal or a block backbite);
* steps preserve Hamiltonian paths (`Reach.isHamPath`);
* (F1) steps are invertible on paths (`Reach.symm`);
* monotonicity in the graph.
-/

namespace Kazazi

universe u

variable {V : Type u} {G H : SimpleGraph V}

theorem BBStep.reach {P Q : List V} (h : BBStep G P Q) : Reach G P Q :=
  Relation.ReflTransGen.single h

theorem Reach.rfl' {P : List V} : Reach G P P := Relation.ReflTransGen.refl

theorem Reach.trans {P Q R : List V} (h₁ : Reach G P Q) (h₂ : Reach G Q R) : Reach G P R :=
  Relation.ReflTransGen.trans h₁ h₂

theorem reach_reverse (P : List V) : Reach G P P.reverse := (BBStep.reverse P).reach

theorem reach_reverse' (P : List V) : Reach G P.reverse P := by
  simpa using (BBStep.reverse (G := G) P.reverse).reach

/-- Backbite at the first vertex, block form: `A ++ B → Aᴿ ++ B`, where `|A| ≥ 2`, `B ≠ []` and the
first vertex of `A` is adjacent to the first vertex of `B`. -/
theorem front_block (A B : List V) (a b : V) (hA : 2 ≤ A.length) (ha : A.head? = some a)
    (hb : B.head? = some b) (hab : G.Adj a b) : BBStep G (A ++ B) (A.reverse ++ B) := by
  rcases A with _ | ⟨a', A'⟩
  · simp at hA
  rcases B with _ | ⟨b', B'⟩
  · simp at hb
  simp only [List.head?_cons, Option.some.injEq] at ha hb
  subst ha hb
  have h := BBStep.front (G := G) (a' :: A' ++ b' :: B') ((a' :: A').length + 1) (by simp at hA ⊢; omega)
    (by simp) (by simpa [List.getElem_append_right] using hab)
  simpa [backbiteFront] using h

/-- Backbite at the last vertex, block form: `A ++ B → A ++ Bᴿ`, where `A ≠ []`, `|B| ≥ 2` and the
last vertex of `B` is adjacent to the last vertex of `A`. -/
theorem back_block (A B : List V) (a b : V) (hB : 2 ≤ B.length) (ha : A.getLast? = some a)
    (hb : B.getLast? = some b) (hba : G.Adj b a) : BBStep G (A ++ B) (A ++ B.reverse) := by
  have hA : A ≠ [] := by rintro rfl; simp at ha
  have hAl : 1 ≤ A.length := List.length_pos_iff.2 hA
  have h := BBStep.back (G := G) (A ++ B) A.length hAl (by simp; omega) (by
    have e1 : (A ++ B)[(A ++ B).length - 1]'(by simp; omega) = b := by
      rw [List.getElem_append_right (by simp; omega)]
      rw [List.getLast?_eq_getElem?] at hb
      simp only [List.length_append] at *
      have : A.length + B.length - 1 - A.length = B.length - 1 := by omega
      simp only [this]
      exact (List.getElem?_eq_some_iff.1 hb).2
    have e2 : (A ++ B)[A.length - 1]'(by simp; omega) = a := by
      rw [List.getElem_append_left (by omega)]
      rw [List.getLast?_eq_getElem?] at ha
      exact (List.getElem?_eq_some_iff.1 ha).2
    rw [e1, e2]; exact hba)
  simpa [backbiteBack] using h

/-- Every step is a reversal or a block backbite at the first vertex of `P` or of `Pᴿ`. -/
theorem BBStep.cases_block {P Q : List V} (h : BBStep G P Q) :
    Q = P.reverse ∨ ∃ A B : List V, ∃ a b : V, 2 ≤ A.length ∧ A.head? = some a ∧
      B.head? = some b ∧ G.Adj a b ∧
      ((P = A ++ B ∧ Q = A.reverse ++ B) ∨ (P = B.reverse ++ A.reverse ∧ Q = B.reverse ++ A)) := by
  cases h with
  | reverse => exact Or.inl rfl
  | front k hk hkn hadj =>
    refine Or.inr ⟨P.take (k - 1), P.drop (k - 1), P[0], P[k - 1], by simp; omega,
      ?_, ?_, hadj, Or.inl ⟨by simp, rfl⟩⟩
    · rw [List.head?_take]; simp [show k - 1 ≠ 0 by omega, List.head?_eq_getElem?]
    · simp [List.head?_drop]
  | back i hi hin hadj =>
    refine Or.inr ⟨(P.drop i).reverse, (P.take i).reverse, P[P.length - 1], P[i - 1],
      by simp; omega, ?_, ?_, hadj, Or.inr ⟨by simp, by simp [backbiteBack]⟩⟩
    · rw [List.head?_reverse, List.getLast?_drop]
      simp [show ¬ P.length ≤ i by omega, List.getLast?_eq_getElem?]
    · rw [List.head?_reverse, List.getLast?_take]
      simp [show i ≠ 0 by omega, show i - 1 < P.length by omega]

theorem chain_reverse_iff {l : List V} : l.reverse.IsChain G.Adj ↔ l.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact ⟨fun h => h.imp (fun _ _ h => h.symm), fun h => h.imp (fun _ _ h => h.symm)⟩

theorem chain_block {A B : List V} {a b : V} (ha : A.head? = some a) (hb : B.head? = some b)
    (hab : G.Adj a b) (h : (A ++ B).IsChain G.Adj) : (A.reverse ++ B).IsChain G.Adj := by
  rw [List.isChain_append] at h ⊢
  refine ⟨chain_reverse_iff.2 h.1, h.2.1, ?_⟩
  intro x hx y hy
  rw [List.getLast?_reverse, ha] at hx
  rw [hb] at hy
  simp only [Option.mem_def, Option.some.injEq] at hx hy
  subst hx hy; exact hab

theorem BBStep.chain {P Q : List V} (h : BBStep G P Q) (hP : P.IsChain G.Adj) :
    Q.IsChain G.Adj := by
  rcases h.cases_block with rfl | ⟨A, B, a, b, -, ha, hb, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact chain_reverse_iff.2 hP
  · exact chain_block ha hb hab hP
  · have h1 : (A ++ B).IsChain G.Adj := by
      rw [← chain_reverse_iff]; simpa using hP
    have h2 := chain_block ha hb hab h1
    rw [← chain_reverse_iff] at h2; simpa using h2

theorem BBStep.perm {P Q : List V} (h : BBStep G P Q) : P.Perm Q := by
  rcases h.cases_block with rfl | ⟨A, B, a, b, -, -, -, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact (List.reverse_perm P).symm
  · exact (List.reverse_perm A).symm.append_right B
  · exact (List.reverse_perm A).append_left B.reverse

theorem Reach.perm {P Q : List V} (h : Reach G P Q) : P.Perm Q := by
  induction h with
  | refl => exact List.Perm.refl _
  | tail _ hs ih => exact ih.trans hs.perm

theorem Reach.chain {P Q : List V} (h : Reach G P Q) (hP : P.IsChain G.Adj) :
    Q.IsChain G.Adj := by
  induction h with
  | refl => exact hP
  | tail _ hs ih => exact hs.chain ih

/-- A step from a Hamiltonian path yields a Hamiltonian path; so does `Reach`. -/
theorem Reach.isHamPath [Fintype V] {P Q : List V} (h : Reach G P Q) (hP : IsHamPath G P) :
    IsHamPath G Q :=
  ⟨h.perm.nodup_iff.1 hP.1, fun x => h.perm.mem_iff.1 (hP.2.1 x), h.chain hP.2.2⟩

theorem isHamPath_reverse [Fintype V] {P : List V} : IsHamPath G P.reverse ↔ IsHamPath G P := by
  simp [IsHamPath, chain_reverse_iff]

/-- (F1) on paths: steps are invertible. -/
theorem BBStep.symm {P Q : List V} (h : BBStep G P Q) (hP : P.IsChain G.Adj) : Reach G Q P := by
  rcases h.cases_block with rfl | ⟨A, B, a, b, hA, ha, hb, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact reach_reverse' P
  · -- `Aᴿ ++ B → A ++ B`: the junction `(last A, b)` of `A ++ B` is an edge
    obtain ⟨x, hx⟩ : ∃ x, A.getLast? = some x := by
      cases h' : A.getLast? with
      | none => simp at h'; subst h'; simp at hA
      | some x => exact ⟨x, rfl⟩
    have hxb : G.Adj x b := (List.isChain_append.1 hP).2.2 x hx b hb
    have := front_block (G := G) A.reverse B x b (by simpa using hA)
      (by rw [List.head?_reverse, hx]) hb hxb
    simpa using this.reach
  · have hP' : (A ++ B).IsChain G.Adj := by rw [← chain_reverse_iff]; simpa using hP
    obtain ⟨x, hx⟩ : ∃ x, A.getLast? = some x := by
      cases h' : A.getLast? with
      | none => simp at h'; subst h'; simp at hA
      | some x => exact ⟨x, rfl⟩
    have hxb : G.Adj x b := (List.isChain_append.1 hP').2.2 x hx b hb
    have := back_block (G := G) B.reverse A b x hA (by rw [List.getLast?_reverse, hb]) hx hxb
    simpa using this.reach

theorem Reach.symm {P Q : List V} (h : Reach G P Q) (hP : P.IsChain G.Adj) : Reach G Q P := by
  induction h with
  | refl => exact Reach.rfl'
  | tail h₁ hs ih => exact (hs.symm (Reach.chain h₁ hP)).trans ih

theorem BBStep.mono (hGH : G ≤ H) {P Q : List V} (h : BBStep G P Q) : BBStep H P Q := by
  cases h with
  | front k hk hkn hadj => exact BBStep.front P k hk hkn (hGH hadj)
  | back i hi hin hadj => exact BBStep.back P i hi hin (hGH hadj)
  | reverse => exact BBStep.reverse P

theorem Reach.mono (hGH : G ≤ H) {P Q : List V} (h : Reach G P Q) : Reach H P Q := by
  induction h with
  | refl => exact Reach.rfl'
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (hs.mono hGH)

/-- One rotation step: `x :: B ≈ B ++ [x]` if `x` is adjacent to the last vertex of `B`. -/
theorem reach_rot1 {x : V} {B : List V} (hB : B ≠ []) (hch : (x :: B).IsChain G.Adj)
    (hx : ∀ y ∈ B.getLast?, G.Adj x y) : Reach G (x :: B) (B ++ [x]) := by
  obtain ⟨y, hy⟩ : ∃ y, B.getLast? = some y := ⟨_, List.getLast?_eq_some_getLast hB⟩
  rcases B with _ | ⟨b, B'⟩
  · exact absurd rfl hB
  rcases B' with _ | ⟨b', B''⟩
  · simpa using reach_reverse (G := G) [x, b]
  · have h := back_block (G := G) [x] (b :: b' :: B'') x y (by simp) rfl hy (hx y hy).symm
    have h2 := reach_reverse (G := G) ([x] ++ (b :: b' :: B'').reverse)
    simpa using h.reach.trans h2

/-- (F2) **Rotation**: a Hamiltonian path with adjacent ends can be rotated. -/
theorem reach_rotate : ∀ {A B : List V}, A ≠ [] → B ≠ [] → (A ++ B).IsChain G.Adj →
    (∀ x ∈ (A ++ B).head?, ∀ y ∈ (A ++ B).getLast?, G.Adj x y) → Reach G (A ++ B) (B ++ A)
  | [], _, hA, _, _, _ => absurd rfl hA
  | [x], B, _, hB, hch, hends => by
    have := reach_rot1 hB hch (fun y hy => hends x rfl y (by
      rw [List.getLast?_append_of_ne_nil _ hB]; exact hy))
    simpa using this
  | x :: x' :: A', B, _, hB, hch, hends => by
    have hne : x' :: A' ++ B ≠ [] := by simp
    have h1 := reach_rot1 (G := G) (x := x) (B := x' :: A' ++ B) hne (by simpa using hch)
      (fun y hy => hends x rfl y (by simpa using hy))
    have hch1 : ((x' :: A') ++ (B ++ [x])).IsChain G.Adj := by
      have := Reach.chain h1 (by simpa using hch); simpa using this
    have hxx' : G.Adj x x' := List.isChain_cons_cons.1 (by simpa using hch) |>.1
    have h2 := reach_rotate (A := x' :: A') (B := B ++ [x]) (by simp) (by simp) hch1
      (fun a ha b hb => by
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
        rw [List.getLast?_append_of_ne_nil _ (by simp)] at hb
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.mem_def, Option.some.injEq] at hb
        subst ha hb; exact hxx'.symm)
    have : (x :: x' :: A') ++ B = x :: (x' :: A' ++ B) := rfl
    rw [this]
    exact h1.trans (by simpa using h2)

end Kazazi
