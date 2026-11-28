import Mathlib
import Kazazi.Ore.Theorem

/-!
# Review: an independent restatement of Theorem `thm:main` (Ore form), derived from `kazazi_ore`

Written by the reviewer from `paper/kazazi-backbite.tex` (§1 and Theorem `thm:main`), without
reusing `Kazazi.Defs` in the statement:

* Hamiltonian path `w₁ ⋯ wₙ`: a sequence of length `n`, no repetition, consecutive entries adjacent.
* Backbite at `w₁` (§1): `k ≥ 3`, `w₁w_k ∈ E(G)`, result `w_{k-1} ⋯ w₁ w_k ⋯ wₙ`, written
  position by position (1-based).
* Backbite at `wₙ` ("defined symmetrically"), written out literally and not via reversal: index
  `1 ≤ i ≤ n-2` (the mirror of `k = n+1-i ≥ 3`), `wₙw_i ∈ E(G)`, add `wₙw_i`, delete `w_iw_{i+1}`,
  result `w_{i+1} ⋯ wₙ w_i ⋯ w₁`.
* `R(G)`: Hamiltonian paths modulo `P ∼ Pᴿ`; `x ~ y` iff `x ≠ y` and one backbite turns a
  representative of one into a representative of the other.
* Ore's condition: for distinct `x, y` with `xy ∉ E(G)`, `n ≤ d(x) + d(y)` over `ℚ`, where `d(x)`
  is the number of `y` with `xy ∈ E(G)` (counted with `Finset.filter`, not `SimpleGraph.degree`).
* Conclusion: `(R G).Preconnected`.
-/

namespace KazaziOreReview

universe u

variable {V : Type u} [Fintype V]

/-- Hamiltonian path `w₁ ⋯ wₙ` as a sequence. -/
def HamSeq (G : SimpleGraph V) (P : List V) : Prop :=
  P.length = Fintype.card V ∧ P.Nodup ∧ ∀ i (h : i + 1 < P.length), G.Adj P[i] P[i + 1]

/-- Backbite at `w₁` with target `w_k` (1-based: `w_m = P[m-1]`): position `j` of the result holds
`w_{k-j}` for `j ≤ k-1` and `w_j` for `j ≥ k`. -/
def BBfront (G : SimpleGraph V) (P Q : List V) : Prop :=
  ∃ k, ∃ _ : 3 ≤ k, ∃ hk : k ≤ P.length, G.Adj (P[0]'(by omega)) (P[k - 1]'(by omega)) ∧
    Q.length = P.length ∧
    ∀ j, 1 ≤ j → j ≤ P.length → Q[j - 1]? = if j ≤ k - 1 then P[k - j - 1]? else P[j - 1]?

/-- Backbite at `wₙ` with target `w_i`, `1 ≤ i ≤ n-2`: the result `w_{i+1} ⋯ wₙ w_i ⋯ w₁`;
position `j` holds `w_{i+j}` for `j ≤ n-i` and `w_{n+1-j}` for `j > n-i`. -/
def BBback (G : SimpleGraph V) (P Q : List V) : Prop :=
  ∃ i, ∃ _ : 1 ≤ i, ∃ hi : i + 2 ≤ P.length,
    G.Adj (P[P.length - 1]'(by omega)) (P[i - 1]'(by omega)) ∧ Q.length = P.length ∧
    ∀ j, 1 ≤ j → j ≤ P.length →
      Q[j - 1]? = if j ≤ P.length - i then P[i + j - 1]? else P[P.length - j]?

/-- one backbite, at either end -/
def BB (G : SimpleGraph V) (P Q : List V) : Prop := BBfront G P Q ∨ BBback G P Q

def HP (G : SimpleGraph V) := {P : List V // HamSeq G P}

instance setoidHP (G : SimpleGraph V) : Setoid (HP G) where
  r P Q := Q.1 = P.1 ∨ Q.1 = P.1.reverse
  iseqv := by
    refine ⟨fun P => Or.inl rfl, ?_, ?_⟩
    · rintro P Q (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, List.reverse_reverse])
    · rintro P Q S (h1 | h1) (h2 | h2)
      · exact Or.inl (h2.trans h1)
      · exact Or.inr (by rw [h2, h1])
      · exact Or.inr (by rw [h2, h1])
      · exact Or.inl (by rw [h2, h1, List.reverse_reverse])

/-- vertices of `R(G)`: Hamiltonian paths, a path and its reversal being the same vertex -/
def RV (G : SimpleGraph V) := Quotient (setoidHP G)

/-- the backbite reconfiguration graph `R(G)` -/
def R (G : SimpleGraph V) : SimpleGraph (RV G) where
  Adj x y := x ≠ y ∧ ∃ P Q : HP G, (⟦P⟧ : RV G) = x ∧ (⟦Q⟧ : RV G) = y ∧
    (BB G P.1 Q.1 ∨ BB G Q.1 P.1)
  symm := ⟨by
    rintro x y ⟨hxy, P, Q, hP, hQ, h⟩
    exact ⟨Ne.symm hxy, Q, P, hQ, hP, h.symm⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- `d(x)`: the number of neighbours of `x`. -/
def deg (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℕ :=
  (Finset.univ.filter (fun y => s(x, y) ∈ G.edgeSet)).card

/-- Ore's condition, as in the paper: `d(x) + d(y) ≥ n` for every two distinct non-adjacent
vertices `x, y`. -/
def OreCond (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y : V, x ≠ y → s(x, y) ∉ G.edgeSet → (Fintype.card V : ℚ) ≤ deg G x + deg G y

/-! ### Bridge to the author's definitions -/

theorem deg_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : deg G x = G.degree x := by
  unfold deg
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp [SimpleGraph.mem_edgeSet]

theorem oreCond_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    OreCond G ↔ ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y := by
  unfold OreCond
  simp only [SimpleGraph.mem_edgeSet, deg_eq]
  constructor
  · intro h x y hxy hn; exact_mod_cast h x y hxy hn
  · intro h x y hxy hn; exact_mod_cast h x y hxy hn

theorem hamSeq_iff [DecidableEq V] (G : SimpleGraph V) (P : List V) :
    HamSeq G P ↔ Kazazi.IsHamPath G P := by
  unfold HamSeq Kazazi.IsHamPath
  rw [List.isChain_iff_getElem]
  constructor
  · rintro ⟨hl, hnd, hch⟩
    refine ⟨hnd, fun x => ?_, hch⟩
    have := Finset.eq_univ_of_card P.toFinset (by rw [List.toFinset_card_of_nodup hnd, hl])
    simpa using (Finset.ext_iff.1 this x).2 (Finset.mem_univ x)
  · rintro ⟨hnd, hall, hch⟩
    refine ⟨?_, hnd, hch⟩
    rw [← List.toFinset_card_of_nodup hnd]
    have : P.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun x => by simpa using hall x)
    rw [this, Finset.card_univ]

theorem front_BB (G : SimpleGraph V) (P : List V) (k : ℕ) (hk : 3 ≤ k) (hkn : k ≤ P.length)
    (hadj : G.Adj (P[0]'(by omega)) (P[k - 1]'(by omega))) :
    BBfront G P (Kazazi.backbiteFront P k) := by
  refine ⟨k, hk, hkn, hadj, ?_, ?_⟩
  · simp [Kazazi.backbiteFront]; omega
  · intro j hj1 hjn
    unfold Kazazi.backbiteFront
    rw [List.getElem?_append]
    have hlt : (List.take (k - 1) P).reverse.length = k - 1 := by simp; omega
    rw [hlt]
    by_cases h : j ≤ k - 1
    · rw [if_pos (by omega), if_pos h, List.getElem?_reverse (by simp; omega), List.getElem?_take,
        if_pos (by simp; omega)]
      congr 1; simp; omega
    · rw [if_neg (by omega), if_neg h, List.getElem?_drop]
      congr 1; omega

/-- The author's `back` step, reversed, is the literal backbite at `wₙ`. -/
theorem back_BB (G : SimpleGraph V) (P : List V) (i : ℕ) (hi : 1 ≤ i) (hin : i + 2 ≤ P.length)
    (hadj : G.Adj (P[P.length - 1]'(by omega)) (P[i - 1]'(by omega))) :
    BBback G P (Kazazi.backbiteBack P i).reverse := by
  have e : (Kazazi.backbiteBack P i).reverse = P.drop i ++ (P.take i).reverse := by
    simp [Kazazi.backbiteBack]
  refine ⟨i, hi, hin, hadj, ?_, ?_⟩
  · rw [e]; simp; omega
  · intro j hj1 hjn
    rw [e, List.getElem?_append]
    have hlt : (List.drop i P).length = P.length - i := by simp
    rw [hlt]
    by_cases h : j ≤ P.length - i
    · rw [if_pos (by omega), if_pos h, List.getElem?_drop]
      congr 1; omega
    · rw [if_neg (by omega), if_neg h, List.getElem?_reverse (by simp; omega), List.getElem?_take,
        if_pos (by simp; omega)]
      congr 1; simp; omega

theorem reach_to_R [DecidableEq V] (G : SimpleGraph V) (P : HP G) :
    ∀ L, Kazazi.Reach G P.1 L → ∃ hL : HamSeq G L,
      (R G).Reachable (⟦P⟧ : RV G) (⟦(⟨L, hL⟩ : HP G)⟧ : RV G) := by
  intro L h
  induction h with
  | refl => exact ⟨P.2, SimpleGraph.Reachable.refl _⟩
  | @tail L M _ hLM ih =>
    obtain ⟨hL, hr⟩ := ih
    have hM : HamSeq G M := (hamSeq_iff G M).2
      (Kazazi.Reach.isHamPath (Relation.ReflTransGen.single hLM) ((hamSeq_iff G L).1 hL))
    refine ⟨hM, hr.trans ?_⟩
    have key : (⟦(⟨L, hL⟩ : HP G)⟧ : RV G) = ⟦⟨M, hM⟩⟧ ∨
        ∃ M' : HP G, (⟦M'⟧ : RV G) = ⟦⟨M, hM⟩⟧ ∧ BB G L M'.1 := by
      cases hLM with
      | front k hk hkn hadj => exact Or.inr ⟨⟨_, hM⟩, rfl, Or.inl (front_BB G L k hk hkn hadj)⟩
      | back i hi hin hadj =>
        have hM' : HamSeq G (Kazazi.backbiteBack L i).reverse := by
          rw [hamSeq_iff, Kazazi.isHamPath_reverse, ← hamSeq_iff]; exact hM
        exact Or.inr ⟨⟨_, hM'⟩, Quotient.sound (Or.inr (List.reverse_reverse _).symm),
          Or.inr (back_BB G L i hi hin hadj)⟩
      | reverse => exact Or.inl (Quotient.sound (Or.inr rfl))
    rcases key with e | ⟨M', e, hbb⟩
    · rw [e]; exact SimpleGraph.Reachable.refl _
    · by_cases hne : (⟦(⟨L, hL⟩ : HP G)⟧ : RV G) = ⟦⟨M, hM⟩⟧
      · rw [hne]; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨hne, ⟨L, hL⟩, M', rfl, e, Or.inl hbb⟩

/-- **Theorem `thm:main`**, reviewer's statement: under Ore's condition, `R(G)` is
(pre)connected. -/
theorem thm_main [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hO : OreCond G) :
    (R G).Preconnected := by
  intro x y
  induction x using Quotient.inductionOn with
  | h P =>
  induction y using Quotient.inductionOn with
  | h Q =>
  have h := Kazazi.kazazi_ore V G ((oreCond_iff G).1 hO) P.1 Q.1 ((hamSeq_iff G _).1 P.2)
    ((hamSeq_iff G _).1 Q.2)
  obtain ⟨_, hr⟩ := reach_to_R G P Q.1 h
  exact hr

/-! ### Non-vacuity: a graph that satisfies Ore's condition but not `δ ≥ n/2`

`K₄` on `{0,1,2,3}` plus the vertex `4` joined to `0` and `1`: `d(4) = 2 < 5/2`, and the
non-adjacent pairs `{4,2}`, `{4,3}` have `2 + 3 = 5`. -/

def G5 : SimpleGraph (Fin 5) where
  Adj a b := a ≠ b ∧ ((a.1 < 4 ∧ b.1 < 4) ∨ (a.1 = 4 ∧ b.1 ≤ 1) ∨ (b.1 = 4 ∧ a.1 ≤ 1))
  symm := ⟨fun a b h => ⟨Ne.symm h.1, by omega⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

instance : DecidableRel G5.Adj := fun a b => by unfold G5; infer_instance

theorem G5_ore : ∀ x y, x ≠ y → ¬ G5.Adj x y → Fintype.card (Fin 5) ≤ G5.degree x + G5.degree y := by
  decide +kernel

theorem G5_not_dirac : ¬ ∀ v, Fintype.card (Fin 5) ≤ 2 * G5.degree v := by decide +kernel

theorem G5_oreCond : OreCond G5 := (oreCond_iff G5).2 G5_ore

def p1 : HP G5 := ⟨[4, 0, 2, 3, 1], (hamSeq_iff _ _).2 ⟨by decide, by decide, by decide⟩⟩
def p2 : HP G5 := ⟨[0, 4, 1, 2, 3], (hamSeq_iff _ _).2 ⟨by decide, by decide, by decide⟩⟩

/-- the two paths are different vertices of `R(G5)` -/
theorem p1_ne_p2 : (⟦p1⟧ : RV G5) ≠ ⟦p2⟧ := by
  intro h
  rcases Quotient.exact h with h | h <;> simp [p1, p2] at h

example : (R G5).Reachable ⟦p1⟧ ⟦p2⟧ := thm_main G5 G5_oreCond _ _

end KazaziOreReview

#print axioms KazaziOreReview.thm_main
#print axioms KazaziOreReview.G5_ore
#print axioms KazaziOreReview.p1_ne_p2
