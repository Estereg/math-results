import Mathlib
import Kazazi.Theorem

/-!
# Review: an independent restatement of Conjecture 7.8, derived from `kazazi_conjecture_7_8`

Written by the reviewer from the paper (arXiv:2610.05068v1), without reusing `Kazazi.Defs`:

* Hamiltonian path: a sequence of length `n` without repetition, consecutive entries adjacent
  (index form, not `IsChain`, and "length `n`" instead of "contains every vertex").
* Backbite at `w₁` (§1, Observation 2.1), 1-based: `k ≥ 3`, `{w₁, w_k} ∈ E`, result
  `w_{k-1}, …, w₁, w_k, …, w_n`, written position by position. "A backbite at `wₙ` is symmetric":
  the same move on the reversed sequence.
* `R(G)`: vertex type = Hamiltonian paths modulo `P ∼ Pᴿ`; `x ~ y` iff `x ≠ y` and a single
  backbite carries a representative of one to a representative of the other.
* Degree hypothesis over `ℚ`: `n / 2 ≤ deg v`.
* Conclusion: `(R G).Preconnected` ("any two Hamiltonian paths can be reconfigured").
-/

namespace KazaziReview

universe u

variable {V : Type u} [Fintype V]

/-- Hamiltonian path `w₁ ⋯ wₙ` as a sequence. -/
def HamSeq (G : SimpleGraph V) (P : List V) : Prop :=
  P.length = Fintype.card V ∧ P.Nodup ∧ ∀ i (h : i + 1 < P.length), G.Adj P[i] P[i + 1]

/-- Backbite at the first vertex, 1-based: `w_m = P[m-1]`; position `j` of the result holds
`w_{k-j}` for `j ≤ k - 1` and `w_j` for `j ≥ k`. -/
def BB1 (G : SimpleGraph V) (P Q : List V) : Prop :=
  ∃ k, ∃ _h3 : 3 ≤ k, ∃ hk : k ≤ P.length, G.Adj (P[0]'(by omega)) (P[k - 1]'(by omega)) ∧
    Q.length = P.length ∧
    ∀ j, 1 ≤ j → j ≤ P.length → Q[j - 1]? = (if j ≤ k - 1 then P[k - j - 1]? else P[j - 1]?)

/-- A backbite at either endpoint (at `wₙ`: the symmetric move = `BB1` on `Pᴿ`). -/
def BB (G : SimpleGraph V) (P Q : List V) : Prop := BB1 G P Q ∨ BB1 G P.reverse Q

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

/-- the reconfiguration graph `R(G)` -/
def R (G : SimpleGraph V) : SimpleGraph (RV G) where
  Adj x y := x ≠ y ∧ ∃ P Q : HP G, (⟦P⟧ : RV G) = x ∧ (⟦Q⟧ : RV G) = y ∧
    (BB G P.1 Q.1 ∨ BB G Q.1 P.1)
  symm := ⟨by
    rintro x y ⟨hxy, P, Q, hP, hQ, h⟩
    exact ⟨Ne.symm hxy, Q, P, hQ, hP, h.symm⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-! ### Bridge to the author's definitions -/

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

theorem front_BB1 (G : SimpleGraph V) (P : List V) (k : ℕ) (hk : 3 ≤ k) (hkn : k ≤ P.length)
    (hadj : G.Adj (P[0]'(by omega)) (P[k - 1]'(by omega))) :
    BB1 G P (Kazazi.backbiteFront P k) := by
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

theorem back_eq (P : List V) (i : ℕ) (hin : i ≤ P.length) :
    (Kazazi.backbiteBack P i).reverse = Kazazi.backbiteFront P.reverse (P.length + 1 - i) := by
  unfold Kazazi.backbiteBack Kazazi.backbiteFront
  rw [List.reverse_append, List.reverse_reverse, List.take_reverse, List.drop_reverse,
    List.reverse_reverse]
  have e : P.length - (P.length + 1 - i - 1) = i := by omega
  rw [e]

theorem back_BB1 (G : SimpleGraph V) (P : List V) (i : ℕ) (hi : 1 ≤ i) (hin : i + 2 ≤ P.length)
    (hadj : G.Adj (P[P.length - 1]'(by omega)) (P[i - 1]'(by omega))) :
    BB1 G P.reverse (Kazazi.backbiteBack P i).reverse := by
  rw [back_eq P i (by omega)]
  refine front_BB1 G P.reverse _ (by omega) (by simp; omega) ?_
  simp only [List.getElem_reverse]
  convert hadj using 2
  omega

theorem reach_to_R [DecidableEq V] (G : SimpleGraph V) (P : HP G) :
    ∀ L, Kazazi.Reach G P.1 L → ∃ hL : HamSeq G L,
      (R G).Reachable (⟦P⟧ : RV G) (⟦(⟨L, hL⟩ : HP G)⟧ : RV G) := by
  intro L h
  induction h with
  | refl => exact ⟨P.2, SimpleGraph.Reachable.refl _⟩
  | @tail L M hPL hLM ih =>
    obtain ⟨hL, hr⟩ := ih
    have hM : HamSeq G M := (hamSeq_iff G M).2
      (Kazazi.Reach.isHamPath (Relation.ReflTransGen.single hLM) ((hamSeq_iff G L).1 hL))
    refine ⟨hM, hr.trans ?_⟩
    -- one step: either the same vertex of `R(G)` or an edge
    have key : (⟦(⟨L, hL⟩ : HP G)⟧ : RV G) = ⟦⟨M, hM⟩⟧ ∨
        ∃ M' : HP G, (⟦M'⟧ : RV G) = ⟦⟨M, hM⟩⟧ ∧ BB G L M'.1 := by
      cases hLM with
      | front k hk hkn hadj => exact Or.inr ⟨⟨_, hM⟩, rfl, Or.inl (front_BB1 G L k hk hkn hadj)⟩
      | back i hi hin hadj =>
        have hM' : HamSeq G (Kazazi.backbiteBack L i).reverse := by
          rw [hamSeq_iff, Kazazi.isHamPath_reverse, ← hamSeq_iff]; exact hM
        exact Or.inr ⟨⟨_, hM'⟩, Quotient.sound (Or.inr (List.reverse_reverse _).symm), Or.inr (back_BB1 G L i hi hin hadj)⟩
      | reverse => exact Or.inl (Quotient.sound (Or.inr rfl))
    rcases key with e | ⟨M', e, hbb⟩
    · rw [e]; exact SimpleGraph.Reachable.refl _
    · by_cases hne : (⟦(⟨L, hL⟩ : HP G)⟧ : RV G) = ⟦⟨M, hM⟩⟧
      · rw [hne]; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨hne, ⟨L, hL⟩, M', rfl, e, Or.inl hbb⟩

/-- **Conjecture 7.8**, reviewer's statement: if `δ(G) ≥ n/2` then `R(G)` is (pre)connected. -/
theorem conj78 [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : ∀ v, (Fintype.card V : ℚ) / 2 ≤ G.degree v) : (R G).Preconnected := by
  have hD : ∀ v, Fintype.card V ≤ 2 * G.degree v := by
    intro v
    have h1 := hδ v
    have h2 : (Fintype.card V : ℚ) ≤ 2 * (G.degree v : ℚ) := by linarith
    exact_mod_cast h2
  intro x y
  induction x using Quotient.inductionOn with
  | h P =>
  induction y using Quotient.inductionOn with
  | h Q =>
  have h := Kazazi.kazazi_conjecture_7_8 V G hD P.1 Q.1 ((hamSeq_iff G _).1 P.2)
    ((hamSeq_iff G _).1 Q.2)
  obtain ⟨hQ, hr⟩ := reach_to_R G P Q.1 h
  exact hr

end KazaziReview

#print axioms KazaziReview.conj78

/-! Non-vacuity: the theorem applies to `K₄` (hypothesis and Hamiltonicity checked by `decide`). -/
example : Kazazi.Reach (⊤ : SimpleGraph (Fin 4)) [0, 1, 2, 3] [1, 3, 0, 2] :=
  Kazazi.kazazi_conjecture_7_8 _ ⊤ (by decide) _ _ ⟨by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide⟩
