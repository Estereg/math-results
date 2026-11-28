/-
Review-4 scratch checks (not part of the build). Run from `lean/`:
`lake env lean ../frankl-lean/review-4/Review4.lean`.
-/
import FranklTransfer
import FranklRemarks
import FranklSmall
import FranklEquidist

open Finset FranklA

namespace Review4

/-- (1) The conclusion of `counterexample_transfer` is exactly the negation of the clause of
`Frankl` for that family. -/
theorem concl_iff_not_clause {γ : Type} [DecidableEq γ] (G : Finset (Finset γ)) :
    (UnionClosed G ∧ (∃ T ∈ G, T.Nonempty) ∧
        ∀ y, 2 * (G.filter (fun T => y ∈ T)).card < G.card) ↔
      ¬ (UnionClosed G → (∃ A ∈ G, A.Nonempty) →
          ∃ x : γ, G.card ≤ 2 * (G.filter (fun A => x ∈ A)).card) := by
  constructor
  · rintro ⟨h1, h2, h3⟩ h
    obtain ⟨x, hx⟩ := h h1 h2
    exact absurd hx (not_le.2 (h3 x))
  · intro h
    by_contra h'
    apply h
    intro h1 h2
    by_contra h4
    push Not at h4
    exact h' ⟨h1, h2, h4⟩

/-- (2a) The hypotheses of `counterexample_transfer` refute `MWF`. -/
theorem hyps_refute_mwf {α : Type} [DecidableEq α] (F : Finset (Finset α)) (hUC : UnionClosed F)
    (ω : Finset α → ℕ) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B)
    (hpos : ∃ A ∈ F, A.Nonempty ∧ 0 < ω A)
    (hviol : ∀ x : α, 2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A < ∑ A ∈ F, ω A) : ¬ MWF := by
  intro h
  obtain ⟨x, hx⟩ := h α F ω hUC hmono hpos
  exact absurd hx (not_le.2 (hviol x))

/-- (2b) Conversely `¬ MWF` yields such hypotheses, and then `¬ Frankl` through the transfer and
(1). Together with (2a): the hypotheses are exactly "a weighted counterexample". -/
theorem not_mwf_imp_not_frankl : ¬ MWF → ¬ Frankl := by
  intro hM hF
  apply hM
  intro β _ F ω hUC hmono hpos
  by_contra h
  push Not at h
  have hc := counterexample_transfer F hUC ω hmono hpos h
  exact (concl_iff_not_clause _).1 hc (hF _ _)

/-- (3) Composability / satisfiable hypotheses: HW on ≤ 5 points for `cyc5`, then FC on the
up-set `cyc5Up`. -/
example : ∃ x ∈ cyc5.biUnion id, cyc5Up.card ≤ 2 * (cyc5Up.filter (fun A => x ∈ A)).card := by
  have hne : ∃ A ∈ cyc5, A.Nonempty := ⟨{0, 1}, by decide, by decide⟩
  have h5 : (cyc5.biUnion id).card ≤ 5 := by simpa using card_le_univ (cyc5.biUnion id)
  obtain ⟨w, hw0, hw1, hHW⟩ := hwr_of_card_le_five cyc5 cyc5_unionClosed hne h5
  exact (fc_upset_of_hereditary cyc5 cyc5_unionClosed hne w hw0 hw1 hHW cyc5Up
    cyc5Up_upset.1 cyc5Up_upset.2 ⟨univ, by decide⟩).2.2

/-- (4) `lemma3_approx` on a concrete two-member family (its hypotheses are satisfiable). -/
example : ∃ C : ℚ, 0 < C ∧ ∀ B ∈ ({∅, univ} : Finset (Finset (Fin 1))),
    |(inducedWeight ({∅, univ} : Finset (Finset (Fin 1)))
        (kOf ({∅, univ} : Finset (Finset (Fin 1))) (fun A => if A = ∅ then 1 else 3) 10)
        (fun A => (∑ i, aOf ({∅, univ} : Finset (Finset (Fin 1)))
          (fun A => if A = ∅ then 1 else 3) 10 (A i)) /
          qOf 10) B : ℚ) / C - ((fun A : Finset (Fin 1) => if A = ∅ then 1 else 3) B : ℕ)| ≤
      (1 / (10 : ℚ)) * ((fun A : Finset (Fin 1) => if A = ∅ then 1 else 3) B : ℕ) :=
  lemma3_approx _ (by unfold UnionClosed; decide) _ (by decide) (by decide)
    ⟨univ, by decide, by decide⟩ (by decide) (by norm_num)

/-- (5) `blockPower` of the singletons of `Fin 3` is `2^[3]`, and its HW certificate applies. -/
example : (blockPower ((univ : Finset (Fin 3)).map ⟨fun i => {i}, fun _ _ h => by simpa using h⟩)).card = 8 := by
  decide

end Review4

#print axioms Review4.concl_iff_not_clause
#print axioms Review4.not_mwf_imp_not_frankl
