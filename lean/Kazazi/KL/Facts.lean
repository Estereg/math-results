import Kazazi.KL.Pieces

/-!
# Exit facts and lengths of prefixes of words
-/

namespace Kazazi.KL

open Kazazi.Calc

universe u

variable {V : Type u} (τ : Nat → List V)

theorem peval_take_drop (Z : List Item) (t : Nat) :
    peval τ Z = peval τ (Z.take t) ++ peval τ (Z.drop t) := by
  rw [← peval_append, List.take_append_drop]

theorem len_take_mono (Z : List Item) {i j : Nat} (hij : i ≤ j) :
    (peval τ (Z.take i)).length ≤ (peval τ (Z.take j)).length := by
  have : Z.take j = Z.take i ++ (Z.drop i).take (j - i) := by
    rw [← List.take_add]; congr 1; omega
  rw [this, peval_append, List.length_append]; omega

theorem len_take_strict (hτ : ∀ p : Item, pe τ p ≠ []) (Z : List Item) {i j : Nat} (hij : i < j)
    (hj : j ≤ Z.length) :
    (peval τ (Z.take i)).length < (peval τ (Z.take j)).length := by
  have : Z.take j = Z.take i ++ (Z.drop i).take (j - i) := by
    rw [← List.take_add]; congr 1; omega
  rw [this, peval_append, List.length_append]
  have hne : (Z.drop i).take (j - i) ≠ [] := by
    apply List.ne_nil_of_length_pos; simp; omega
  obtain ⟨p, s, hps⟩ := List.exists_cons_of_ne_nil hne
  rw [hps, peval_cons, List.length_append]
  have := List.length_pos_iff.2 (hτ p)
  omega

theorem len_take_min (Z : List Item) (i j : Nat) :
    (peval τ (Z.take (min i j))).length =
      min (peval τ (Z.take i)).length (peval τ (Z.take j)).length := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, min_eq_left (len_take_mono τ Z h)]
  · rw [min_eq_right h, min_eq_right (len_take_mono τ Z h)]

theorem len_take_max (Z : List Item) (i j : Nat) :
    (peval τ (Z.take (max i j))).length =
      max (peval τ (Z.take i)).length (peval τ (Z.take j)).length := by
  rcases le_total i j with h | h
  · rw [max_eq_right h, max_eq_right (len_take_mono τ Z h)]
  · rw [max_eq_left h, max_eq_left (len_take_mono τ Z h)]

theorem mem_exitFacts {Z : List Item} {c μ : Nat} {x y : Atom} {pr : Atom × Atom}
    (h : pr ∈ exitFacts Z c μ x y) :
    (c < μ ∧ ∃ hc : c < Z.length, pr = (y, fstA Z[c])) ∨
    (c < μ ∧ 0 < c ∧ ∃ hc : c - 1 < Z.length, pr = (x, lstA Z[c - 1])) ∨
    (μ ≤ c ∧ ∃ hc : c - 1 < Z.length, pr = (x, lstA Z[c - 1])) ∨
    (μ ≤ c ∧ ∃ hc : c < Z.length, pr = (y, fstA Z[c])) := by
  unfold exitFacts at h
  split at h
  · rename_i hlt
    rcases List.mem_append.1 h with h | h
    · left; refine ⟨hlt, ?_⟩
      cases hz : Z[c]? with
      | none => simp [hz] at h
      | some p =>
        simp only [hz, List.mem_singleton] at h
        obtain ⟨hc, hp⟩ := List.getElem?_eq_some_iff.1 hz
        exact ⟨hc, by rw [h, hp]⟩
    · right; left
      split at h
      · simp at h
      · rename_i hc0
        refine ⟨hlt, by omega, ?_⟩
        cases hz : Z[c - 1]? with
        | none => simp [hz] at h
        | some p =>
          simp only [hz, List.mem_singleton] at h
          obtain ⟨hc, hp⟩ := List.getElem?_eq_some_iff.1 hz
          exact ⟨hc, by rw [h, hp]⟩
  · rename_i hge
    rcases List.mem_append.1 h with h | h
    · right; right; left; refine ⟨by omega, ?_⟩
      cases hz : Z[c - 1]? with
      | none => simp [hz] at h
      | some p =>
        simp only [hz, List.mem_singleton] at h
        obtain ⟨hc, hp⟩ := List.getElem?_eq_some_iff.1 hz
        exact ⟨hc, by rw [h, hp]⟩
    · right; right; right; refine ⟨by omega, ?_⟩
      cases hz : Z[c]? with
      | none => simp [hz] at h
      | some p =>
        simp only [hz, List.mem_singleton] at h
        obtain ⟨hc, hp⟩ := List.getElem?_eq_some_iff.1 hz
        exact ⟨hc, by rw [h, hp]⟩

/-- the exit facts hold for an exit given by an aligned decomposition -/
theorem exitFacts_sound {F : SimpleGraph V} (d0 : V) (hτ : ∀ p : Item, pe τ p ≠ [])
    (Z : List Item) (c μ : Nat) (hc : c ≤ Z.length) (hμ : μ ≤ Z.length) (hcμ : c ≠ μ)
    (xA yA : Atom) (x y : V) (hxA : patom τ d0 xA = x) (hyA : patom τ d0 yA = y)
    (X M Y : List V) (hQ : peval τ Z = X ++ M ++ Y)
    (hX : X.length = (peval τ (Z.take (min c μ))).length)
    (hXM : (X ++ M).length = (peval τ (Z.take (max c μ))).length)
    (h1 : c < μ → (∀ z ∈ X.getLast?, F.Adj x z) ∧ (∀ z ∈ M.head?, F.Adj y z))
    (h2 : μ < c → (∀ z ∈ M.getLast?, F.Adj x z) ∧ (∀ z ∈ Y.head?, F.Adj y z)) :
    ∀ pr ∈ exitFacts Z c μ xA yA, F.Adj (patom τ d0 pr.1) (patom τ d0 pr.2) := by
  intro pr hpr
  rcases lt_or_gt_of_ne hcμ with hlt | hgt
  · -- `c < μ`
    rw [min_eq_left hlt.le] at hX; rw [max_eq_right hlt.le] at hXM
    have e0 := peval_take_drop τ Z c
    rw [hQ, List.append_assoc] at e0
    obtain ⟨eX, eMY⟩ := List.append_inj e0 hX
    have hstr := len_take_strict τ hτ Z hlt hμ
    have hM : M ≠ [] := by
      intro h; rw [h] at hXM; simp at hXM; omega
    obtain ⟨h1a, h1b⟩ := h1 hlt
    rcases mem_exitFacts hpr with ⟨-, hcz, rfl⟩ | ⟨-, hc0, hcz, rfl⟩ | ⟨hge, -⟩ | ⟨hge, -⟩
    · have hh := head_peval_drop τ hτ d0 Z c hcz
      rw [← eMY, List.head?_append_of_ne_nil _ hM] at hh
      simp only [hyA]
      exact h1b _ hh
    · have hh := last_peval_take τ hτ d0 Z c hc0 hc
      rw [← eX] at hh
      simp only [hxA]
      exact h1a _ hh
    · omega
    · omega
  · -- `c > μ`
    rw [min_eq_right hgt.le] at hX; rw [max_eq_left hgt.le] at hXM
    have e0 := peval_take_drop τ Z c
    rw [hQ] at e0
    obtain ⟨eXM, eY⟩ := List.append_inj e0 hXM
    have e1 := peval_take_drop τ Z μ
    rw [hQ, List.append_assoc] at e1
    obtain ⟨eX, -⟩ := List.append_inj e1 hX
    have hstr := len_take_strict τ hτ Z hgt hc
    have hM : M ≠ [] := by
      intro h; rw [h] at hXM; simp at hXM; omega
    obtain ⟨h2a, h2b⟩ := h2 hgt
    rcases mem_exitFacts hpr with ⟨hlt, -⟩ | ⟨hlt, -⟩ | ⟨-, hcz, rfl⟩ | ⟨-, hcz, rfl⟩
    · omega
    · omega
    · have hh := last_peval_take τ hτ d0 Z c (by omega) hc
      rw [← eXM, List.getLast?_append_of_ne_nil _ hM] at hh
      simp only [hxA]
      exact h2a _ hh
    · have hh := head_peval_drop τ hτ d0 Z c hcz
      rw [← eY] at hh
      simp only [hyA]
      exact h2b _ hh

end Kazazi.KL
