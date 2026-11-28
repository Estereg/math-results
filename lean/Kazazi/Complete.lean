import Kazazi.Basic

/-!
# Lemma 2 of PROOF.md: `R(Kₙ)` is connected

Proved for any graph in which all distinct vertices are adjacent, by the "longest common prefix"
argument of PROOF.md: `reach_append_perm` moves the next target vertex to the front of the
unfinished suffix with at most two backbites (or one reversal).
-/

namespace Kazazi

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem ne_of_nodup_append {l₁ l₂ : List V} (h : (l₁ ++ l₂).Nodup) {a b : V} (ha : a ∈ l₁)
    (hb : b ∈ l₂) : a ≠ b :=
  (List.nodup_append.1 h).2.2 a ha b hb

/-- Move `z` to the front of the suffix: `A ++ (Y₁ ++ z :: Y₂) ≈ A ++ z :: W` with `W ~ Y₁ ++ Y₂`. -/
theorem move_front (hG : ∀ x y, x ≠ y → G.Adj x y) (A Y₁ Y₂ : List V) (z : V)
    (hnd : (A ++ (Y₁ ++ z :: Y₂)).Nodup) :
    ∃ W : List V, W.Perm (Y₁ ++ Y₂) ∧ Reach G (A ++ (Y₁ ++ z :: Y₂)) (A ++ z :: W) := by
  rcases Y₁ with _ | ⟨y, Y₁'⟩
  · exact ⟨Y₂, List.Perm.refl _, by simp only [List.nil_append]; exact Reach.rfl'⟩
  set Y₁ := y :: Y₁' with hY₁
  rcases A.eq_nil_or_concat with rfl | ⟨A', a, rfl⟩
  · -- no fixed prefix
    rcases Y₂ with _ | ⟨w, Y₂'⟩
    · refine ⟨Y₁.reverse, by simp, ?_⟩
      have := reach_reverse (G := G) (Y₁ ++ [z])
      simp only [List.nil_append, List.reverse_append] at this ⊢
      exact this
    · refine ⟨Y₁.reverse ++ w :: Y₂', (List.reverse_perm Y₁).append_right _, ?_⟩
      have hyw : y ≠ w := by
        simp only [List.nil_append] at hnd
        exact ne_of_nodup_append (l₁ := Y₁ ++ [z]) (l₂ := w :: Y₂') (by simpa using hnd)
          (by simp [hY₁]) (by simp)
      have := front_block (G := G) (Y₁ ++ [z]) (w :: Y₂') y w (by simp [hY₁])
        (by simp [hY₁]) (by simp) (hG _ _ hyw)
      simpa using this.reach
  · -- step 1: bring `z` to the end of the suffix
    simp only [List.concat_eq_append] at hnd ⊢
    have step1 : Reach G (A' ++ [a] ++ (Y₁ ++ z :: Y₂)) (A' ++ [a] ++ (Y₁ ++ Y₂.reverse ++ [z])) := by
      rcases Y₂.eq_nil_or_concat with rfl | ⟨Y₂', w, rfl⟩
      · simpa using Reach.rfl'
      · obtain ⟨yl, hyl⟩ : ∃ yl, Y₁.getLast? = some yl := ⟨_, List.getLast?_eq_some_getLast (by simp [hY₁])⟩
        have hne : w ≠ yl := by
          have h' : ((A' ++ [a] ++ Y₁) ++ (z :: (Y₂' ++ [w]))).Nodup := by simpa using hnd
          exact (ne_of_nodup_append h' (by simp [List.mem_of_getLast? hyl]) (by simp)).symm
        have := back_block (G := G) (A' ++ [a] ++ Y₁) (z :: (Y₂' ++ [w])) yl w (by simp)
          (by rw [List.getLast?_append, hyl]; rfl)
          (List.getLast?_eq_some_iff.2 ⟨z :: Y₂', rfl⟩) (hG _ _ hne)
        simpa using this.reach
    -- step 2: reverse the whole suffix, which now ends in `z`
    have hza : z ≠ a := by
      have h' : ((A' ++ [a]) ++ (Y₁ ++ z :: Y₂)).Nodup := hnd
      exact (ne_of_nodup_append h' (by simp) (by simp)).symm
    have step2 := back_block (G := G) (A' ++ [a]) (Y₁ ++ Y₂.reverse ++ [z]) a z (by simp [hY₁]; omega)
      (by simp) (by simp) (hG _ _ hza)
    refine ⟨Y₂ ++ Y₁.reverse, ?_, step1.trans ?_⟩
    · exact (List.perm_append_comm.trans ((List.reverse_perm Y₁).append_right Y₂))
    · simpa using step2.reach

theorem reach_append_perm (hG : ∀ x y, x ≠ y → G.Adj x y) :
    ∀ (n : ℕ) (A Y Z : List V), Y.length = n → (A ++ Y).Nodup → Y.Perm Z →
      Reach G (A ++ Y) (A ++ Z) := by
  intro n
  induction n with
  | zero =>
    intro A Y Z hl _ hp
    rw [List.length_eq_zero_iff] at hl; subst hl
    rw [List.nil_perm.1 hp]
    exact Reach.rfl'
  | succ n ih =>
    intro A Y Z hl hnd hp
    rcases Z with _ | ⟨z, Z'⟩
    · rw [List.perm_nil] at hp; subst hp; simp at hl
    obtain ⟨Y₁, Y₂, rfl⟩ := List.append_of_mem (hp.symm.subset (List.mem_cons_self))
    obtain ⟨W, hW, hreach⟩ := move_front hG A Y₁ Y₂ z hnd
    have hp' : (Y₁ ++ Y₂).Perm Z' := (List.perm_middle.symm.trans hp).cons_inv
    have hnd' : (A ++ [z] ++ W).Nodup := by
      have := (Reach.perm hreach).nodup_iff.1 hnd
      simpa using this
    have hlW : W.length = n := by
      have := hW.length_eq; simp at hl this; omega
    have := ih (A ++ [z]) W Z' hlW hnd' (hW.trans hp')
    exact hreach.trans (by simpa using this)

/-- **Lemma 2**: if all distinct vertices are adjacent, `R(G)` is connected. -/
theorem lemma2 [Fintype V] (hG : ∀ x y, x ≠ y → G.Adj x y) (P Q : List V) (hP : IsHamPath G P)
    (hQ : IsHamPath G Q) : Reach G P Q := by
  have hp : P.Perm Q := (List.perm_ext_iff_of_nodup hP.1 hQ.1).2 (fun x => by simp [hP.2.1 x, hQ.2.1 x])
  simpa using reach_append_perm hG P.length [] P Q rfl (by simpa using hP.1) hp

end Kazazi
