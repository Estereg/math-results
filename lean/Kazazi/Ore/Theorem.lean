import Kazazi.Ore.Reduction
import Kazazi.KL.Main
import Kazazi.KL.ClassesOre

/-!
# The Ore-type strengthening of Conjecture 7.8 (PROOF.md §9.2; paper, Theorem `thm:main`)

* `keyLemmaOre : KeyLemmaOre`: the Key Lemma under Ore's condition, from the reduction of §5
  (`Kazazi.KL.reduce`, which uses no degree condition), the 84 classes (`classListOre`, complete by
  kernel evaluation) and the 84 kernel-checked Ore certificates (`Kazazi.KL.classListOre_valid`,
  via the sound Ore checker `Kazazi.Calc.checkOre_sound`).
* `kazazi_ore`: if `d(x) + d(y) ≥ n` for any two distinct non-adjacent vertices, any two
  Hamiltonian paths are connected by backbite moves.
* `kazazi_conjecture_7_8_of_ore`, `conjecture78_of_ore`: Conjecture 7.8 again, as a corollary.
  This proof uses the Ore certificates only, not the Dirac certificates of `Kazazi/KLCerts/`.
-/

namespace Kazazi

universe u

open Kazazi.Calc Kazazi.KL

theorem keyLemmaOre : KeyLemmaOre.{u} := by
  intro V _ F hF u v huv L R hnd hall hL hR hu hv A B a b hAB ha hb hlen hab E E' hE hE'
  obtain ⟨d, hk, he, hw, hc1, hc2, hwf, τ, d0, hτ, hX, hXp, hEf, hNEf, eX, eXp⟩ :=
    reduce huv hnd hall hL hR hu hv hAB ha hb hlen hab hE hE'
  have hmem : d ∈ classListOre :=
    classListOre_complete d.k hk d.e he d.w hw d.c1 hc1 d.c2 hc2 hwf
  have hcov := classListOre_covers d hmem
  have hval := classListOre_valid.{u} d hmem
  have hM := model_toWorld (gworld d) τ d0 hcov (fun q _ => hτ q) hX hXp hEf hNEf
  have h := hval V F hF _ hM
  rw [eval_xArr_toWorld, eval_xp_toWorld _ _ _ hcov, eX] at h
  rcases eXp with e1 | e1
  · rwa [e1] at h
  · rw [e1] at h
    exact h.trans (by simpa using reach_reverse (G := F) E'.reverse)

/-- **Ore-type strengthening of Conjecture 7.8** (PROOF.md §9.2; paper, Theorem `thm:main`): if
`G` is a simple graph on `n` vertices with `d(x) + d(y) ≥ n` for any two distinct non-adjacent
vertices `x, y`, any two Hamiltonian paths of `G` are connected by backbite moves. -/
theorem kazazi_ore (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y) →
    ∀ P Q, IsHamPath G P → IsHamPath G Q → Reach G P Q :=
  main_of_keyLemmaOre keyLemmaOre V G

/-- Conjecture 7.8 (same statement as `kazazi_conjecture_7_8`) as a corollary of `kazazi_ore`. -/
theorem kazazi_conjecture_7_8_of_ore :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, Fintype.card V ≤ 2 * G.degree v) →
      ∀ P Q : List V, IsHamPath G P → IsHamPath G Q → Reach G P Q := by
  intro V _ _ G _ hdeg
  exact kazazi_ore V G (fun x y _ _ => by have := hdeg x; have := hdeg y; omega)

theorem conjecture78_of_ore : Conjecture78.{u} := kazazi_conjecture_7_8_of_ore

end Kazazi
