import Kazazi.KL.Main
import Kazazi.KL.Classes

/-!
# Conjecture 7.8 of Kazazi: the final theorem

* `keyLemma : KeyLemma` — the Key Lemma of PROOF.md §3, from the reduction of §5
  (`Kazazi.KL.reduce`), the list of the 84 classes (complete by kernel evaluation) and the 84
  kernel-checked certificates (`Kazazi.KL.classList_valid`, via the sound checker
  `Kazazi.Calc.check_sound`).
* `kazazi_conjecture_7_8` — Conjecture 7.8, from `main_of_keyLemma`.
-/

namespace Kazazi

universe u

open Kazazi.Calc Kazazi.KL

theorem keyLemma : KeyLemma.{u} := by
  intro V _ F hF u v huv L R hnd hall hL hR hu hv A B a b hAB ha hb hlen hab E E' hE hE'
  obtain ⟨d, hk, he, hw, hc1, hc2, hwf, τ, d0, hτ, hX, hXp, hEf, hNEf, eX, eXp⟩ :=
    reduce huv hnd hall hL hR hu hv hAB ha hb hlen hab hE hE'
  have hmem : d ∈ classList := classList_complete d.k hk d.e he d.w hw d.c1 hc1 d.c2 hc2 hwf
  have hcov := classList_covers d hmem
  have hval := classList_valid.{u} d hmem
  have hM := model_toWorld (gworld d) τ d0 hcov (fun q _ => hτ q) hX hXp hEf hNEf
  have h := hval V F hF _ hM
  rw [eval_xArr_toWorld, eval_xp_toWorld _ _ _ hcov, eX] at h
  rcases eXp with e1 | e1
  · rwa [e1] at h
  · rw [e1] at h
    exact h.trans (by simpa using reach_reverse (G := F) E'.reverse)

/-- **Conjecture 7.8** (Kazazi, arXiv:2610.05068): if `G` is a simple graph on `n` vertices with
minimum degree at least `n/2`, any two Hamiltonian paths of `G` are connected by backbite moves. -/
theorem kazazi_conjecture_7_8 :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, Fintype.card V ≤ 2 * G.degree v) →
      ∀ P Q : List V, IsHamPath G P → IsHamPath G Q → Reach G P Q :=
  main_of_keyLemma keyLemma

end Kazazi
