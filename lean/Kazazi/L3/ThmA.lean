import Kazazi.KL.Main
import Kazazi.L3.ClassesA

/-!
# Theorem A of the paper (§10.2): the Key Lemma follows from `(L_3)` in every graph

`thmA`: let `F` be **any** graph and take a configuration of the Key Lemma (the hypotheses of
`KeyLemmaAt`, `Reduction.lean`: `P = L ++ R` with `u = last L`, `v = head R`, `u ≁ v`, the move
`P' = Aᴿ ++ B` with `p₁ ~ p_j`, exits `E` of `P` and `E'` of `P'`). Then there are Hamiltonian paths
`E = Z₀, …, Z_r = E'` of `F` with `r ≤ 3` and `d(Z_{i-1}, Z_i) ≤ 3`.

The proof is the reduction of §5 (`Kazazi.KL.reduce`, which uses no degree condition): every
configuration is a model of the class world of its class. The class list is complete
(`classListA_complete`), and every class world has a chain certificate (`tableA_ok`, the 88 chains
of Appendix A, kernel-checked). `keyLemmaAt_of_L3`: `(L_3)` in `F` implies the Key Lemma in `F`.
-/

namespace Kazazi

universe u

open Kazazi.Calc Kazazi.KL

variable {V : Type u} [Fintype V]

/-- **Theorem A** (paper, §10.2). No degree condition. -/
theorem thmA {F : SimpleGraph V} {u v : V} (huv : ¬ F.Adj u v) {L R : List V}
    (hnd : (L ++ R).Nodup) (hall : ∀ x, x ∈ L ++ R) (hL : L.IsChain F.Adj)
    (hR : R.IsChain F.Adj) (hu : L.getLast? = some u) (hv : R.head? = some v) {A B : List V}
    {a b : V} (hAB : L ++ R = A ++ B) (ha : A.head? = some a) (hb : B.head? = some b)
    (hlen : A.length ≠ L.length) (hab : F.Adj a b) {E E' : List V}
    (hE : ExitOf F u v (L ++ R) E) (hE' : ExitOf F u v (A.reverse ++ B) E') :
    ∃ r ≤ 3, DChain F 3 r E E' := by
  obtain ⟨d, hk, he, hw, hc1, hc2, hwf, τ, d0, hτ, hX, hXp, hEf, hNEf, eX, eXp⟩ :=
    reduce huv hnd hall hL hR hu hv hAB ha hb hlen hab hE hE'
  have hmem : d ∈ classListA := classListA_complete d.k hk d.e he d.w hw d.c1 hc1 d.c2 hc2 hwf
  have hcov := classListA_covers d hmem
  have hM := model_toWorld (gworld d) τ d0 hcov (fun q _ => hτ q) hX hXp hEf hNEf
  obtain ⟨r, hr, h⟩ := tableA_ok.{u} d hmem V F _ hM
  rw [eval_xArr_toWorld, eval_xp_toWorld _ _ _ hcov, eX] at h
  rcases eXp with e1 | e1
  · rw [e1] at h; exact ⟨r, hr, h⟩
  · rw [e1] at h
    obtain ⟨r', hr', h'⟩ := h.rev_end
    rw [List.reverse_reverse] at h'
    exact ⟨r', by omega, h'⟩

/-- `(L_3)` in a graph `F` implies the Key Lemma in `F` (any graph). -/
theorem keyLemmaAt_of_L3 {F : SimpleGraph V} (h3 : L3 F) : KeyLemmaAt F := by
  intro u v huv L R hnd hall hL hR hu hv A B a b hAB ha hb hlen hab E E' hE hE'
  obtain ⟨r, -, h⟩ := thmA huv hnd hall hL hR hu hv hAB ha hb hlen hab hE hE'
  exact h.reach h3

end Kazazi
