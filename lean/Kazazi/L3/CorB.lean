import Kazazi.L3.ThmA
import Kazazi.Ore.Reduction

/-!
# Corollary B of the paper (§10.3): the conjecture is equivalent to `(L_3)`

* `corB_dirac : Conjecture78 ↔ ∀ Dirac F, L3 F`;
* `corB_ore : ConjectureOre ↔ ∀ Ore F, L3 F`.

`←`: `(L_3)` in `F` gives the Key Lemma in `F` (`keyLemmaAt_of_L3`, Theorem A), and the induction
on non-edges of §4 (`main_of`) needs only the Key Lemma and Ore's condition in every graph of a
class closed under adding edges. `→`: if all Hamiltonian paths are connected, `(L_k)` holds for
every `k`. The `←` direction uses no `L3Cert` module; it uses only the Theorem A table (`thmA`) and the induction on non-edges.
-/

namespace Kazazi

universe u

/-- **Corollary B, Dirac form**: Conjecture 7.8 holds iff every graph with `δ ≥ n/2` satisfies
`(L_3)`. -/
theorem corB_dirac :
    Conjecture78.{u} ↔ ∀ (V : Type u) [Fintype V] (F : SimpleGraph V), Dirac F → L3 F := by
  constructor
  · intro h V _ F hF P Q hP hQ _
    classical
    exact h V F ((dirac_iff F).1 hF) P Q hP hQ
  · intro h V _ _ G _ hdeg P Q hP hQ
    exact main_of Dirac (fun _ _ _ hG => hG.mono le_sup_left) (fun _ hG => hG.ore)
      (fun G hG => keyLemmaAt_of_L3 (h V G hG)) _ G rfl ((dirac_iff G).2 hdeg) P Q hP hQ

/-- **Corollary B, Ore form**: the Ore-type theorem holds iff every graph satisfying Ore's
condition satisfies `(L_3)`. -/
theorem corB_ore :
    ConjectureOre.{u} ↔ ∀ (V : Type u) [Fintype V] (F : SimpleGraph V), Ore F → L3 F := by
  constructor
  · intro h V _ F hF P Q hP hQ _
    classical
    exact h V F ((ore_iff F).1 hF) P Q hP hQ
  · intro h V _ _ G _ hdeg P Q hP hQ
    exact main_of Ore (fun _ _ _ hG => hG.mono le_sup_left) (fun _ hG => hG)
      (fun G hG => keyLemmaAt_of_L3 (h V G hG)) _ G rfl ((ore_iff G).2 hdeg) P Q hP hQ

end Kazazi
