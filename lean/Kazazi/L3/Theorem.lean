import Kazazi.L3.CorB
import Kazazi.L3Cert.Step1.Index
import Kazazi.L3Cert.Step2D.Index
import Kazazi.L3Cert.Step3D.Index
import Kazazi.L3Cert.Step2O.Index
import Kazazi.L3Cert.Step3O.Index

/-!
# Theorem C of the paper (§10.4) and the third proof of Conjecture 7.8 and of the Ore form

* `lk_one`: **(i)** every graph satisfies `(L_1)` (`lk_zero` and the move certificates of
  `L3Cert/Step1`; no degree condition).
* `l2_of_l1_dirac`, `l3_of_l2_dirac`: **(ii)** in a graph with `δ ≥ n/2`, `(L_1) ⇒ (L_2)` and
  `(L_2) ⇒ (L_3)` (certificates `L3Cert/Step2D`, `L3Cert/Step3D`, Lemma-1 splits).
* `l2_of_l1_ore`, `l3_of_l2_ore`: **(iii)** the same under Ore's condition (certificates
  `L3Cert/Step2O`, `L3Cert/Step3O`, Ore splits: Lemma 1 only for distinct non-adjacent pairs).
* `l3_dirac`, `l3_ore`: every Dirac graph and every Ore graph satisfies `(L_3)`.
* `kazazi_conjecture_7_8_via_L3`, `kazazi_ore_via_L3`: Conjecture 7.8 and the Ore-type theorem,
  from Corollary B (`corB_dirac`, `corB_ore`). This proof uses none of the certificates of
  `Kazazi/KLCerts/` or `Kazazi/KLCertsOre/`, and it does not import `Kazazi.KL.Classes` or
  `Kazazi.KL.ClassesOre`.
-/

namespace Kazazi

universe u

open Kazazi.Calc

variable {V : Type u} [Fintype V]

/-- **Theorem C (i)**: every graph satisfies `(L_1)`. -/
theorem lk_one (F : SimpleGraph V) : Lk F 1 :=
  lk_succ .none 0 L3Cert.Step1.step trivial (lk_zero F)

/-- **Theorem C (ii)**, first step. -/
theorem l2_of_l1_dirac {F : SimpleGraph V} (hF : Dirac F) (h1 : Lk F 1) : Lk F 2 :=
  lk_succ .dirac 1 L3Cert.Step2D.step hF h1

/-- **Theorem C (ii)**, second step. -/
theorem l3_of_l2_dirac {F : SimpleGraph V} (hF : Dirac F) (h2 : Lk F 2) : L3 F :=
  lk_succ .dirac 2 L3Cert.Step3D.step hF h2

/-- **Theorem C (iii)**, first step. -/
theorem l2_of_l1_ore {F : SimpleGraph V} (hF : Ore F) (h1 : Lk F 1) : Lk F 2 :=
  lk_succ .ore 1 L3Cert.Step2O.step hF h1

/-- **Theorem C (iii)**, second step. -/
theorem l3_of_l2_ore {F : SimpleGraph V} (hF : Ore F) (h2 : Lk F 2) : L3 F :=
  lk_succ .ore 2 L3Cert.Step3O.step hF h2

/-- Every graph with `δ ≥ n/2` satisfies `(L_3)`. -/
theorem l3_dirac {F : SimpleGraph V} (hF : Dirac F) : L3 F :=
  l3_of_l2_dirac hF (l2_of_l1_dirac hF (lk_one F))

/-- Every graph satisfying Ore's condition satisfies `(L_3)`. -/
theorem l3_ore {F : SimpleGraph V} (hF : Ore F) : L3 F :=
  l3_of_l2_ore hF (l2_of_l1_ore hF (lk_one F))

/-- **Conjecture 7.8** (Kazazi), third proof: Theorem C gives `(L_3)` for every graph with
`δ ≥ n/2`, and Corollary B turns it into the conjecture. -/
theorem kazazi_conjecture_7_8_via_L3 :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, Fintype.card V ≤ 2 * G.degree v) →
      ∀ P Q : List V, IsHamPath G P → IsHamPath G Q → Reach G P Q :=
  corB_dirac.2 (fun _ _ _ hF => l3_dirac hF)

/-- **The Ore-type theorem**, second proof: Theorem C gives `(L_3)` for every Ore graph, and
Corollary B turns it into the theorem. -/
theorem kazazi_ore_via_L3 (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y) →
    ∀ P Q, IsHamPath G P → IsHamPath G Q → Reach G P Q :=
  corB_ore.2 (fun _ _ _ hF => l3_ore hF) V G

end Kazazi
