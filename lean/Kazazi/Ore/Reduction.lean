import Kazazi.Reduction

/-!
# §4 under Ore's condition (PROOF.md §9.2)

* `KeyLemmaOre`: the Key Lemma (`KeyLemma` of `Reduction.lean`) with Ore's condition in place of
  `δ(F) ≥ n/2`.
* `main_ore`: the induction on the number of non-edges, the instance `C = Ore` of `main_of`.
  Ore's condition is preserved when an edge is added (`Ore.mono`); the induction goes from `G` to
  `G + xy`, i.e. towards `K_n`, so this is the direction needed.
* `ConjectureOre` and `main_of_keyLemmaOre : KeyLemmaOre → ConjectureOre`.
-/

namespace Kazazi

universe u

/-- **Key Lemma** (PROOF.md §3) for `F` with Ore's condition. Same statement as `KeyLemma`. -/
def KeyLemmaOre : Prop :=
  ∀ (V : Type u) [Fintype V] (F : SimpleGraph V), Ore F →
    ∀ (u v : V), ¬ F.Adj u v → ∀ (L R : List V),
      (L ++ R).Nodup → (∀ x, x ∈ L ++ R) → L.IsChain F.Adj → R.IsChain F.Adj →
      L.getLast? = some u → R.head? = some v →
      ∀ (A B : List V) (a b : V), L ++ R = A ++ B → A.head? = some a → B.head? = some b →
        A.length ≠ L.length → F.Adj a b →
        ∀ E E' : List V, ExitOf F u v (L ++ R) E → ExitOf F u v (A.reverse ++ B) E' →
          Reach F E E'

/-- The Ore-type theorem of PROOF.md §9.2: if `d(x) + d(y) ≥ n` for any two distinct
non-adjacent vertices, any two Hamiltonian paths are connected by backbite moves. -/
def ConjectureOre : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y) →
    ∀ P Q : List V, IsHamPath G P → IsHamPath G Q → Reach G P Q

set_option linter.unusedSectionVars false

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem KeyLemmaOre.at (hKL : KeyLemmaOre.{u}) {F : SimpleGraph V} (hF : Ore F) :
    KeyLemmaAt F := hKL V F hF

/-- PROOF.md §4 (induction on the number of non-edges) under Ore's condition. -/
theorem main_ore (hKL : KeyLemmaOre.{u}) :
    ∀ (n : ℕ) (G : SimpleGraph V), (nonEdges G).card = n → Ore G →
      ∀ P Q, IsHamPath G P → IsHamPath G Q → Reach G P Q :=
  main_of Ore (fun _ _ _ hG => hG.mono le_sup_left) (fun _ hG => hG) (fun _ hG => hKL.at hG)

/-- **The Ore-type theorem follows from the Key Lemma under Ore's condition.** -/
theorem main_of_keyLemmaOre (hKL : KeyLemmaOre.{u}) : ConjectureOre.{u} := by
  intro V _ _ G _ hdeg P Q hP hQ
  exact main_ore hKL _ G rfl ((ore_iff G).2 hdeg) P Q hP hQ

end Kazazi
