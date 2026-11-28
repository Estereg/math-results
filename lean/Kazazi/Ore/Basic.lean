import Kazazi.Lemma1

/-!
# Ore's condition and Lemma 1′ (PROOF.md §9.2)

`Ore F`: `d(x) + d(y) ≥ n` for any two distinct non-adjacent vertices `x, y` (stated with
`Set.ncard`, like `Dirac`; `ore_iff` relates it to `SimpleGraph.degree`).

* `lemma1_sum`: Lemma 1 for one pair `c, c'` with `d(c) + d(c') ≥ n`. This is all the proof of
  Lemma 1 uses. (`Kazazi.lemma1` is the case `δ ≥ n/2`; it is kept as it is in `Lemma1.lean` so that
  the Dirac certificate modules, which import it, need no rebuild.)
* `lemma1_ore` (Lemma 1′): the conclusion of Lemma 1 for distinct non-adjacent `c, c'` under Ore.
* `Ore.mono`: adding edges preserves Ore's condition. `Dirac.ore`: `δ ≥ n/2` implies Ore.
* `four_le_card_ore`: Ore and a non-edge force `n ≥ 4`.
-/

namespace Kazazi

universe u

variable {V : Type u} [Fintype V]

/-- Ore's condition: `n ≤ d(x) + d(y)` for distinct non-adjacent `x, y`. -/
def Ore (F : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → ¬ F.Adj x y →
    Fintype.card V ≤ (F.neighborSet x).ncard + (F.neighborSet y).ncard

theorem ore_iff (F : SimpleGraph V) [DecidableRel F.Adj] :
    Ore F ↔ ∀ x y, x ≠ y → ¬ F.Adj x y → Fintype.card V ≤ F.degree x + F.degree y := by
  simp only [Ore, ncard_neighborSet]

theorem Dirac.ore {F : SimpleGraph V} (hF : Dirac F) : Ore F := fun x y _ _ => by
  have := hF x; have := hF y; omega

theorem Ore.mono {F H : SimpleGraph V} (h : F ≤ H) (hF : Ore F) : Ore H := fun x y hxy hH =>
  (hF x y hxy (fun hF' => hH (h hF'))).trans
    (Nat.add_le_add (Set.ncard_le_ncard (fun _ hz => h hz)) (Set.ncard_le_ncard (fun _ hz => h hz)))

/-- **Lemma 1** for one pair `c, c'` with `d(c) + d(c') ≥ n` (the proof of PROOF.md §1 uses nothing
else). -/
theorem lemma1_sum [DecidableEq V] (F : SimpleGraph V) {c c' : V}
    (hsum : Fintype.card V ≤ (F.neighborSet c).ncard + (F.neighborSet c').ncard) (Y : List V)
    (hnd : Y.Nodup) (hall : ∀ x, x ∈ Y) (hne : Y ≠ []) :
    (∃ y, Y.head? = some y ∧ F.Adj c y) ∨ (∃ y, Y.getLast? = some y ∧ F.Adj c' y) ∨
      ∃ L1 a b L2, Y = L1 ++ a :: b :: L2 ∧ F.Adj c' a ∧ F.Adj c b := by
  classical
  by_contra hcon
  simp only [not_or, not_exists, not_and] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hcount := count_pairs (F.Adj c) (F.Adj c') Y (fun L1 a b L2 hY ⟨ha, hb⟩ =>
    h3 L1 a b L2 hY ha hb)
  obtain ⟨y0, Yt, rfl⟩ : ∃ y0 Yt, Y = y0 :: Yt := by
    cases Y with
    | nil => exact absurd rfl hne
    | cons a l => exact ⟨a, l, rfl⟩
  have hc : (y0 :: Yt).countP (fun x => decide (F.Adj c x)) =
      Yt.countP (fun x => decide (F.Adj c x)) := by
    rw [List.countP_cons]; simp [h1 y0 rfl]
  have hlast := List.dropLast_append_getLast hne
  have hc' : (y0 :: Yt).countP (fun x => decide (F.Adj c' x)) =
      (y0 :: Yt).dropLast.countP (fun x => decide (F.Adj c' x)) := by
    conv_lhs => rw [← hlast]
    rw [List.countP_append]
    simp [h2 _ (List.getLast?_eq_some_getLast hne)]
  have ec := countP_eq_ncard _ hnd hall (F.Adj c)
  have ec' := countP_eq_ncard _ hnd hall (F.Adj c')
  have hn := length_eq_card _ hnd hall
  change Fintype.card V ≤ {x | F.Adj c x}.ncard + {x | F.Adj c' x}.ncard at hsum
  simp only [List.tail_cons, List.length_cons] at hcount hn
  omega

/-- **Lemma 1′** (PROOF.md §9.2): Lemma 1 under Ore's condition, for distinct non-adjacent
`c, c'`. -/
theorem lemma1_ore [DecidableEq V] (F : SimpleGraph V) (hF : Ore F) {c c' : V} (hcc : c ≠ c')
    (hnadj : ¬ F.Adj c c') (Y : List V) (hnd : Y.Nodup) (hall : ∀ x, x ∈ Y) (hne : Y ≠ []) :
    (∃ y, Y.head? = some y ∧ F.Adj c y) ∨ (∃ y, Y.getLast? = some y ∧ F.Adj c' y) ∨
      ∃ L1 a b L2, Y = L1 ++ a :: b :: L2 ∧ F.Adj c' a ∧ F.Adj c b :=
  lemma1_sum F (hF c c' hcc hnadj) Y hnd hall hne

/-- Ore's condition and a non-edge force `n ≥ 4`. -/
theorem four_le_card_ore {F : SimpleGraph V} {u v : V} (hF : Ore F) (hne : u ≠ v)
    (huv : ¬ F.Adj u v) : 4 ≤ Fintype.card V := by
  have hsub : ∀ {x : V}, F.neighborSet x ⊆ ({u, v} : Set V)ᶜ →
      (F.neighborSet x).ncard ≤ Fintype.card V - 2 := by
    intro x h1
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    rwa [Set.ncard_compl _ (Set.toFinite _), Set.ncard_pair hne, Nat.card_eq_fintype_card] at h2
  have hu : (F.neighborSet u).ncard ≤ Fintype.card V - 2 := hsub (by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨(F.ne_of_adj hx).symm, fun h => huv (h ▸ hx)⟩)
  have hv : (F.neighborSet v).ncard ≤ Fintype.card V - 2 := hsub (by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => huv (h ▸ hx).symm, (F.ne_of_adj hx).symm⟩)
  have h3 : 1 < Fintype.card V := Fintype.one_lt_card_iff.2 ⟨u, v, hne⟩
  have := hF u v hne huv
  omega

end Kazazi
