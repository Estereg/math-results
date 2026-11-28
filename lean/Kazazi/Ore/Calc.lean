import Kazazi.Calc.Check
import Kazazi.Ore.Basic

/-!
# The calculus under Ore's condition (PROOF.md §9.2)

`ValidOre W`: in every model of `W` in a graph `F` satisfying Ore's condition, `X ≈_F X'`.

The leaf rule and the naming rule do not use any degree condition; their Ore soundness is the
same proof as for `Valid` (`checkLeaf_soundOre`, `name_sound`). The only change is the split rule.

* `l1_sound_sum`: the Lemma-1 split of `Split.lean` for one pair of atoms `c, c'` whose vertices
  satisfy `d(c) + d(c') ≥ n` (the proof of `l1_sound` with `lemma1_sum` in place of `lemma1`).
* **Ore split** (`oreChildren W Y c c'`, Lemma 1′): for atoms `c, c'` of two *different* items,
  the children are `W + (c ~ c')` and the Lemma-1 children of `W + (c ≁ c')`. Atoms of different
  items are different vertices (`atom_ne`), so in the second case Ore's condition gives
  `d(c) + d(c') ≥ n` and Lemma 1 applies (`ore_sound`).
* `checkOre` (same certificates `Cert` as `check`; a `.split` node is read as an Ore split) and
  `checkOre_sound`; naming trees `checkNOre_valid` (same Boolean `checkN`).
-/

namespace Kazazi.Calc

universe u

set_option linter.unusedSectionVars false

/-- The claim of a world under Ore's condition: `X ≈_F X'` in every model. -/
def ValidOre (W : World) : Prop :=
  ∀ (V : Type u) [Fintype V] (F : SimpleGraph V), Ore F → ∀ σ : Asg V, Model F W σ →
    Reach F (σ.eval W W.xArr) (σ.eval W W.xp)

variable {V : Type u} [Fintype V] {F : SimpleGraph V} {W : World} {σ : Asg V}

theorem checkLeaf_soundOre {m1 m2 : List Mv} (h : checkLeaf W m1 m2 = true) : ValidOre.{u} W := by
  intro V _ F _ σ hM
  unfold checkLeaf at h
  split at h
  · rename_i r1 r2 h1 h2
    have e1 := runMvs_sound hM hM.hX h1
    have e2 := runMvs_sound hM hM.hXp h2
    have e2' := e2.symm hM.hXp.2.2
    simp only [Bool.or_eq_true, arrEq_iff] at h
    rcases h with rfl | rfl
    · exact e1.trans e2'
    · rw [Asg.eval_revArr] at e1
      exact e1.trans ((reach_reverse' _).trans e2')
  · simp at h

theorem l1_sound_sum (hM : Model F W σ) {Y : List Item} {c c' : Atom}
    (hsum : Fintype.card V ≤
      (F.neighborSet (σ.atom W c)).ncard + (F.neighborSet (σ.atom W c')).ncard)
    (hY : isArr W Y = true) (hYne : Y ≠ []) : Refines F W σ (l1Children W Y c c') := by
  classical
  obtain ⟨f, hf⟩ : ∃ f, Y.head? = some f := ⟨_, List.head?_eq_some_head hYne⟩
  obtain ⟨l, hl⟩ : ∃ l, Y.getLast? = some l := ⟨_, List.getLast?_eq_some_getLast hYne⟩
  have hperm := σ.eval_perm W (isArr_perm hY)
  have hnd : (σ.eval W Y).Nodup := hperm.nodup_iff.2 hM.hX.1
  have hall : ∀ x, x ∈ σ.eval W Y := fun x => hperm.mem_iff.2 (hM.hX.2.1 x)
  have hhead : (σ.eval W Y).head? = some (σ.atom W (W.firstAtom f)) := by
    obtain ⟨Y', rfl⟩ := List.head?_eq_some_iff.1 hf; exact eval_head hM
  have hlast : (σ.eval W Y).getLast? = some (σ.atom W (W.lastAtom l)) := eval_last hM hl
  have hch : l1Children W Y c c' = [W.addE [(c, W.firstAtom f)], W.addE [(c', W.lastAtom l)]] ++
      (pairsOf Y).map (gammaJ W c c' f l) ++
      (Y.filter (fun p => W.isSeg p.1)).map (insideChild W Y c c') := by
    simp [l1Children, hf, hl]
  rw [Refines, hch]
  by_cases hα : F.Adj (σ.atom W c) (σ.atom W (W.firstAtom f))
  · exact ⟨W.addE [(c, W.firstAtom f)], by simp, σ, model_addE hM (by simpa using hα), rfl, rfl⟩
  by_cases hβ : F.Adj (σ.atom W c') (σ.atom W (W.lastAtom l))
  · exact ⟨W.addE [(c', W.lastAtom l)], by simp, σ, model_addE hM (by simpa using hβ), rfl, rfl⟩
  have hYne' : σ.eval W Y ≠ [] := eval_ne_nil hM hYne
  rcases lemma1_sum F hsum _ hnd hall hYne' with ⟨y, hy, h⟩ | ⟨y, hy, h⟩ |
    ⟨L1, a, b, L2, hsplit, hc'a, hcb⟩
  · rw [hhead] at hy; cases hy; exact absurd h hα
  · rw [hlast] at hy; cases hy; exact absurd h hβ
  have hNE : ∀ p ∈ [(c, W.firstAtom f), (c', W.lastAtom l)],
      ¬ F.Adj (σ.atom W p.1) (σ.atom W p.2) := by simp [hα, hβ]
  rcases flatMap_pair (σ.evalItem W) (Asg.evalItem_ne hM) Y L1 a b L2 hsplit with
    ⟨s1, p, q, s2, hY', hp, hq⟩ | ⟨p, hp, M1, M2, hpM⟩
  · -- junction
    refine ⟨gammaJ W c c' f l (p, q), ?_, σ, ?_, rfl, rfl⟩
    · simp only [List.mem_append, List.mem_map]
      left; right; exact ⟨(p, q), hY' ▸ mem_pairsOf, rfl⟩
    · refine model_addNE (model_addE hM ?_) hNE
      rw [Asg.evalItem_last hM p] at hp; rw [Asg.evalItem_head hM q] at hq
      cases hp; cases hq
      simp [hc'a, hcb]
  · -- inside the segment `p`
    have hseg : W.isSeg p.1 = true := by
      by_contra hs
      have : σ.evalItem W p = [σ.pt p.1] := by
        unfold Asg.evalItem Asg.item; simp [hs]
      rw [this] at hpM
      have := congrArg List.length hpM; simp at this; omega
    have hi : p.1 < W.size := by
      have := (isArr_perm hY).subset (List.mem_map_of_mem (f := Prod.fst) hp)
      simpa [World.xArr] using this
    obtain ⟨i, d⟩ := p
    -- the two parts, forward
    let pl : List (List V) := if d then [M2.reverse ++ [b], a :: M1.reverse] else [M1 ++ [a], b :: M2]
    have hsgi : σ.item W i = σ.sg i := by unfold Asg.item; simp only at hseg; rw [hseg]; rfl
    have h : PartsOK W σ i [true, true] pl := by
      refine ⟨hi, hseg, by cases d <;> simp [pl], by simp, ?_, ?_, ?_⟩
      · intro t ht; cases d <;> rcases t with _ | _ | t <;> simp [pl] at ht ⊢
      · intro t ht hb; cases d <;> rcases t with _ | _ | t <;> simp [pl] at ht hb ⊢
      · unfold Asg.evalItem at hpM
        rw [hsgi] at hpM
        cases d
        · simp only [Bool.false_eq_true, ↓reduceIte] at hpM; simp [pl, hpM]
        · simp only [↓reduceIte] at hpM
          have : σ.sg i = (M1 ++ a :: b :: M2).reverse := by rw [← hpM]; simp
          simp [pl, this]
    obtain ⟨hM', e1, e2⟩ := model_replace hM h
    have hY'e := eval_expandArr h Y
    obtain ⟨f', hf'⟩ : ∃ f', (expandArr i [true, true] Y).head? = some f' := by
      cases e : (expandArr i [true, true] Y).head? with
      | none =>
        simp only [List.head?_eq_none_iff] at e
        rw [e] at hY'e; exact absurd hY'e.symm hYne'
      | some f' => exact ⟨f', rfl⟩
    obtain ⟨l', hl'⟩ : ∃ l', (expandArr i [true, true] Y).getLast? = some l' := by
      cases e : (expandArr i [true, true] Y).getLast? with
      | none =>
        simp only [List.getLast?_eq_none_iff] at e
        rw [e] at hY'e; exact absurd hY'e.symm hYne'
      | some l' => exact ⟨l', rfl⟩
    have hC : insideChild W Y c c' (i, d) =
        (((W.replace i [true, true]).addE
          [(normK (W.replace i [true, true]).kinds (shiftAtom i [true, true] c'),
              (W.replace i [true, true]).lastAtom (if d then (i + 1, true) else (i, false))),
            (normK (W.replace i [true, true]).kinds (shiftAtom i [true, true] c),
              (W.replace i [true, true]).firstAtom (if d then (i, true) else (i + 1, false)))]).addNE
          [(normK (W.replace i [true, true]).kinds (shiftAtom i [true, true] c),
              (W.replace i [true, true]).firstAtom f'),
            (normK (W.replace i [true, true]).kinds (shiftAtom i [true, true] c'),
              (W.replace i [true, true]).lastAtom l')]) := by
      simp only [insideChild, hf', hl']
    refine ⟨insideChild W Y c c' (i, d), ?_, σ.replace i pl, ?_, by rw [hC]; exact e1,
      by rw [hC]; exact e2⟩
    · simp only [List.mem_append, List.mem_map, List.mem_filter]
      right; exact ⟨(i, d), ⟨hp, hseg⟩, rfl⟩
    · rw [hC]
      have hhead' : (σ.replace i pl).atom (W.replace i [true, true])
          ((W.replace i [true, true]).firstAtom f') = σ.atom W (W.firstAtom f) := by
        obtain ⟨Y', hY'⟩ := List.head?_eq_some_iff.1 hf'
        have := eval_head hM' (p := f') (s := Y')
        rw [← hY', hY'e, hhead] at this
        exact (Option.some.inj this).symm
      have hlast' : (σ.replace i pl).atom (W.replace i [true, true])
          ((W.replace i [true, true]).lastAtom l') = σ.atom W (W.lastAtom l) := by
        have := eval_last hM' hl'
        rw [hY'e, hlast] at this
        exact (Option.some.inj this).symm
      refine model_addNE (model_addE hM' ?_) ?_
      · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
        rw [atom_sa h, atom_sa h]
        generalize σ.atom W c' = x at hc'a ⊢
        generalize σ.atom W c = y at hcb ⊢
        have hm0 := item_replace_mid h (t := 0) (by simp)
        have hm1 := item_replace_mid h (t := 1) (by simp)
        simp only [Nat.add_zero] at hm0
        cases d
        · simp only [Bool.false_eq_true, ↓reduceIte, World.lastAtom, World.firstAtom,
            Asg.atom_normA, Bool.not_false]
          refine ⟨?_, ?_⟩
          · unfold Asg.atom; simp only [↓reduceIte]; rw [hm0]; simpa [pl] using hc'a
          · unfold Asg.atom; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hm1]
            simpa [pl] using hcb
        · simp only [↓reduceIte, World.lastAtom, World.firstAtom, Asg.atom_normA, Bool.not_true]
          refine ⟨?_, ?_⟩
          · unfold Asg.atom; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hm1]
            simpa [pl] using hc'a
          · unfold Asg.atom; simp only [↓reduceIte]; rw [hm0]; simpa [pl] using hcb
      · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
          atom_addE]
        rw [atom_sa h, atom_sa h, hhead', hlast']
        exact ⟨hα, hβ⟩


/-! ### atoms of different items are different vertices -/

theorem atom_mem_item (hM : Model F W σ) (a : Atom) : σ.atom W a ∈ σ.item W a.1 := by
  have hne := Asg.item_ne hM a.1
  unfold Asg.atom
  split
  · exact List.mem_of_getLast? (Asg.getLast?_some hne _)
  · exact List.mem_of_head? (Asg.head?_some hne _)

theorem eval_xArr_flatMap : σ.eval W W.xArr = (List.range W.size).flatMap (σ.item W) := by
  simp [Asg.eval, World.xArr, List.flatMap_map, Asg.evalItem]

theorem atom_ne (hM : Model F W σ) {a b : Atom} (ha : a.1 < W.size) (hb : b.1 < W.size)
    (hab : a.1 ≠ b.1) : σ.atom W a ≠ σ.atom W b := by
  intro h
  have hnd := hM.hX.1
  rw [eval_xArr_flatMap, List.nodup_flatMap] at hnd
  have key : ∀ i j, i < j → j < W.size → (σ.item W i).Disjoint (σ.item W j) := by
    intro i j hij hj
    have := hnd.2.rel_getElem_of_lt (i := i) (j := j) (by simp; omega) (by simp; omega) hij
    simpa [Function.onFun] using this
  have ma := atom_mem_item hM a
  have mb := atom_mem_item hM b
  rw [h] at ma
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · exact key _ _ hlt hb ma mb
  · exact key _ _ hlt ha mb ma

/-! ### the Ore split -/

/-- children of the Ore split: `c ~ c'`, or `c ≁ c'` and the cases of Lemma 1. -/
def oreChildren (W : World) (Y : List Item) (c c' : Atom) : List World :=
  W.addE [(c, c')] :: l1Children (W.addNE [(c, c')]) Y c c'

theorem ore_sound (hF : Ore F) (hM : Model F W σ) {Y : List Item} {c c' : Atom}
    (hY : isArr W Y = true) (hYne : Y ≠ []) (hc : c.1 < W.size) (hc' : c'.1 < W.size)
    (hcc : c.1 ≠ c'.1) : Refines F W σ (oreChildren W Y c c') := by
  by_cases hadj : F.Adj (σ.atom W c) (σ.atom W c')
  · exact ⟨W.addE [(c, c')], List.mem_cons_self, σ, model_addE hM (by simpa using hadj), rfl, rfl⟩
  · have hM' : Model F (W.addNE [(c, c')]) σ := model_addNE hM (by simpa using hadj)
    have hsum := hF _ _ (atom_ne hM hc hc' hcc) hadj
    obtain ⟨C, hC, σ', h1, h2, h3⟩ := l1_sound_sum hM' (Y := Y) (c := c) (c' := c') hsum hY hYne
    exact ⟨C, List.mem_cons_of_mem _ hC, σ', h1, h2, h3⟩

/-! ### the Ore checker -/

mutual
def checkOre (hyps : List World) : World → Cert → Bool
  | W, .leaf m1 m2 => checkLeaf W m1 m2
  | W, .split Y c c' subs =>
    isArr W Y && !Y.isEmpty && Nat.blt c.1 W.size && Nat.blt c'.1 W.size && !Nat.beq c.1 c'.1 &&
      checkAllOre hyps (oreChildren W Y c c') subs
  | W, .name i last subs =>
    W.isSeg i && Nat.blt i W.size && checkAllOre hyps (nameChildren W i last) subs
  | W, .hyp => hyps.contains W
def checkAllOre (hyps : List World) : List World → Certs → Bool
  | [], _ => true
  | W :: Ws, .cons c cs => (contra W || checkOre hyps W c) && checkAllOre hyps Ws cs
  | _ :: _, .nil => false
end

section sound
variable (hyps : List World) (hv : ∀ H ∈ hyps, ValidOre.{u} H)
include hv

mutual
theorem checkOre_sound : ∀ (c : Cert) (W : World), checkOre hyps W c = true → ValidOre.{u} W
  | .leaf m1 m2, W, h => checkLeaf_soundOre h
  | .split Y c c' subs, W, h => by
    simp only [checkOre, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨hY, hYne⟩, hc⟩, hc'⟩, hcc⟩, hall⟩ := h
    have hcc' : c.1 ≠ c'.1 := Nat.ne_of_beq_eq_false hcc
    intro V _ F hF σ hM
    obtain ⟨C, hC, σ', hM', e1, e2⟩ := ore_sound hF hM hY hYne hc hc' hcc'
    rcases checkAllOre_sound subs _ hall C hC with hc | hv'
    · rw [contra_false hM'] at hc; exact absurd hc (by simp)
    · rw [← e1, ← e2]; exact hv' V F hF σ' hM'
  | .name i last subs, W, h => by
    simp only [checkOre, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨hseg, hi⟩, hall⟩ := h
    intro V _ F hF σ hM
    obtain ⟨C, hC, σ', hM', e1, e2⟩ := name_sound hM hseg hi (last := last)
    rcases checkAllOre_sound subs _ hall C hC with hc | hv'
    · rw [contra_false hM'] at hc; exact absurd hc (by simp)
    · rw [← e1, ← e2]; exact hv' V F hF σ' hM'
  | .hyp, W, h => by
    simp only [checkOre, List.contains_iff_mem] at h
    exact hv W h
theorem checkAllOre_sound : ∀ (cs : Certs) (Ws : List World), checkAllOre hyps Ws cs = true →
    ∀ C ∈ Ws, contra C = true ∨ ValidOre.{u} C
  | _, [], _ => by simp
  | .cons c cs, W :: Ws, h => by
    simp only [checkAllOre, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    intro C hC
    rcases List.mem_cons.1 hC with rfl | hC
    · rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (checkOre_sound c C h1)
    · exact checkAllOre_sound cs Ws h2 C hC
  | .nil, _ :: _, h => by simp [checkAllOre] at h
end

end sound

/-! ### naming trees (the Boolean `checkN` of `Check.lean`) -/

theorem checkN_soundOre (hyps : List World) (hv : ∀ H ∈ hyps, ValidOre.{u} H) :
    ∀ (t : NTree) (W : World), checkN hyps W t = true → contra W = true ∨ ValidOre.{u} W
  | .assume, W, h => by
    simp only [checkN, List.contains_iff_mem] at h
    exact Or.inr (hv W h)
  | .skip, W, h => Or.inl h
  | .name i last a b, W, h => by
    right
    simp only [checkN, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨hseg, hi⟩, hc⟩ := h
    have hch : nameChildren W i last =
        [W.replace i [false], W.replace i (if last then [true, false] else [false, true])] := rfl
    rw [hch] at hc
    simp only [Bool.and_eq_true] at hc
    intro V _ F hF σ hM
    obtain ⟨C, hC, σ', hM', e1, e2⟩ := name_sound hM hseg hi (last := last)
    rw [hch] at hC
    have hCv : contra C = true ∨ ValidOre.{u} C := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hC
      rcases hC with rfl | rfl
      · exact checkN_soundOre hyps hv a _ hc.1
      · exact checkN_soundOre hyps hv b _ hc.2
    rcases hCv with hc' | hv'
    · rw [contra_false hM'] at hc'; exact absurd hc' (by simp)
    · rw [← e1, ← e2]; exact hv' V F hF σ' hM'

theorem checkNOre_valid (hyps : List World) (hv : ∀ H ∈ hyps, ValidOre.{u} H) (t : NTree)
    (W : World) (hnc : contra W = false) (h : checkN hyps W t = true) : ValidOre.{u} W := by
  rcases checkN_soundOre hyps hv t W h with h' | h'
  · rw [hnc] at h'; exact absurd h' (by simp)
  · exact h'

end Kazazi.Calc
