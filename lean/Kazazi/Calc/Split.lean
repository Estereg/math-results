import Kazazi.Calc.Replace
import Kazazi.Calc.Leaf
import Mathlib.Data.List.Sort

/-!
# The two splitting rules and their soundness

* **naming** (`nameChildren W i last`): segment `i` is a single vertex (it becomes a point), or its
  first (`last = false`) / last (`last = true`) vertex is split off as a new point.
* **Lemma 1** (`l1Children W Y c c'`): for an arrangement `Y` and atoms `c, c'`, Lemma 1 applied
  to the ordering `Y` and the vertices `c, c'` gives the children
  - (α) `c ~ first(Y)`, (β) `c' ~ last(Y)`;
  - (γ) at the junction of consecutive items `p, q` of `Y`: `c' ~ last(p)`, `c ~ first(q)`;
  - (γ) inside a segment `S` of `Y`: `S` is cut into two segments `S₁ S₂` (in the direction of
    `Y`), `c' ~ last(S₁)`, `c ~ first(S₂)`;
  and in the (γ) cases also `c ≁ first(Y)`, `c' ≁ last(Y)`.

Soundness (`name_sound`, `l1_sound`): every model of `W` gives a model of some child with the same
evaluations of `X` and `X'`.
-/

namespace Kazazi.Calc

universe u

set_option linter.unusedSectionVars false

def World.addE (W : World) (ps : List (Atom × Atom)) : World := { W with E := W.E ++ ps }
def World.addNE (W : World) (ps : List (Atom × Atom)) : World := { W with NE := W.NE ++ ps }

def nameChildren (W : World) (i : Nat) (last : Bool) : List World :=
  [W.replace i [false], W.replace i (if last then [true, false] else [false, true])]

def pairsOf : List Item → List (Item × Item)
  | p :: q :: r => (p, q) :: pairsOf (q :: r)
  | _ => []

def gammaJ (W : World) (c c' : Atom) (f l : Item) (pq : Item × Item) : World :=
  (W.addE [(c', W.lastAtom pq.1), (c, W.firstAtom pq.2)]).addNE
    [(c, W.firstAtom f), (c', W.lastAtom l)]

def insideChild (W : World) (Y : List Item) (c c' : Atom) (p : Item) : World :=
  let W' := W.replace p.1 [true, true]
  let sa := fun a => normK W'.kinds (shiftAtom p.1 [true, true] a)
  let p1 : Item := if p.2 then (p.1 + 1, true) else (p.1, false)
  let p2 : Item := if p.2 then (p.1, true) else (p.1 + 1, false)
  match (expandArr p.1 [true, true] Y).head?, (expandArr p.1 [true, true] Y).getLast? with
  | some f, some l =>
    (W'.addE [(sa c', W'.lastAtom p1), (sa c, W'.firstAtom p2)]).addNE
      [(sa c, W'.firstAtom f), (sa c', W'.lastAtom l)]
  | _, _ => W'

def l1Children (W : World) (Y : List Item) (c c' : Atom) : List World :=
  match Y.head?, Y.getLast? with
  | some f, some l =>
    [W.addE [(c, W.firstAtom f)], W.addE [(c', W.lastAtom l)]] ++
      (pairsOf Y).map (gammaJ W c c' f l) ++
      (Y.filter (fun p => W.isSeg p.1)).map (insideChild W Y c c')
  | _, _ => []

def natListEq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: s, b :: t => Nat.beq a b && natListEq s t
  | _, _ => false

theorem natListEq_iff : ∀ {s t : List Nat}, natListEq s t = true ↔ s = t
  | [], [] => by simp [natListEq]
  | [], _ :: _ => by simp [natListEq]
  | _ :: _, [] => by simp [natListEq]
  | a :: s, b :: t => by simp [natListEq, natListEq_iff (s := s) (t := t)]

/-- `Y` contains every item exactly once. -/
def isArr (W : World) (Y : List Item) : Bool :=
  natListEq ((Y.map Prod.fst).insertionSort (· ≤ ·)) (List.range W.size)

/-! ### generic list lemmas -/

theorem flatMap_pair {α β : Type*} (f : α → List β) (hf : ∀ x, f x ≠ []) :
    ∀ (s : List α) (L1 : List β) (a b : β) (L2 : List β), s.flatMap f = L1 ++ a :: b :: L2 →
      (∃ s1 p q s2, s = s1 ++ p :: q :: s2 ∧ (f p).getLast? = some a ∧ (f q).head? = some b) ∨
      (∃ p ∈ s, ∃ M1 M2, f p = M1 ++ a :: b :: M2)
  | [], L1, a, b, L2, h => by simp at h
  | x :: s, L1, a, b, L2, h => by
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨W, hL1, hs⟩ | ⟨c', hx, hc'⟩
    · rcases flatMap_pair f hf s W a b L2 hs with ⟨s1, p, q, s2, h1, h2, h3⟩ | ⟨p, hp, h'⟩
      · exact Or.inl ⟨x :: s1, p, q, s2, by simp [h1], h2, h3⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, h'⟩
    · rcases c' with _ | ⟨c1, c'⟩
      · simp only [List.append_nil, List.nil_append] at hx hc'
        rcases flatMap_pair f hf s [] a b L2 hc'.symm with ⟨s1, p, q, s2, h1, h2, h3⟩ | ⟨p, hp, h'⟩
        · exact Or.inl ⟨x :: s1, p, q, s2, by simp [h1], h2, h3⟩
        · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, h'⟩
      · simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨rfl, hc'⟩ := hc'
        rcases c' with _ | ⟨c2, c''⟩
        · -- junction after `x`
          simp only [List.nil_append] at hc'
          rcases s with _ | ⟨q, s⟩
          · simp at hc'
          · left
            refine ⟨[], x, q, s, rfl, by rw [hx]; simp, ?_⟩
            rw [List.flatMap_cons] at hc'
            rw [List.head?_eq_some_iff]
            obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (hf q)
            rw [hy] at hc' ⊢
            simp only [List.cons_append, List.cons.injEq] at hc'
            exact ⟨ys, by rw [hc'.1]⟩
        · simp only [List.cons_append, List.cons.injEq] at hc'
          obtain ⟨rfl, -⟩ := hc'
          exact Or.inr ⟨x, List.mem_cons_self, L1, c'', hx⟩

theorem mem_pairsOf : ∀ {s1 s2 : List Item} {p q : Item}, (p, q) ∈ pairsOf (s1 ++ p :: q :: s2)
  | [], _, _, _ => by simp [pairsOf]
  | [x], s2, p, q => by simp [pairsOf]
  | x :: y :: s1, s2, p, q => by
    have := mem_pairsOf (s1 := y :: s1) (s2 := s2) (p := p) (q := q)
    simp only [List.cons_append] at this ⊢
    simp only [pairsOf]
    exact List.mem_cons_of_mem _ this

theorem isArr_perm {W : World} {Y : List Item} (h : isArr W Y = true) :
    (Y.map Prod.fst).Perm (W.xArr.map Prod.fst) := by
  unfold isArr at h
  rw [natListEq_iff] at h
  have e : W.xArr.map Prod.fst = List.range W.size := by simp [World.xArr, Function.comp_def]
  rw [e, ← h]
  exact (List.perm_insertionSort _ _).symm

/-! ### soundness -/

variable {V : Type u} [Fintype V] {F : SimpleGraph V} {W : World} {σ : Asg V}

@[simp] theorem atom_addE {ps : List (Atom × Atom)} (a : Atom) :
    σ.atom (W.addE ps) a = σ.atom W a := rfl
@[simp] theorem atom_addNE {ps : List (Atom × Atom)} (a : Atom) :
    σ.atom (W.addNE ps) a = σ.atom W a := rfl

theorem model_addE {ps : List (Atom × Atom)} (hM : Model F W σ)
    (h : ∀ p ∈ ps, F.Adj (σ.atom W p.1) (σ.atom W p.2)) : Model F (W.addE ps) σ :=
  ⟨hM.seg_ne, hM.hX, hM.hXp, fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact hM.hE p hp
    · exact h p hp, hM.hNE⟩

theorem model_addNE {ps : List (Atom × Atom)} (hM : Model F W σ)
    (h : ∀ p ∈ ps, ¬ F.Adj (σ.atom W p.1) (σ.atom W p.2)) : Model F (W.addNE ps) σ :=
  ⟨hM.seg_ne, hM.hX, hM.hXp, hM.hE, fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact hM.hNE p hp
    · exact h p hp⟩

/-- conclusion shared by the soundness statements of the rules -/
def Refines (F : SimpleGraph V) (W : World) (σ : Asg V) (Cs : List World) : Prop :=
  ∃ C ∈ Cs, ∃ σ' : Asg V, Model F C σ' ∧ σ'.eval C C.xArr = σ.eval W W.xArr ∧
    σ'.eval C C.xp = σ.eval W W.xp

theorem name_sound (hM : Model F W σ) {i : Nat} {last : Bool} (hseg : W.isSeg i = true)
    (hi : i < W.size) : Refines F W σ (nameChildren W i last) := by
  have hne := hM.seg_ne i hseg
  obtain ⟨x, l, hl⟩ := List.exists_cons_of_ne_nil hne
  rcases l with _ | ⟨y, r⟩
  · -- a single vertex
    have h : PartsOK W σ i [false] [[x]] :=
      ⟨hi, hseg, rfl, by simp, by simp, by simp, by simp [hl]⟩
    obtain ⟨hM', e1, e2⟩ := model_replace hM h
    exact ⟨_, by simp [nameChildren], _, hM', e1, e2⟩
  · cases last
    · have h : PartsOK W σ i [false, true] [[x], y :: r] :=
        ⟨hi, hseg, rfl, by simp, by
          intro t ht; rcases t with _ | _ | t <;> simp at ht ⊢, by
          intro t ht hb; rcases t with _ | _ | t <;> simp at ht hb ⊢, by simp [hl]⟩
      obtain ⟨hM', e1, e2⟩ := model_replace hM h
      exact ⟨_, by simp [nameChildren], _, hM', e1, e2⟩
    · obtain ⟨l', z, hz⟩ : ∃ l' z, x :: y :: r = l' ++ [z] := by
        rcases (x :: y :: r).eq_nil_or_concat with h | ⟨l', z, h⟩
        · simp at h
        · exact ⟨l', z, by simpa using h⟩
      have hl' : l' ≠ [] := by
        rintro rfl; simp at hz
      have h : PartsOK W σ i [true, false] [l', [z]] :=
        ⟨hi, hseg, rfl, by simp, by
          intro t ht; rcases t with _ | _ | t <;> simp at ht ⊢; exact hl', by
          intro t ht hb; rcases t with _ | _ | t <;> simp at ht hb ⊢, by simp [hl, hz]⟩
      obtain ⟨hM', e1, e2⟩ := model_replace hM h
      exact ⟨_, by simp [nameChildren], _, hM', e1, e2⟩

theorem atom_sa {i : Nat} {parts : List Bool} {pl : List (List V)} (h : PartsOK W σ i parts pl)
    (a : Atom) : (σ.replace i pl).atom (W.replace i parts)
      (normK (W.replace i parts).kinds (shiftAtom i parts a)) = σ.atom W a := by
  have : normK (W.replace i parts).kinds (shiftAtom i parts a) =
      (W.replace i parts).normA (shiftAtom i parts a) := rfl
  rw [this, Asg.atom_normA, atom_shiftAtom h]

theorem l1_sound (hF : Dirac F) (hM : Model F W σ) {Y : List Item} {c c' : Atom}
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
  rcases lemma1 F hF _ hnd hall hYne' (σ.atom W c) (σ.atom W c') with ⟨y, hy, h⟩ | ⟨y, hy, h⟩ |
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

end Kazazi.Calc
