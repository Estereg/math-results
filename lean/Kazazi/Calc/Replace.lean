import Kazazi.Calc.Sem

/-!
# Replacing a segment by several items

`W.replace i parts`: segment `i` is replaced by `parts.length` new items `i, i+1, …` (listed in the
forward direction of segment `i`; `true` = segment, `false` = point); later items are shifted.
`Asg.replace` is the corresponding assignment, given the vertex lists `pl` of the parts.
If `pl` is a decomposition of the run of segment `i`, every model of `W` gives a model of the new
world with the same evaluations of `X` and `X'` (`model_replace`).
-/

namespace Kazazi.Calc

universe u

set_option linter.unusedSectionVars false

def shiftIdx (i k j : Nat) : Nat := if j < i then j else j + k - 1

/-- the new items, forward -/
def partsFwd : Nat → List Bool → List Item
  | _, [] => []
  | j, _ :: bs => (j, false) :: partsFwd (j + 1) bs

/-- the new items, backward -/
def partsBwd : Nat → List Bool → List Item
  | _, [] => []
  | j, b :: bs => partsBwd (j + 1) bs ++ [(j, b)]

def expandItem (i : Nat) (parts : List Bool) (p : Item) : List Item :=
  if Nat.beq p.1 i then (if p.2 then partsBwd i parts else partsFwd i parts)
  else [(shiftIdx i parts.length p.1, p.2)]

def expandArr (i : Nat) (parts : List Bool) (s : List Item) : List Item :=
  s.flatMap (expandItem i parts)

def shiftAtom (i : Nat) (parts : List Bool) (a : Atom) : Atom :=
  if Nat.beq a.1 i then (if a.2 then (i + parts.length - 1, true) else (i, false))
  else (shiftIdx i parts.length a.1, a.2)

def spliceKinds (kinds : List Bool) (i : Nat) (parts : List Bool) : List Bool :=
  kinds.take i ++ parts ++ kinds.drop (i + 1)

def normK (kinds : List Bool) (a : Atom) : Atom := (a.1, kinds.getD a.1 false && a.2)

def mapAtoms (f : Atom → Atom) (l : List (Atom × Atom)) : List (Atom × Atom) :=
  l.map (fun p => (f p.1, f p.2))

def World.replace (W : World) (i : Nat) (parts : List Bool) : World :=
  let ks := spliceKinds W.kinds i parts
  { kinds := ks
    xp := expandArr i parts W.xp
    E := mapAtoms (fun a => normK ks (shiftAtom i parts a)) W.E
    NE := mapAtoms (fun a => normK ks (shiftAtom i parts a)) W.NE }

variable {V : Type u}

def Asg.replace (σ : Asg V) (i : Nat) (pl : List (List V)) : Asg V where
  pt j := if j < i then σ.pt j else if j < i + pl.length then (pl.getD (j - i) []).headD (σ.pt i)
    else σ.pt (j + 1 - pl.length)
  sg j := if j < i then σ.sg j else if j < i + pl.length then pl.getD (j - i) []
    else σ.sg (j + 1 - pl.length)

/-- `pl` is a decomposition of segment `i` of `W` (under `σ`) into the given parts. -/
structure PartsOK (W : World) (σ : Asg V) (i : Nat) (parts : List Bool) (pl : List (List V)) :
    Prop where
  hi : i < W.size
  hseg : W.isSeg i = true
  hlen : pl.length = parts.length
  hpos : 0 < parts.length
  hne : ∀ t < pl.length, pl.getD t [] ≠ []
  hpt : ∀ t < pl.length, parts.getD t false = false → (pl.getD t []).length = 1
  hcat : pl.flatten = σ.sg i

theorem getD_splice (l parts : List Bool) (i j : Nat) (hi : i < l.length) :
    (spliceKinds l i parts).getD j false =
      if j < i then l.getD j false else if j < i + parts.length then parts.getD (j - i) false
      else l.getD (j + 1 - parts.length) false := by
  unfold spliceKinds
  simp only [List.getD_eq_getElem?_getD]
  have hti : (l.take i).length = i := by simp; omega
  split_ifs with h1 h2
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1]
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hti,
      List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    simp only [List.length_append, hti]
    congr 2; omega

section
variable {σ : Asg V} {W : World} {i : Nat} {parts : List Bool} {pl : List (List V)}

theorem isSeg_replace_lt (h : PartsOK W σ i parts pl) {j : Nat} (hj : j < i) :
    (W.replace i parts).isSeg j = W.isSeg j := by
  simp only [World.isSeg, World.replace, getD_splice _ _ _ _ h.hi, hj, ↓reduceIte]

theorem isSeg_replace_mid (h : PartsOK W σ i parts pl) {t : Nat} (ht : t < parts.length) :
    (W.replace i parts).isSeg (i + t) = parts.getD t false := by
  simp only [World.isSeg, World.replace, getD_splice _ _ _ _ h.hi]
  simp [show ¬ i + t < i by omega, ht]

theorem isSeg_replace_gt (h : PartsOK W σ i parts pl) {j : Nat} (hj : i < j) :
    (W.replace i parts).isSeg (j + parts.length - 1) = W.isSeg j := by
  simp only [World.isSeg, World.replace, getD_splice _ _ _ _ h.hi]
  have := h.hpos
  simp only [show ¬ j + parts.length - 1 < i by omega, show ¬ j + parts.length - 1 < i + parts.length by omega,
    ↓reduceIte]
  congr 1; omega

theorem item_replace_lt (h : PartsOK W σ i parts pl) {j : Nat} (hj : j < i) :
    (σ.replace i pl).item (W.replace i parts) j = σ.item W j := by
  unfold Asg.item
  rw [isSeg_replace_lt h hj]
  simp [Asg.replace, hj]

theorem item_replace_gt (h : PartsOK W σ i parts pl) {j : Nat} (hj : i < j) :
    (σ.replace i pl).item (W.replace i parts) (j + parts.length - 1) = σ.item W j := by
  unfold Asg.item
  rw [isSeg_replace_gt h hj]
  have := h.hpos
  have e : j + parts.length - 1 + 1 - pl.length = j := by rw [h.hlen]; omega
  simp [Asg.replace, show ¬ j + parts.length - 1 < i by omega,
    show ¬ j + parts.length - 1 < i + pl.length by rw [h.hlen]; omega, e]

theorem item_replace_mid (h : PartsOK W σ i parts pl) {t : Nat} (ht : t < parts.length) :
    (σ.replace i pl).item (W.replace i parts) (i + t) = pl.getD t [] := by
  unfold Asg.item
  rw [isSeg_replace_mid h ht]
  have htl : t < pl.length := h.hlen ▸ ht
  simp only [Asg.replace, show ¬ i + t < i by omega, show i + t < i + pl.length by omega,
    ↓reduceIte, Nat.add_sub_cancel_left]
  split
  · rfl
  · rename_i hb
    have h1 := h.hpt t htl (by simpa using hb)
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h1
    rw [hx]; rfl

theorem pt_replace_gt (h : PartsOK W σ i parts pl) {j : Nat} (hj : i < j) :
    (σ.replace i pl).pt (j + parts.length - 1) = σ.pt j := by
  have := h.hpos
  have e : j + parts.length - 1 + 1 - pl.length = j := by rw [h.hlen]; omega
  simp [Asg.replace, show ¬ j + parts.length - 1 < i by omega,
    show ¬ j + parts.length - 1 < i + pl.length by rw [h.hlen]; omega, e]

theorem pt_replace_lt {j : Nat} (hj : j < i) : (σ.replace i pl).pt j = σ.pt j := by
  simp [Asg.replace, hj]

/-- items other than `i` keep their vertices -/
theorem item_replace_ne (h : PartsOK W σ i parts pl) {j : Nat} (hj : j ≠ i) :
    (σ.replace i pl).item (W.replace i parts) (shiftIdx i parts.length j) = σ.item W j := by
  unfold shiftIdx
  split
  · exact item_replace_lt h (by assumption)
  · exact item_replace_gt h (by omega)

theorem pt_replace_ne (h : PartsOK W σ i parts pl) {j : Nat} (hj : j ≠ i) :
    (σ.replace i pl).pt (shiftIdx i parts.length j) = σ.pt j := by
  unfold shiftIdx
  split
  · exact pt_replace_lt (by assumption)
  · exact pt_replace_gt h (by omega)

theorem eval_partsFwd (h : PartsOK W σ i parts pl) :
    ∀ (t : Nat) (bs : List Bool) (ls : List (List V)), bs = parts.drop t → ls = pl.drop t →
      (σ.replace i pl).eval (W.replace i parts) (partsFwd (i + t) bs) = ls.flatten
  | t, [], ls, _, hls => by
    have : ls = [] := by
      rw [hls, List.drop_eq_nil_iff, h.hlen]; rename_i hb
      have := congrArg List.length hb; simp at this; omega
    simp [partsFwd, this]
  | t, b :: bs, ls, hb, hls => by
    have ht : t < parts.length := by
      have := congrArg List.length hb; simp at this; omega
    have htl : t < pl.length := h.hlen ▸ ht
    have hdrop : pl.drop t = pl.getD t [] :: pl.drop (t + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl]
      exact List.drop_eq_getElem_cons htl
    have hdropb : parts.drop t = parts.getD t false :: parts.drop (t + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
      exact List.drop_eq_getElem_cons ht
    rw [hdropb] at hb
    obtain ⟨-, hbs⟩ := List.cons.inj hb
    have ih := eval_partsFwd h (t + 1) bs (pl.drop (t + 1)) hbs rfl
    rw [hls, hdrop]
    simp only [partsFwd, Asg.eval_cons, List.flatten_cons]
    rw [show i + t + 1 = i + (t + 1) by omega, ih]
    unfold Asg.evalItem
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [item_replace_mid h ht]

theorem eval_partsBwd (h : PartsOK W σ i parts pl) :
    ∀ (t : Nat) (bs : List Bool) (ls : List (List V)), bs = parts.drop t → ls = pl.drop t →
      (σ.replace i pl).eval (W.replace i parts) (partsBwd (i + t) bs) = ls.flatten.reverse
  | t, [], ls, _, hls => by
    have : ls = [] := by
      rw [hls, List.drop_eq_nil_iff, h.hlen]; rename_i hb
      have := congrArg List.length hb; simp at this; omega
    simp [partsBwd, this]
  | t, b :: bs, ls, hb, hls => by
    have ht : t < parts.length := by
      have := congrArg List.length hb; simp at this; omega
    have htl : t < pl.length := h.hlen ▸ ht
    have hdrop : pl.drop t = pl.getD t [] :: pl.drop (t + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl]
      exact List.drop_eq_getElem_cons htl
    have hdropb : parts.drop t = parts.getD t false :: parts.drop (t + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
      exact List.drop_eq_getElem_cons ht
    rw [hdropb] at hb
    obtain ⟨hbt, hbs⟩ := List.cons.inj hb
    have ih := eval_partsBwd h (t + 1) bs (pl.drop (t + 1)) hbs rfl
    rw [hls, hdrop]
    simp only [partsBwd, Asg.eval_append, Asg.eval_cons, Asg.eval_nil, List.append_nil,
      List.flatten_cons, List.reverse_append]
    rw [show i + t + 1 = i + (t + 1) by omega, ih]
    congr 1
    unfold Asg.evalItem
    rw [item_replace_mid h ht]
    split
    · rfl
    · rename_i hb'
      have h1 := h.hpt t htl (by rw [← hbt]; simpa using hb')
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h1
      rw [hx]; rfl

theorem eval_expandItem (h : PartsOK W σ i parts pl) (p : Item) :
    (σ.replace i pl).eval (W.replace i parts) (expandItem i parts p) = σ.evalItem W p := by
  unfold expandItem
  by_cases hp : p.1 = i
  · have hb : Nat.beq p.1 i = true := by simpa using hp
    simp only [hb, ↓reduceIte]
    have hitem : σ.item W p.1 = σ.sg i := by unfold Asg.item; rw [hp, h.hseg]; rfl
    unfold Asg.evalItem
    rw [hitem, ← h.hcat]
    split
    · simpa using eval_partsBwd h 0 parts pl (by simp) (by simp)
    · simpa using eval_partsFwd h 0 parts pl (by simp) (by simp)
  · have hb : Nat.beq p.1 i = false := by
      cases e : Nat.beq p.1 i
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) hp
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Asg.eval_cons, Asg.eval_nil, List.append_nil]
    unfold Asg.evalItem
    rw [item_replace_ne h hp]

theorem eval_expandArr (h : PartsOK W σ i parts pl) (s : List Item) :
    (σ.replace i pl).eval (W.replace i parts) (expandArr i parts s) = σ.eval W s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp only [expandArr, List.flatMap_cons, Asg.eval_append, Asg.eval_cons] at ih ⊢
    rw [eval_expandItem h, ih]

theorem atom_shiftAtom (h : PartsOK W σ i parts pl) (a : Atom) :
    (σ.replace i pl).atom (W.replace i parts) (shiftAtom i parts a) = σ.atom W a := by
  obtain ⟨j, s⟩ := a
  unfold shiftAtom
  by_cases hj : j = i
  · subst hj
    have hb : Nat.beq j j = true := by simp
    simp only [hb, ↓reduceIte]
    have hitem : σ.item W j = pl.flatten := by unfold Asg.item; rw [h.hseg, h.hcat]; rfl
    have hpos := h.hpos
    have hpl : 0 < pl.length := h.hlen ▸ hpos
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Asg.atom]
      have e := item_replace_mid h (t := 0) hpos
      simp only [Nat.add_zero] at e
      rw [e, hitem]
      obtain ⟨l0, ls, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpl)
      have hl0 : l0 ≠ [] := by
        have := h.hne 0 hpl; rw [hl] at this; simpa using this
      obtain ⟨x, l0', rfl⟩ := List.exists_cons_of_ne_nil hl0
      rw [hl]; rfl
    · simp only [↓reduceIte, Asg.atom]
      have e := item_replace_mid h (t := parts.length - 1) (by omega)
      rw [show j + (parts.length - 1) = j + parts.length - 1 by omega] at e
      rw [e, hitem]
      have hlen := h.hlen
      have hlast : pl.getD (parts.length - 1) [] ≠ [] := h.hne _ (by omega)
      have hpl' : pl ≠ [] := List.ne_nil_of_length_pos hpl
      have e1 : pl.getD (parts.length - 1) [] = pl.getLast hpl' := by
        rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simp only [Option.getD_some]
        congr 1; omega
      rw [e1] at hlast ⊢
      have hL : pl.flatten.getLast? = (pl.getLast hpl').getLast? := by
        conv_lhs => rw [← List.dropLast_append_getLast hpl']
        rw [List.flatten_append, List.flatten_singleton, List.getLast?_append_of_ne_nil _ hlast]
      rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, hL]
      obtain ⟨x, hx⟩ : ∃ x, (pl.getLast hpl').getLast? = some x :=
        ⟨_, List.getLast?_eq_some_getLast hlast⟩
      rw [hx]; rfl
  · have hb : Nat.beq j i = false := by
      cases e : Nat.beq j i
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) hj
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Asg.atom]
    rw [item_replace_ne h hj, pt_replace_ne h hj]

theorem partsFwd_eq : ∀ (j : Nat) (bs : List Bool),
    partsFwd j bs = (List.range bs.length).map (fun t => (j + t, false))
  | _, [] => rfl
  | j, _ :: bs => by
    rw [partsFwd, partsFwd_eq (j + 1) bs, List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, Nat.add_zero, List.map_map, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro t _; simp only [Function.comp, Nat.succ_eq_add_one, Prod.mk.injEq, and_true]; omega

theorem size_replace (h : PartsOK W σ i parts pl) :
    (W.replace i parts).size = W.size + parts.length - 1 := by
  have := h.hi; have := h.hpos
  simp only [World.size, World.replace, spliceKinds, List.length_append, List.length_take,
    List.length_drop] at *
  omega

theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem expand_lt (i : Nat) (parts : List Bool) : ∀ l : List Nat, (∀ j ∈ l, j < i) →
    (l.map (fun j => ((j, false) : Item))).flatMap (expandItem i parts) = l.map (fun j => (j, false))
  | [], _ => rfl
  | j :: l, hl => by
    have hj := hl j (by simp)
    simp only [List.map_cons, List.flatMap_cons]
    rw [expand_lt i parts l (fun x hx => hl x (by simp [hx]))]
    simp [expandItem, beq_false_of_ne (show j ≠ i by omega), shiftIdx, hj]

theorem expand_gt (i : Nat) (parts : List Bool) : ∀ l : List Nat, (∀ j ∈ l, i < j) →
    (l.map (fun j => ((j, false) : Item))).flatMap (expandItem i parts) =
      l.map (fun j => (j + parts.length - 1, false))
  | [], _ => rfl
  | j :: l, hl => by
    have hj := hl j (by simp)
    simp only [List.map_cons, List.flatMap_cons]
    rw [expand_gt i parts l (fun x hx => hl x (by simp [hx]))]
    simp [expandItem, beq_false_of_ne (show j ≠ i by omega), shiftIdx, show ¬ j < i by omega]

theorem xArr_replace (h : PartsOK W σ i parts pl) :
    (W.replace i parts).xArr = expandArr i parts W.xArr := by
  have hi := h.hi; have hk := h.hpos
  unfold World.xArr
  rw [size_replace h]
  set r := W.size - i - 1 with hr
  set k := parts.length with hkdef
  have hR : List.range W.size = List.range i ++ [i] ++ (List.range r).map (fun t => i + 1 + t) := by
    rw [show W.size = i + (1 + r) by omega, List.range_add, List.range_add]
    simp [List.map_append, List.map_map, Function.comp_def, Nat.add_assoc]
  have hR' : List.range (W.size + k - 1) =
      List.range i ++ (List.range k).map (fun t => i + t) ++ (List.range r).map (fun t => i + 1 + t + k - 1) := by
    rw [show W.size + k - 1 = i + (k + r) by omega, List.range_add, List.range_add]
    simp only [List.map_append, List.map_map, List.append_assoc]
    congr 2
    apply List.map_congr_left; intro t _; simp only [Function.comp]; omega
  rw [hR, hR']
  simp only [expandArr, List.map_append, List.flatMap_append]
  rw [expand_lt i parts (List.range i) (fun j hj => List.mem_range.1 hj),
    expand_gt i parts ((List.range r).map (fun t => i + 1 + t)) (fun j hj => by simp at hj; omega)]
  have hmid : expandItem i parts (i, false) = (List.range k).map (fun t => (i + t, false)) := by
    simp [expandItem, partsFwd_eq, hkdef]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, hmid]
  simp only [List.map_map, Function.comp_def, List.append_assoc, hkdef]

theorem model_replace [Fintype V] {F : SimpleGraph V} (hM : Model F W σ)
    (h : PartsOK W σ i parts pl) :
    Model F (W.replace i parts) (σ.replace i pl) ∧
      (σ.replace i pl).eval (W.replace i parts) (W.replace i parts).xArr = σ.eval W W.xArr ∧
      (σ.replace i pl).eval (W.replace i parts) (W.replace i parts).xp = σ.eval W W.xp := by
  have eX : (σ.replace i pl).eval (W.replace i parts) (W.replace i parts).xArr = σ.eval W W.xArr := by
    rw [xArr_replace h, eval_expandArr h]
  have eXp : (σ.replace i pl).eval (W.replace i parts) (W.replace i parts).xp = σ.eval W W.xp :=
    eval_expandArr h _
  have hatom : ∀ a, (σ.replace i pl).atom (W.replace i parts)
      (normK (spliceKinds W.kinds i parts) (shiftAtom i parts a)) = σ.atom W a := by
    intro a
    have : normK (spliceKinds W.kinds i parts) (shiftAtom i parts a) =
        (W.replace i parts).normA (shiftAtom i parts a) := rfl
    rw [this, Asg.atom_normA, atom_shiftAtom h]
  refine ⟨⟨?_, eX ▸ hM.hX, eXp ▸ hM.hXp, ?_, ?_⟩, eX, eXp⟩
  · intro j hj
    have hlen := h.hlen; have hpos := h.hpos
    by_cases h1 : j < i
    · rw [isSeg_replace_lt h h1] at hj
      simp only [Asg.replace, h1, ↓reduceIte]; exact hM.seg_ne j hj
    by_cases h2 : j < i + parts.length
    · simp only [Asg.replace, h1, ↓reduceIte, show j < i + pl.length by omega]
      exact h.hne _ (by omega)
    · have e : j = (j + 1 - parts.length) + parts.length - 1 := by omega
      rw [e, isSeg_replace_gt h (by omega)] at hj
      simp only [Asg.replace, h1, ↓reduceIte, hlen, h2]
      exact hM.seg_ne _ hj
  · intro p hp
    simp only [World.replace, mapAtoms, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [hatom, hatom]; exact hM.hE q hq
  · intro p hp
    simp only [World.replace, mapAtoms, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [hatom, hatom]; exact hM.hNE q hq

end

end Kazazi.Calc
