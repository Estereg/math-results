import Kazazi.KL.Facts

/-!
# Cutting a path into pieces at a sorted list of boundaries
-/

namespace Kazazi.KL

open Kazazi.Calc

universe u

variable {V : Type u}

def bget (bs : List Nat) (t : Nat) : Nat := bs.getD t 0

/-- piece `t` of `P` for the boundaries `bs` (a dummy one-vertex list out of range) -/
def pieces (P : List V) (bs : List Nat) (d0 : V) (t : Nat) : List V :=
  if t + 1 < bs.length then (P.drop (bget bs t)).take (bget bs (t + 1) - bget bs t) else [d0]

/-- `bs = (0 = b₀ < b₁ < … < b_k = |P|)` -/
structure GoodBounds (P : List V) (bs : List Nat) : Prop where
  sorted : bs.Pairwise (· < ·)
  two : 2 ≤ bs.length
  first : bget bs 0 = 0
  last : bget bs (bs.length - 1) = P.length

theorem zP_take (k t : Nat) (ht : t ≤ k) : (zP k).take t = zP t := by
  rw [zP, zP, ← List.map_take, List.take_range, Nat.min_eq_left ht]

theorem zP_succ (t : Nat) : zP (t + 1) = zP t ++ [(t, false)] := by
  simp [zP, List.range_succ]

theorem length_zP (k : Nat) : (zP k).length = k := by simp [zP]

theorem bget_eq {bs : List Nat} {t : Nat} (ht : t < bs.length) : bget bs t = bs[t] := by
  simp [bget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

section
variable {P : List V} {bs : List Nat} (hb : GoodBounds P bs) (d0 : V)
include hb

theorem bget_lt {i j : Nat} (hij : i < j) (hj : j < bs.length) : bget bs i < bget bs j := by
  rw [bget_eq (by omega), bget_eq hj]
  exact List.pairwise_iff_getElem.1 hb.sorted i j (by omega) hj hij

theorem bget_le {i j : Nat} (hij : i ≤ j) (hj : j < bs.length) : bget bs i ≤ bget bs j := by
  rcases Nat.lt_or_eq_of_le hij with h | rfl
  · exact (bget_lt hb h hj).le
  · exact le_refl _

theorem bget_le_n {t : Nat} (ht : t < bs.length) : bget bs t ≤ P.length := by
  rw [← hb.last]; exact bget_le hb (by omega) (by have := hb.two; omega)

theorem bget_lt_iff {i j : Nat} (hi : i < bs.length) (hj : j < bs.length) :
    bget bs i < bget bs j ↔ i < j := by
  constructor
  · intro h; by_contra h'
    exact absurd h (Nat.not_lt.2 (bget_le hb (by omega) hi))
  · intro h; exact bget_lt hb h hj

theorem bget_inj {i j : Nat} (hi : i < bs.length) (hj : j < bs.length)
    (h : bget bs i = bget bs j) : i = j := by
  rcases Nat.lt_trichotomy i j with h' | h' | h'
  · exact absurd h (Nat.ne_of_lt (bget_lt hb h' hj))
  · exact h'
  · exact absurd h.symm (Nat.ne_of_lt (bget_lt hb h' hi))

theorem pe_pieces_ne : ∀ p : Item, pe (pieces P bs d0) p ≠ [] := by
  intro p
  have : pieces P bs d0 p.1 ≠ [] := by
    unfold pieces
    split
    · rename_i h
      apply List.ne_nil_of_length_pos
      have h1 := bget_lt hb (by omega : p.1 < p.1 + 1) h
      have h2 := bget_le_n hb h
      simp only [List.length_take, List.length_drop]
      omega
    · simp
  unfold pe; split <;> simpa using this

theorem peval_zP_take : ∀ t, t < bs.length →
    peval (pieces P bs d0) ((zP (bs.length - 1)).take t) = P.take (bget bs t)
  | 0, _ => by simp [hb.first]
  | t + 1, ht => by
    rw [zP_take (bs.length - 1) (t + 1) (by omega), zP_succ, peval_append,
      ← zP_take (bs.length - 1) t (by omega), peval_zP_take t (by omega)]
    simp only [peval_cons, peval_nil, List.append_nil, pe, Bool.false_eq_true, ↓reduceIte, pieces,
      ht]
    rw [← List.take_add]
    congr 1
    have := bget_lt hb (by omega : t < t + 1) ht
    omega

theorem len_zP_take {t : Nat} (ht : t < bs.length) :
    (peval (pieces P bs d0) ((zP (bs.length - 1)).take t)).length = bget bs t := by
  rw [peval_zP_take hb d0 t ht, List.length_take]
  have := bget_le_n hb ht
  omega

theorem peval_zP : peval (pieces P bs d0) (zP (bs.length - 1)) = P := by
  have h := peval_zP_take hb d0 (bs.length - 1) (by have := hb.two; omega)
  rw [List.take_of_length_le (by rw [length_zP]), hb.last, List.take_length] at h
  exact h

theorem peval_zP_drop {t : Nat} (ht : t < bs.length) :
    peval (pieces P bs d0) ((zP (bs.length - 1)).drop t) = P.drop (bget bs t) := by
  have e := peval_take_drop (pieces P bs d0) (zP (bs.length - 1)) t
  rw [peval_zP hb d0, peval_zP_take hb d0 t ht] at e
  have e2 := (List.take_append_drop (bget bs t) P).symm
  exact (List.append_cancel_left (e2.symm.trans e)).symm

theorem peval_zP' {w : Nat} (hw : w < bs.length) :
    peval (pieces P bs d0) (zP' (bs.length - 1) w) = (P.take (bget bs w)).reverse ++ P.drop (bget bs w) := by
  unfold zP'
  rw [peval_append, peval_flipAll, peval_zP_take hb d0 w hw, peval_zP_drop hb d0 hw]

theorem len_zP'_take_le {w t : Nat} (hw : w < bs.length) (ht : t ≤ w) :
    (peval (pieces P bs d0) ((zP' (bs.length - 1) w).take t)).length = bget bs w - bget bs (w - t) := by
  unfold zP'
  have hlw : (flipAll ((zP (bs.length - 1)).take w)).length = w := by
    rw [length_flipAll, List.length_take, length_zP]; omega
  rw [List.take_append_of_le_length (by omega), take_flipAll _ _ (by rw [List.length_take, length_zP]; omega),
    peval_flipAll, List.length_reverse]
  have e := peval_take_drop (pieces P bs d0) ((zP (bs.length - 1)).take w)
    (((zP (bs.length - 1)).take w).length - t)
  rw [List.take_take] at e
  have e1 := congrArg List.length e
  rw [List.length_append, peval_zP_take hb d0 w hw] at e1
  have hl : ((zP (bs.length - 1)).take w).length = w := by rw [List.length_take, length_zP]; omega
  rw [hl, Nat.min_eq_left (by omega), peval_zP_take hb d0 (w - t) (by omega), List.length_take,
    List.length_take] at e1
  rw [hl]
  have := bget_le_n hb hw
  have := bget_le hb (Nat.sub_le w t) hw
  omega

theorem len_zP'_take_ge {w t : Nat} (ht : w ≤ t) (htk : t < bs.length) :
    (peval (pieces P bs d0) ((zP' (bs.length - 1) w).take t)).length = bget bs t := by
  unfold zP'
  have hlw : (flipAll ((zP (bs.length - 1)).take w)).length = w := by
    rw [length_flipAll, List.length_take, length_zP]; omega
  rw [List.take_append, hlw, List.take_of_length_le (by omega), peval_append, peval_flipAll,
    List.length_append, List.length_reverse]
  have e : (zP (bs.length - 1)).take t =
      (zP (bs.length - 1)).take w ++ ((zP (bs.length - 1)).drop w).take (t - w) := by
    rw [← List.take_add]; congr 1; omega
  have e1 := congrArg (fun s => (peval (pieces P bs d0) s).length) e
  simp only [peval_append, List.length_append] at e1
  rw [len_zP_take hb d0 htk, len_zP_take hb d0 (by omega)] at e1
  rw [len_zP_take hb d0 (by omega)]
  omega

/-- the first vertex of piece `t`, the last vertex of piece `t` -/
theorem patom_first {t : Nat} (ht : t + 1 < bs.length) :
    some (patom (pieces P bs d0) d0 (t, false)) = (P.drop (bget bs t)).head? := by
  have h := head_peval_drop (pieces P bs d0) (pe_pieces_ne hb d0) d0 (zP (bs.length - 1)) t
    (by rw [length_zP]; omega)
  rw [peval_zP_drop hb d0 (by omega)] at h
  rw [h]; simp [zP, fstA]

theorem patom_last {t : Nat} (ht : t + 1 < bs.length) :
    some (patom (pieces P bs d0) d0 (t, true)) = (P.take (bget bs (t + 1))).getLast? := by
  have h := last_peval_take (pieces P bs d0) (pe_pieces_ne hb d0) d0 (zP (bs.length - 1)) (t + 1)
    (by omega) (by rw [length_zP]; omega)
  rw [peval_zP_take hb d0 (t + 1) ht] at h
  rw [h]; simp [zP, lstA]

end

end Kazazi.KL
