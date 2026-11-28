import Kazazi.Calc.Defs
import Mathlib.Data.List.Infix

/-!
# Pieces: words over pieces of a path and their evaluation

`τ t` is the vertex list of piece `t`. A word is a list of items `(piece, reversed?)`;
`peval τ s` is its evaluation. `exitWord Z c μ` is the word of the exit with index `c` of the
path `peval τ Z` whose `e`-junction is at item boundary `μ` (PROOF.md §2, both cases `c < μ`,
`c > μ`).
-/

namespace Kazazi.KL

open Kazazi.Calc

universe u

variable {V : Type u}

def pe (τ : Nat → List V) (p : Item) : List V := if p.2 then (τ p.1).reverse else τ p.1

def peval (τ : Nat → List V) (s : List Item) : List V := s.flatMap (pe τ)

/-- reversal of a word in which every item is a segment -/
def flipAll (s : List Item) : List Item := (s.map (fun p => (p.1, !p.2))).reverse

def fstA (p : Item) : Atom := (p.1, p.2)
def lstA (p : Item) : Atom := (p.1, !p.2)

def patom (τ : Nat → List V) (d : V) (a : Atom) : V :=
  if a.2 then (τ a.1).getLastD d else (τ a.1).headD d

def exitWord (Z : List Item) (c μ : Nat) : List Item :=
  if c < μ then Z.take c ++ flipAll ((Z.drop c).take (μ - c)) ++ Z.drop μ
  else Z.take μ ++ flipAll ((Z.drop μ).take (c - μ)) ++ Z.drop c

/-- the hypotheses making `c` an exit index (`x = p_μ`, `y = p_{μ+1}`) -/
def exitFacts (Z : List Item) (c μ : Nat) (x y : Atom) : List (Atom × Atom) :=
  if c < μ then
    (match Z[c]? with | some p => [(y, fstA p)] | none => []) ++
      (if c = 0 then [] else match Z[c - 1]? with | some p => [(x, lstA p)] | none => [])
  else
    (match Z[c - 1]? with | some p => [(x, lstA p)] | none => []) ++
      (match Z[c]? with | some p => [(y, fstA p)] | none => [])

/-- the word of the whole path, pieces `0..k-1` forward -/
def zP (k : Nat) : List Item := (List.range k).map (fun t => (t, false))

/-- the word of `P' = Aᴿ ++ B` where `A` consists of the first `w` pieces -/
def zP' (k w : Nat) : List Item := flipAll ((zP k).take w) ++ (zP k).drop w

section
variable (τ : Nat → List V)

@[simp] theorem peval_nil : peval τ [] = [] := rfl
@[simp] theorem peval_cons (p : Item) (s : List Item) : peval τ (p :: s) = pe τ p ++ peval τ s := by
  simp [peval]
@[simp] theorem peval_append (s t : List Item) : peval τ (s ++ t) = peval τ s ++ peval τ t := by
  simp [peval]

theorem peval_flipAll (s : List Item) : peval τ (flipAll s) = (peval τ s).reverse := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp only [flipAll, List.map_cons, List.reverse_cons, peval_append, peval_cons, peval_nil,
      List.append_nil, List.reverse_append] at ih ⊢
    rw [ih]; congr 1
    unfold pe; cases p.2 <;> simp

theorem flipAll_append (s t : List Item) : flipAll (s ++ t) = flipAll t ++ flipAll s := by
  simp [flipAll]

theorem take_flipAll (s : List Item) (t : Nat) (ht : t ≤ s.length) :
    (flipAll s).take t = flipAll (s.drop (s.length - t)) := by
  unfold flipAll
  rw [List.take_reverse, List.map_drop]
  simp only [List.length_map]

theorem length_flipAll (s : List Item) : (flipAll s).length = s.length := by simp [flipAll]

/-- head and last vertex at an item boundary -/
theorem head_peval_drop (hτ : ∀ p : Item, pe τ p ≠ []) (d : V) (Z : List Item) (t : Nat)
    (ht : t < Z.length) :
    (peval τ (Z.drop t)).head? = some (patom τ d (fstA Z[t])) := by
  rw [List.drop_eq_getElem_cons ht, peval_cons, List.head?_append]
  generalize Z[t] = q
  have hne := hτ q
  obtain ⟨i, b⟩ := q
  cases b
  · simp only [pe, patom, fstA, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    obtain ⟨x, l, hx⟩ := List.exists_cons_of_ne_nil hne
    rw [hx]; rfl
  · simp only [pe, patom, fstA, ↓reduceIte, ne_eq, List.reverse_eq_nil_iff] at hne ⊢
    rw [List.head?_reverse, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; rfl

theorem last_peval_take (hτ : ∀ p : Item, pe τ p ≠ []) (d : V) (Z : List Item) (t : Nat)
    (ht0 : 0 < t) (ht : t ≤ Z.length) :
    (peval τ (Z.take t)).getLast? = some (patom τ d (lstA Z[t - 1])) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [← List.take_append_getElem (by omega), peval_append,
    List.getLast?_append_of_ne_nil _ (by simpa using hτ Z[s])]
  generalize Z[s] = q
  have hne := hτ q
  obtain ⟨i, b⟩ := q
  cases b
  · simp only [pe, patom, lstA, Bool.false_eq_true, ↓reduceIte, peval_cons, peval_nil,
      List.append_nil, Bool.not_false] at hne ⊢
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; rfl
  · simp only [pe, patom, lstA, ↓reduceIte, peval_cons, peval_nil, List.append_nil, ne_eq,
      List.reverse_eq_nil_iff, Bool.not_true, Bool.false_eq_true] at hne ⊢
    rw [List.getLast?_reverse]
    obtain ⟨x, l, hx⟩ := List.exists_cons_of_ne_nil hne
    rw [hx]; rfl

/-- a 2-opt given by a decomposition aligned with item boundaries `i ≤ j` is the evaluation of
the corresponding word -/
theorem twoOpt_eval (Z : List Item) (i j : Nat) (hij : i ≤ j)
    (X M Y : List V) (hQ : peval τ Z = X ++ M ++ Y) (hX : X.length = (peval τ (Z.take i)).length)
    (hXM : (X ++ M).length = (peval τ (Z.take j)).length) :
    X ++ M.reverse ++ Y = peval τ (Z.take i ++ flipAll ((Z.drop i).take (j - i)) ++ Z.drop j) := by
  have htj : Z.take j = Z.take i ++ (Z.drop i).take (j - i) := by
    rw [← List.take_add]; congr 1; omega
  have hZ : peval τ Z = peval τ (Z.take i) ++ peval τ ((Z.drop i).take (j - i)) ++ peval τ (Z.drop j) := by
    rw [← peval_append, ← peval_append, ← htj, List.take_append_drop]
  rw [hQ, List.append_assoc, List.append_assoc] at hZ
  obtain ⟨h1, h2⟩ := List.append_inj hZ hX
  have hM : M.length = (peval τ ((Z.drop i).take (j - i))).length := by
    rw [htj, peval_append, List.length_append, List.length_append, hX] at hXM; omega
  obtain ⟨h3, h4⟩ := List.append_inj h2 hM
  rw [peval_append, peval_append, peval_flipAll, h1, h3, h4]

theorem exitWord_eval (Z : List Item) (c μ : Nat)
    (X M Y : List V) (hQ : peval τ Z = X ++ M ++ Y)
    (hX : X.length = (peval τ (Z.take (min c μ))).length)
    (hXM : (X ++ M).length = (peval τ (Z.take (max c μ))).length) :
    X ++ M.reverse ++ Y = peval τ (exitWord Z c μ) := by
  unfold exitWord
  split
  · rw [min_eq_left (by omega)] at hX; rw [max_eq_right (by omega)] at hXM
    exact twoOpt_eval τ Z c μ (by omega) X M Y hQ hX hXM
  · rw [min_eq_right (by omega)] at hX; rw [max_eq_left (by omega)] at hXM
    exact twoOpt_eval τ Z μ c (by omega) X M Y hQ hX hXM

end

end Kazazi.KL
