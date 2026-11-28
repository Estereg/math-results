import Kazazi.Calc.Sem

/-!
# Moves (bb), (rot) and the leaf checker, with soundness

A move acts on an arrangement `s`, optionally reversed first (`flip`; a path and its reversal are
the same path):
* `bb flip k`: backbite at the first vertex of `s` (first vertex of item `s[0]`) with target the
  first vertex of item `s[k]`, `k ≥ 2`; needs the two atoms known adjacent; result
  `(s[0..k))ᴿ ++ s[k..)`.
* `rot flip k`: if the first and the last vertex of `s` are known adjacent, rotate:
  `s[k..) ++ s[0..k)`, `1 ≤ k < |s|` (fact (F2)).

PROOF.md's (bb) and (rot) are the special cases where the atoms are points.
-/

namespace Kazazi.Calc

universe u

set_option linter.unusedSectionVars false

inductive Mv
  | bb (flip : Bool) (k : Nat)
  | rot (flip : Bool) (k : Nat)
  deriving Repr

def applyMv (W : World) (K : List (Atom × Atom)) : Mv → List Item → Option (List Item)
  | .bb f k, s =>
    let s := if f then revArr W s else s
    match s, s[k]? with
    | p :: _, some q =>
      if Nat.ble 2 k && pairIn (W.firstAtom p) (W.firstAtom q) K then
        some (revArr W (s.take k) ++ s.drop k) else none
    | _, _ => none
  | .rot f k, s =>
    let s := if f then revArr W s else s
    match s.head?, s.getLast? with
    | some p, some q =>
      if Nat.ble 1 k && Nat.blt k s.length && pairIn (W.firstAtom p) (W.lastAtom q) K then
        some (s.drop k ++ s.take k) else none
    | _, _ => none

def runMvs (W : World) (K : List (Atom × Atom)) : List Mv → List Item → Option (List Item)
  | [], s => some s
  | m :: ms, s =>
    match applyMv W K m s with
    | some t => runMvs W K ms t
    | none => none

def itemEq (p q : Item) : Bool := Nat.beq p.1 q.1 && (p.2 == q.2)

def arrEq : List Item → List Item → Bool
  | [], [] => true
  | p :: s, q :: t => itemEq p q && arrEq s t
  | _, _ => false

theorem arrEq_iff : ∀ {s t : List Item}, arrEq s t = true ↔ s = t
  | [], [] => by simp [arrEq]
  | [], _ :: _ => by simp [arrEq]
  | _ :: _, [] => by simp [arrEq]
  | p :: s, q :: t => by
    obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
    simp [arrEq, itemEq, arrEq_iff (s := s) (t := t)]

/-- leaf: `X` and `X'` are brought to a common arrangement (up to reversal) by moves. -/
def checkLeaf (W : World) (m1 m2 : List Mv) : Bool :=
  match runMvs W (known W) m1 W.xArr, runMvs W (known W) m2 W.xp with
  | some r1, some r2 => arrEq r1 r2 || arrEq r1 (revArr W r2)
  | _, _ => false

variable {V : Type u} [Fintype V] {F : SimpleGraph V} {W : World} {σ : Asg V}

theorem eval_flip (hM : Model F W σ) (f : Bool) (s : List Item) :
    Reach F (σ.eval W s) (σ.eval W (if f then revArr W s else s)) := by
  cases f
  · exact Reach.rfl'
  · simp only [↓reduceIte, Asg.eval_revArr]; exact reach_reverse _

theorem two_le_length_eval (hM : Model F W σ) {p q : Item} {s : List Item} :
    2 ≤ (σ.eval W (p :: q :: s)).length := by
  have h1 := List.length_pos_iff.2 (Asg.evalItem_ne hM p)
  have h2 := List.length_pos_iff.2 (Asg.evalItem_ne hM q)
  simp only [Asg.eval_cons, List.length_append]; omega

theorem eval_ne_nil (hM : Model F W σ) {s : List Item} (hs : s ≠ []) : σ.eval W s ≠ [] := by
  obtain ⟨p, s, rfl⟩ := List.exists_cons_of_ne_nil hs
  simp [Asg.evalItem_ne hM p]

theorem eval_head (hM : Model F W σ) {p : Item} {s : List Item} :
    (σ.eval W (p :: s)).head? = some (σ.atom W (W.firstAtom p)) := by
  rw [Asg.eval_cons, List.head?_append, Asg.evalItem_head hM]; rfl

theorem eval_last (hM : Model F W σ) {s : List Item} {q : Item} (hq : s.getLast? = some q) :
    (σ.eval W s).getLast? = some (σ.atom W (W.lastAtom q)) := by
  obtain ⟨s', rfl⟩ := List.getLast?_eq_some_iff.1 hq
  rw [Asg.eval_append, List.getLast?_append_of_ne_nil _ (by simp [Asg.evalItem_ne hM q])]
  simpa using Asg.evalItem_last hM q

theorem applyMv_sound (hM : Model F W σ) {m : Mv} {s t : List Item}
    (hs : IsHamPath F (σ.eval W s)) (h : applyMv W (known W) m s = some t) :
    Reach F (σ.eval W s) (σ.eval W t) := by
  cases m with
  | bb f k =>
    have hf := eval_flip hM f s
    simp only [applyMv] at h
    generalize hs' : (if f then revArr W s else s) = s' at h hf
    rcases s' with _ | ⟨p, s''⟩
    · simp at h
    cases hk : (p :: s'')[k]? with
    | none => simp only [hk] at h; simp at h
    | some q =>
      simp only [hk, Bool.and_eq_true, Nat.ble_eq] at h
      split at h
      · rename_i hc
        obtain ⟨h2k, hpq⟩ := hc
        cases h
        have hklt : k < (p :: s'').length := (List.getElem?_eq_some_iff.1 hk).1
        have hsplit : p :: s'' = (p :: s'').take k ++ (p :: s'').drop k := (List.take_append_drop _ _).symm
        obtain ⟨q', s3, htk⟩ : ∃ q' s3, (p :: s'').take k = p :: q' :: s3 := by
          rcases k with _ | _ | k
          · omega
          · omega
          · rcases s'' with _ | ⟨q', s3⟩
            · simp at hklt
            · exact ⟨q', s3.take k, by simp⟩
        have hdr : ((p :: s'').drop k).head? = some q := by
          rw [List.head?_drop]; exact hk
        obtain ⟨s4, hdr'⟩ := List.head?_eq_some_iff.1 hdr
        have hadj := pairIn_known hM hpq
        have hbb := front_block (G := F) (σ.eval W ((p :: s'').take k)) (σ.eval W ((p :: s'').drop k))
          _ _ (by rw [htk]; exact two_le_length_eval hM) (by rw [htk]; exact eval_head hM)
          (by rw [hdr']; exact eval_head hM) hadj
        rw [← Asg.eval_append, ← hsplit, ← Asg.eval_revArr] at hbb
        rw [Asg.eval_append]
        exact hf.trans hbb.reach
      · simp at h
  | rot f k =>
    have hf := eval_flip hM f s
    simp only [applyMv] at h
    generalize hs' : (if f then revArr W s else s) = s' at h hf
    have hs'H : IsHamPath F (σ.eval W s') := hf.isHamPath hs
    match hh : s'.head?, hl : s'.getLast? with
    | none, _ => simp [hh] at h
    | some _, none => simp [hh, hl] at h
    | some p, some q =>
      simp only [hh, hl, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
      split at h
      · rename_i hc
        obtain ⟨⟨h1k, hklen⟩, hpq⟩ := hc
        cases h
        have hadj := pairIn_known hM hpq
        have hsplit : s' = s'.take k ++ s'.drop k := (List.take_append_drop _ _).symm
        have hA : s'.take k ≠ [] := by
          intro h0; rw [List.take_eq_nil_iff] at h0; rcases h0 with h0 | h0
          · omega
          · subst h0; simp at hklen
        have hB : s'.drop k ≠ [] := by
          intro h0; rw [List.drop_eq_nil_iff] at h0; omega
        have hrot := reach_rotate (G := F) (A := σ.eval W (s'.take k)) (B := σ.eval W (s'.drop k))
          (eval_ne_nil hM hA) (eval_ne_nil hM hB)
          (by rw [← Asg.eval_append, ← hsplit]; exact hs'H.2.2)
          (by
            rw [← Asg.eval_append, ← hsplit]
            intro x hx y hy
            obtain ⟨s5, rfl⟩ := List.head?_eq_some_iff.1 hh
            rw [eval_head hM] at hx
            rw [eval_last hM hl] at hy
            cases hx; cases hy; exact hadj)
        rw [← Asg.eval_append, ← hsplit] at hrot
        rw [Asg.eval_append]
        exact hf.trans hrot
      · simp at h

theorem runMvs_sound (hM : Model F W σ) :
    ∀ {ms : List Mv} {s t : List Item}, IsHamPath F (σ.eval W s) →
      runMvs W (known W) ms s = some t → Reach F (σ.eval W s) (σ.eval W t)
  | [], s, t, _, h => by simp only [runMvs, Option.some.injEq] at h; subst h; exact Reach.rfl'
  | m :: ms, s, t, hs, h => by
    simp only [runMvs] at h
    split at h
    · rename_i t' ht'
      have h1 := applyMv_sound hM hs ht'
      exact h1.trans (runMvs_sound hM (h1.isHamPath hs) h)
    · simp at h

theorem checkLeaf_sound {m1 m2 : List Mv} (h : checkLeaf W m1 m2 = true) : Valid.{u} W := by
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

end Kazazi.Calc
