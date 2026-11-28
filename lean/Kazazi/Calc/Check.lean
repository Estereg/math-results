import Kazazi.Calc.Split

/-!
# Certificates and the checker

A certificate is a tree: a leaf carries two move sequences; an inner node applies the Lemma 1
rule or the naming rule and carries one sub-certificate per generated child (in the order of
generation; children that are syntactically contradictory need no real sub-certificate).

`check_sound : check W c = true → Valid W`.  The checker is a Boolean function evaluated by the
kernel (`decide +kernel`), so a certificate is only a hint: everything is re-derived.
-/

namespace Kazazi.Calc

universe u

set_option linter.unusedSectionVars false

mutual
inductive Cert where
  | leaf (m1 m2 : List Mv)
  | split (Y : List Item) (c c' : Atom) (subs : Certs)
  | name (i : Nat) (last : Bool) (subs : Certs)
  /-- the world is one of the separately proved worlds `hyps` -/
  | hyp
inductive Certs where
  | nil
  | cons (c : Cert) (cs : Certs)
end

/-- a world is contradictory if a non-edge is known adjacent, or a loop is known adjacent -/
def contra (W : World) : Bool :=
  W.NE.any (fun p => pairIn p.1 p.2 (known W)) || (known W).any (fun p => atomEq p.1 p.2)

mutual
def check (hyps : List World) : World → Cert → Bool
  | W, .leaf m1 m2 => checkLeaf W m1 m2
  | W, .split Y c c' subs => isArr W Y && !Y.isEmpty && checkAll hyps (l1Children W Y c c') subs
  | W, .name i last subs =>
    W.isSeg i && Nat.blt i W.size && checkAll hyps (nameChildren W i last) subs
  | W, .hyp => hyps.contains W
def checkAll (hyps : List World) : List World → Certs → Bool
  | [], _ => true
  | W :: Ws, .cons c cs => (contra W || check hyps W c) && checkAll hyps Ws cs
  | _ :: _, .nil => false
end

variable {V : Type u} [Fintype V] {F : SimpleGraph V} {W : World} {σ : Asg V}

theorem contra_false (hM : Model F W σ) : contra W = false := by
  unfold contra
  rw [Bool.or_eq_false_iff]
  constructor
  · rw [List.any_eq_false]
    intro p hp hc
    exact hM.hNE p hp (pairIn_known hM hc)
  · rw [List.any_eq_false]
    intro p hp hc
    rw [atomEq_iff] at hc
    have := known_sound hM p hp
    rw [hc] at this
    exact F.loopless.irrefl _ this

section sound
variable (hyps : List World) (hv : ∀ H ∈ hyps, Valid.{u} H)
include hv

mutual
theorem check_sound : ∀ (c : Cert) (W : World), check hyps W c = true → Valid.{u} W
  | .leaf m1 m2, W, h => checkLeaf_sound h
  | .split Y c c' subs, W, h => by
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨hY, hYne⟩, hall⟩ := h
    intro V _ F hF σ hM
    obtain ⟨C, hC, σ', hM', e1, e2⟩ := l1_sound hF hM hY hYne (c := c) (c' := c')
    rcases checkAll_sound subs _ hall C hC with hc | hv'
    · rw [contra_false hM'] at hc; exact absurd hc (by simp)
    · rw [← e1, ← e2]; exact hv' V F hF σ' hM'
  | .name i last subs, W, h => by
    simp only [check, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨hseg, hi⟩, hall⟩ := h
    intro V _ F hF σ hM
    obtain ⟨C, hC, σ', hM', e1, e2⟩ := name_sound hM hseg hi (last := last)
    rcases checkAll_sound subs _ hall C hC with hc | hv'
    · rw [contra_false hM'] at hc; exact absurd hc (by simp)
    · rw [← e1, ← e2]; exact hv' V F hF σ' hM'
  | .hyp, W, h => by
    simp only [check, List.contains_iff_mem] at h
    exact hv W h
theorem checkAll_sound : ∀ (cs : Certs) (Ws : List World), checkAll hyps Ws cs = true →
    ∀ C ∈ Ws, contra C = true ∨ Valid.{u} C
  | _, [], _ => by simp
  | .cons c cs, W :: Ws, h => by
    simp only [checkAll, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    intro C hC
    rcases List.mem_cons.1 hC with rfl | hC
    · rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (check_sound c C h1)
    · exact checkAll_sound cs Ws h2 C hC
  | .nil, _ :: _, h => by simp [checkAll] at h
end

end sound

/-! ### Naming trees over proved worlds

`checkN hyps W t`: the naming tree `t` reduces `W` to worlds that are contradictory or belong to
`hyps`. Used to split a large certificate into one kernel computation per shape world. -/

inductive NTree where
  | assume
  | skip
  | name (i : Nat) (last : Bool) (a b : NTree)

def checkN (hyps : List World) : World → NTree → Bool
  | W, .assume => hyps.contains W
  | W, .skip => contra W
  | W, .name i last a b =>
    W.isSeg i && Nat.blt i W.size &&
      (match nameChildren W i last with
        | [C1, C2] => checkN hyps C1 a && checkN hyps C2 b
        | _ => false)

theorem checkN_sound (hyps : List World) (hv : ∀ H ∈ hyps, Valid.{u} H) :
    ∀ (t : NTree) (W : World), checkN hyps W t = true → contra W = true ∨ Valid.{u} W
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
    have hCv : contra C = true ∨ Valid.{u} C := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hC
      rcases hC with rfl | rfl
      · exact checkN_sound hyps hv a _ hc.1
      · exact checkN_sound hyps hv b _ hc.2
    rcases hCv with hc' | hv'
    · rw [contra_false hM'] at hc'; exact absurd hc' (by simp)
    · rw [← e1, ← e2]; exact hv' V F hF σ' hM'

theorem checkN_valid (hyps : List World) (hv : ∀ H ∈ hyps, Valid.{u} H) (t : NTree) (W : World)
    (hnc : contra W = false) (h : checkN hyps W t = true) : Valid.{u} W := by
  rcases checkN_sound hyps hv t W h with h' | h'
  · rw [hnc] at h'; exact absurd h' (by simp)
  · exact h'

end Kazazi.Calc
