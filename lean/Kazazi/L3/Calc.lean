import Kazazi.L3.Chain

/-!
# The calculus `M_k` of the paper, §10.4, and the chain certificates of Theorem A

**`M_k`.** Worlds, models, the naming rule and the split rules are those of `Calc/` (paper, §6).
Only the leaves change: a leaf is a chain of valid arrangements from `X` to `X'` whose consecutive
members are at junction distance at most `k` (`checkChain`). The leaf rule of §6 (backbite and
rotation moves, `checkLeaf`) is kept as a second kind of leaf; it holds in every graph.

* `Mode`: which split rule is available. `none`: no split (the leaves and the naming rule use no
  degree condition); `dirac`: the Lemma-1 split of `Calc/Split.lean` (needs `δ ≥ n/2`); `ore`: the
  Ore split of `Ore/Calc.lean` (needs Ore's condition).
* `ValidM mode k W`: in every model of `W` in a graph `F` that satisfies the condition of `mode`
  and `(L_k)`, `X ≈_F X'`.
* `checkM_sound : checkM mode k hyps W c = true → ValidM mode k W` (with every `H ∈ hyps` valid).

**Theorem A certificates.** `checkA k r W c`: naming steps followed by chain leaves with at most
`r + 1` arrangements. `checkA_sound` gives `ChainOK k r W`: in every model, in every graph, there is a
`DChain F k r' X X'` with `r' ≤ r`.
-/

namespace Kazazi.Calc

universe u

set_option linter.unusedSectionVars false

inductive Mode
  | none
  | dirac
  | ore
  deriving DecidableEq, Repr

/-- the degree condition that a split rule of `mode` needs -/
def Mode.Holds {V : Type u} [Fintype V] (F : SimpleGraph V) : Mode → Prop
  | .none => True
  | .dirac => Dirac F
  | .ore => Ore F

/-- The claim of a world in `M_k`: `X ≈_F X'` in every model in a graph that satisfies the
condition of `mode` and `(L_k)`. -/
def ValidM (mode : Mode) (k : ℕ) (W : World) : Prop :=
  ∀ (V : Type u) [Fintype V] (F : SimpleGraph V), mode.Holds F → Lk F k →
    ∀ σ : Asg V, Model F W σ → Reach F (σ.eval W W.xArr) (σ.eval W W.xp)

mutual
inductive MCert where
  /-- chain leaf: `X = Z₀, …, Z_r = X'` -/
  | chain (zs : List (List Item))
  /-- move leaf of §6 -/
  | moves (m1 m2 : List Mv)
  | split (Y : List Item) (c c' : Atom) (subs : MCerts)
  | name (i : Nat) (last : Bool) (subs : MCerts)
  /-- the world is one of the separately proved worlds `hyps` -/
  | hyp
inductive MCerts where
  | nil
  | cons (c : MCert) (cs : MCerts)
end

def splitOK : Mode → World → List Item → Atom → Atom → Bool
  | .none, _, _, _, _ => false
  | .dirac, W, Y, _, _ => isArr W Y && !Y.isEmpty
  | .ore, W, Y, c, c' => isArr W Y && !Y.isEmpty && Nat.blt c.1 W.size && Nat.blt c'.1 W.size &&
      !Nat.beq c.1 c'.1

def splitKids : Mode → World → List Item → Atom → Atom → List World
  | .ore, W, Y, c, c' => oreChildren W Y c c'
  | _, W, Y, c, c' => l1Children W Y c c'

mutual
def checkM (mode : Mode) (k : Nat) (hyps : List World) : World → MCert → Bool
  | W, .chain zs => checkChain W k zs
  | W, .moves m1 m2 => checkLeaf W m1 m2
  | W, .split Y c c' subs => splitOK mode W Y c c' && checkAllM mode k hyps (splitKids mode W Y c c') subs
  | W, .name i last subs =>
    W.isSeg i && Nat.blt i W.size && checkAllM mode k hyps (nameChildren W i last) subs
  | W, .hyp => hyps.contains W
def checkAllM (mode : Mode) (k : Nat) (hyps : List World) : List World → MCerts → Bool
  | [], _ => true
  | W :: Ws, .cons c cs => (contra W || checkM mode k hyps W c) && checkAllM mode k hyps Ws cs
  | _ :: _, .nil => false
end

variable {V : Type u} [Fintype V] {F : SimpleGraph V} {W : World} {σ : Asg V}

theorem checkLeaf_model (hM : Model F W σ) {m1 m2 : List Mv} (h : checkLeaf W m1 m2 = true) :
    Reach F (σ.eval W W.xArr) (σ.eval W W.xp) := by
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

theorem split_sound {mode : Mode} (hF : mode.Holds F) (hM : Model F W σ) {Y : List Item}
    {c c' : Atom} (h : splitOK mode W Y c c' = true) : Refines F W σ (splitKids mode W Y c c') := by
  cases mode with
  | none => simp [splitOK] at h
  | dirac =>
    simp only [splitOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    exact l1_sound hF hM h.1 h.2
  | ore =>
    simp only [splitOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨hY, hYne⟩, hc⟩, hc'⟩, hcc⟩ := h
    exact ore_sound hF hM hY hYne hc hc' (Nat.ne_of_beq_eq_false hcc)

section sound
variable (mode : Mode) (k : Nat) (hyps : List World) (hv : ∀ H ∈ hyps, ValidM.{u} mode k H)
include hv

mutual
theorem checkM_sound : ∀ (c : MCert) (W : World), checkM mode k hyps W c = true → ValidM.{u} mode k W
  | .chain zs, W, h => by
    intro V _ F _ hk σ hM
    exact (checkChain_sound hM h).reach hk
  | .moves m1 m2, W, h => by
    intro V _ F _ _ σ hM
    exact checkLeaf_model hM h
  | .split Y c c' subs, W, h => by
    simp only [checkM, Bool.and_eq_true] at h
    intro V _ F hF hk σ hM
    obtain ⟨C, hC, σ', hM', e1, e2⟩ := split_sound hF hM h.1
    rcases checkAllM_sound subs _ h.2 C hC with hc | hv'
    · rw [contra_false hM'] at hc; exact absurd hc (by simp)
    · rw [← e1, ← e2]; exact hv' V F hF hk σ' hM'
  | .name i last subs, W, h => by
    simp only [checkM, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨hseg, hi⟩, hall⟩ := h
    intro V _ F hF hk σ hM
    obtain ⟨C, hC, σ', hM', e1, e2⟩ := name_sound hM hseg hi (last := last)
    rcases checkAllM_sound subs _ hall C hC with hc | hv'
    · rw [contra_false hM'] at hc; exact absurd hc (by simp)
    · rw [← e1, ← e2]; exact hv' V F hF hk σ' hM'
  | .hyp, W, h => by
    simp only [checkM, List.contains_iff_mem] at h
    exact hv W h
theorem checkAllM_sound : ∀ (cs : MCerts) (Ws : List World), checkAllM mode k hyps Ws cs = true →
    ∀ C ∈ Ws, contra C = true ∨ ValidM.{u} mode k C
  | _, [], _ => by simp
  | .cons c cs, W :: Ws, h => by
    simp only [checkAllM, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    intro C hC
    rcases List.mem_cons.1 hC with rfl | hC
    · rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (checkM_sound c C h1)
    · exact checkAllM_sound cs Ws h2 C hC
  | .nil, _ :: _, h => by simp [checkAllM] at h
end

end sound

/-! ### Theorem A: chain certificates -/

/-- In every model of `W`, in every graph, `X` and `X'` are joined by a chain of at most `r` steps
of edge distance at most `k`. -/
def ChainOK (k r : ℕ) (W : World) : Prop :=
  ∀ (V : Type u) [Fintype V] (F : SimpleGraph V) (σ : Asg V), Model F W σ →
    ∃ r' ≤ r, DChain F k r' (σ.eval W W.xArr) (σ.eval W W.xp)

inductive ACert where
  | chain (zs : List (List Item))
  | name (i : Nat) (last : Bool) (a b : ACert)

def checkA (k r : Nat) : World → ACert → Bool
  | W, .chain zs => Nat.ble zs.length (r + 1) && checkChain W k zs
  | W, .name i last a b =>
    W.isSeg i && Nat.blt i W.size &&
      (match nameChildren W i last with
        | [C1, C2] => (contra C1 || checkA k r C1 a) && (contra C2 || checkA k r C2 b)
        | _ => false)

theorem checkA_sound (k r : Nat) : ∀ (c : ACert) (W : World), checkA k r W c = true →
    ChainOK.{u} k r W
  | .chain zs, W, h => by
    simp only [checkA, Bool.and_eq_true, Nat.ble_eq] at h
    intro V _ F σ hM
    exact ⟨zs.length - 1, by omega, checkChain_sound hM h.2⟩
  | .name i last a b, W, h => by
    simp only [checkA, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨hseg, hi⟩, hc⟩ := h
    have hch : nameChildren W i last =
        [W.replace i [false], W.replace i (if last then [true, false] else [false, true])] := rfl
    rw [hch] at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    intro V _ F σ hM
    obtain ⟨C, hC, σ', hM', e1, e2⟩ := name_sound hM hseg hi (last := last)
    rw [hch] at hC
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hC
    have key : contra C = true ∨ ChainOK.{u} k r C := by
      rcases hC with rfl | rfl
      · rcases hc.1 with h' | h'
        · exact Or.inl h'
        · exact Or.inr (checkA_sound k r a _ h')
      · rcases hc.2 with h' | h'
        · exact Or.inl h'
        · exact Or.inr (checkA_sound k r b _ h')
    rcases key with h' | h'
    · rw [contra_false hM'] at h'; exact absurd h' (by simp)
    · rw [← e1, ← e2]; exact h' V F σ' hM'

end Kazazi.Calc
