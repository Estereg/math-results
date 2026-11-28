import Kazazi.L3.Defs
import Kazazi.Ore.Calc

/-!
# Chains of valid arrangements (paper, §10.2, Lemma `lem:ports`, and the leaf rule of §10.4)

For a world `W`:
* an arrangement `z` is **valid** (`validArr W z`) if it contains every item once and each of its
  junctions (last atom of an item, first atom of the next) is known adjacent (`known W`: a fact of
  `E`, or a junction of `X` or of `X'`);
* the **junction distance** `jdist W a b` is the number of junctions of `a` that are not junctions of
  `b` (as unordered atom pairs);
* `checkChain W k zs`: `zs` is a chain `X = Z₀, …, Z_r = X'` of valid arrangements with junction
  distance at most `k` between consecutive ones.

Soundness (`checkChain_sound`): in every model of `W`, in every graph, the chain evaluates to a
`DChain F k r X X'` of Hamiltonian paths. The two facts behind it are Lemma `lem:ports` of the
paper: a valid arrangement evaluates to a Hamiltonian path (`validArr_ham`), and the edge distance
is at most the junction distance (`edgeDist_le_jdist`). No degree condition is used.
-/

namespace Kazazi.Calc

universe u

set_option linter.unusedSectionVars false

/-- `z` is a valid arrangement of `W`. -/
def validArr (W : World) (z : List Item) : Bool :=
  isArr W z && (consec W z).all (fun p => pairIn p.1 p.2 (known W))

/-- junction distance: junctions of `a` that are not junctions of `b` -/
def jdist (W : World) (a b : List Item) : Nat :=
  (consec W a).countP (fun p => !pairIn p.1 p.2 (consec W b))

def stepsOK (W : World) (k : Nat) : List (List Item) → Bool
  | a :: b :: r => Nat.ble (jdist W a b) k && stepsOK W k (b :: r)
  | _ => true

/-- a chain `X = Z₀, …, Z_r = X'` of valid arrangements, consecutive ones at junction distance
`≤ k`. -/
def checkChain (W : World) (k : Nat) (zs : List (List Item)) : Bool :=
  match zs.head?, zs.getLast? with
  | some a, some b => arrEq a W.xArr && arrEq b W.xp && zs.all (validArr W) && stepsOK W k zs
  | _, _ => false

theorem infix_flatMap_mem {α β : Type*} {f : α → List β} {a : α} {l : List α} (h : a ∈ l) :
    f a <:+: l.flatMap f := by
  rw [List.flatMap_def]; exact List.infix_of_mem_flatten (List.mem_map_of_mem h)

variable {V : Type u} [Fintype V] {F : SimpleGraph V} {W : World} {σ : Asg V}

theorem item_chain (hM : Model F W σ) (i : Nat) : (σ.item W i).IsChain F.Adj := by
  by_cases hi : i < W.size
  · have h := hM.hX.2.2
    rw [eval_xArr_flatMap] at h
    exact h.infix (infix_flatMap_mem (List.mem_range.2 hi))
  · have : W.isSeg i = false := by
      unfold World.isSeg
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by unfold World.size at hi; omega)]
      rfl
    simp [Asg.item, this]

theorem evalItem_chain (hM : Model F W σ) (p : Item) : (σ.evalItem W p).IsChain F.Adj := by
  unfold Asg.evalItem
  split
  · exact chain_reverse_iff.2 (item_chain hM p.1)
  · exact item_chain hM p.1

theorem eval_chain (hM : Model F W σ) : ∀ s : List Item,
    (∀ pr ∈ consec W s, F.Adj (σ.atom W pr.1) (σ.atom W pr.2)) → (σ.eval W s).IsChain F.Adj
  | [], _ => by simp
  | [p], _ => by simpa using evalItem_chain hM p
  | p :: q :: r, h => by
    rw [Asg.eval_cons]
    refine List.isChain_append.2 ⟨evalItem_chain hM p, eval_chain hM (q :: r) (fun pr hpr =>
      h pr (by simp only [consec]; exact List.mem_cons_of_mem _ hpr)), ?_⟩
    intro x hx y hy
    rw [Asg.evalItem_last hM p, Option.mem_def, Option.some.injEq] at hx
    rw [eval_head hM, Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    exact h (W.lastAtom p, W.firstAtom q) (by simp [consec])

/-- **A valid arrangement is a Hamiltonian path** of the model graph. -/
theorem validArr_ham (hM : Model F W σ) {z : List Item} (h : validArr W z = true) :
    IsHamPath F (σ.eval W z) := by
  simp only [validArr, Bool.and_eq_true, List.all_eq_true] at h
  have hperm := σ.eval_perm W (isArr_perm h.1)
  refine ⟨hperm.nodup_iff.2 hM.hX.1, fun x => hperm.mem_iff.2 (hM.hX.2.1 x), ?_⟩
  exact eval_chain hM z (fun pr hpr => pairIn_known hM (h.2 pr hpr))

theorem evalItem_infix {s : List Item} {p : Item} (hp : p ∈ s) : σ.evalItem W p <:+: σ.eval W s := by
  unfold Asg.eval; exact infix_flatMap_mem hp

theorem mem_pathEdges_evalItem {p : Item} {e : Sym2 V} :
    e ∈ pathEdges (σ.evalItem W p) ↔ e ∈ pathEdges (σ.item W p.1) := by
  unfold Asg.evalItem; split
  · exact mem_pathEdges_reverse
  · exact Iff.rfl

theorem mem_pathEdges_eval (hM : Model F W σ) {e : Sym2 V} : ∀ {s : List Item},
    e ∈ pathEdges (σ.eval W s) →
      (∃ p ∈ s, e ∈ pathEdges (σ.item W p.1)) ∨
      ∃ pr ∈ consec W s, e = s(σ.atom W pr.1, σ.atom W pr.2)
  | [], h => by simp at h
  | [p], h => by
    left; exact ⟨p, by simp, mem_pathEdges_evalItem.1 (by simpa using h)⟩
  | p :: q :: r, h => by
    rw [Asg.eval_cons, mem_pathEdges_append] at h
    rcases h with h | h | ⟨a, ha, b, hb, rfl⟩
    · left; exact ⟨p, by simp, mem_pathEdges_evalItem.1 h⟩
    · rcases mem_pathEdges_eval hM h with ⟨p', hp', h'⟩ | ⟨pr, hpr, h'⟩
      · left; exact ⟨p', List.mem_cons_of_mem _ hp', h'⟩
      · right; exact ⟨pr, by simp only [consec]; exact List.mem_cons_of_mem _ hpr, h'⟩
    · right
      rw [Asg.evalItem_last hM p, Option.mem_def, Option.some.injEq] at ha
      rw [eval_head hM, Option.mem_def, Option.some.injEq] at hb
      subst ha hb
      exact ⟨(W.lastAtom p, W.firstAtom q), by simp [consec], rfl⟩

theorem junction_mem_pathEdges (hM : Model F W σ) : ∀ {s : List Item} {pr : Atom × Atom},
    pr ∈ consec W s → s(σ.atom W pr.1, σ.atom W pr.2) ∈ pathEdges (σ.eval W s)
  | [], _, h => by simp [consec] at h
  | [_], _, h => by simp [consec] at h
  | p :: q :: r, pr, h => by
    rw [Asg.eval_cons, pathEdges_append_of (Asg.evalItem_last hM p) (eval_head hM)]
    simp only [consec, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (junction_mem_pathEdges hM h))

/-- **Edge distance is at most junction distance** (Lemma `lem:ports`). -/
theorem edgeDist_le_jdist (hM : Model F W σ) {a b : List Item} (ha : isArr W a = true)
    (hb : isArr W b = true) : edgeDist (σ.eval W a) (σ.eval W b) ≤ jdist W a b := by
  classical
  set l := ((consec W a).filter (fun p => !pairIn p.1 p.2 (consec W b))).map
    (fun pr => s(σ.atom W pr.1, σ.atom W pr.2)) with hl
  have hsub : {e : Sym2 V | e ∈ pathEdges (σ.eval W a) ∧ e ∉ pathEdges (σ.eval W b)} ⊆
      (l.toFinset : Set (Sym2 V)) := by
    rintro e ⟨he, hne⟩
    rcases mem_pathEdges_eval hM he with ⟨p, hp, h'⟩ | ⟨pr, hpr, rfl⟩
    · exfalso
      have hpa : p.1 ∈ b.map Prod.fst := by
        have := ((isArr_perm ha).trans (isArr_perm hb).symm).mem_iff.1 (List.mem_map_of_mem hp)
        exact this
      obtain ⟨q, hq, hq1⟩ := List.mem_map.1 hpa
      apply hne
      apply pathEdges_infix (evalItem_infix (W := W) (σ := σ) hq)
      rw [mem_pathEdges_evalItem, hq1]; exact h'
    · simp only [hl, List.coe_toFinset, List.mem_map, List.mem_filter,
        Bool.not_eq_true']
      refine ⟨pr, ⟨hpr, ?_⟩, rfl⟩
      cases hc : pairIn pr.1 pr.2 (consec W b)
      · rfl
      · exfalso; apply hne
        rcases pairIn_sound hc with h | h
        · exact junction_mem_pathEdges hM h
        · rw [Sym2.eq_swap]; exact junction_mem_pathEdges hM h
  unfold edgeDist
  calc _ ≤ (l.toFinset : Set (Sym2 V)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = l.toFinset.card := Set.ncard_coe_finset _
    _ ≤ l.length := List.toFinset_card_le _
    _ = jdist W a b := by simp [hl, jdist, List.countP_eq_length_filter]

theorem validArr_isArr {z : List Item} (h : validArr W z = true) : isArr W z = true := by
  simp only [validArr, Bool.and_eq_true] at h; exact h.1

theorem steps_sound (hM : Model F W σ) {k : Nat} : ∀ (z : List Item) (rest : List (List Item)),
    (∀ y ∈ z :: rest, validArr W y = true) → stepsOK W k (z :: rest) = true →
      ∀ b, (z :: rest).getLast? = some b → DChain F k rest.length (σ.eval W z) (σ.eval W b)
  | z, [], hv, _, b, hb => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hb
    subst hb
    exact .refl (validArr_ham hM (hv _ (by simp)))
  | z, y :: rest, hv, hs, b, hb => by
    simp only [stepsOK, Bool.and_eq_true, Nat.ble_eq] at hs
    have hz := hv z (by simp)
    have hy := hv y (by simp)
    refine .step (validArr_ham hM hz) ((edgeDist_le_jdist hM (validArr_isArr hz)
      (validArr_isArr hy)).trans hs.1) (steps_sound hM y rest ?_ hs.2 b ?_)
    · intro x hx; exact hv x (List.mem_cons_of_mem _ hx)
    · rw [List.getLast?_cons_cons] at hb; exact hb

/-- **Soundness of chain leaves**: in every model, in every graph, the chain gives a `DChain` from
`X` to `X'` with `|zs| - 1` steps. -/
theorem checkChain_sound (hM : Model F W σ) {k : Nat} {zs : List (List Item)}
    (h : checkChain W k zs = true) :
    DChain F k (zs.length - 1) (σ.eval W W.xArr) (σ.eval W W.xp) := by
  unfold checkChain at h
  split at h
  · rename_i a b ha hb
    simp only [Bool.and_eq_true, arrEq_iff, List.all_eq_true] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hv⟩, hs⟩ := h
    obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.1 ha
    simpa using steps_sound hM _ rest hv hs _ hb
  · simp at h

end Kazazi.Calc
