import Kazazi.L3.Calc
import Kazazi.KL.Main
import Mathlib.Data.List.SplitBy
import Mathlib.Data.List.Sort

/-!
# Pure worlds (paper, §10.4): `(L_k)` from certified block patterns

Let `X, X'` be Hamiltonian paths. Cut `X` at every edge that `X'` does not contain. This gives
`t ≤ d(X,X') + 1` non-empty **blocks** `B₀, …, B_{t-1}` (`decomp`). Every block is traversed by `X'`
contiguously, forward or backward (`chain_infix`), so `X'` is a signed permutation `π` of the blocks
(`assemble`). Hence `(X, X')` is a model of the world `pureW t π`: `t` segments in the order of
`X`, the arrangement `π` as `X'`, and no facts.

`lk_succ`: if for every `t ≤ k + 2` and every signed permutation `π` of `t` blocks, `pureW t π` or
the same world with `X'` reversed is valid in `M_k`, then `(L_k)` implies `(L_{k+1})` in every graph
that satisfies the condition of the split mode. The certificates (`Kazazi/L3/Step*`) reduce
`pureW t π` to the paper's pure worlds with the naming rule; this replaces the computer check of
the pure cover (Lemma 4.1 of `research-k3/REPORT.md`). `lk_zero`: `(L_0)` holds in every graph.
-/

namespace Kazazi

open Kazazi.Calc Kazazi.KL

universe u

set_option linter.unusedSectionVars false

/-! ### signed permutations -/

/-- the items `(i, d)` with `i < t` -/
def itemsBelow (t : Nat) : List Item := (List.range t).flatMap (fun i => [(i, false), (i, true)])

/-- all lists of length `n` over `A` -/
def tuples (A : List Item) : Nat → List (List Item)
  | 0 => [[]]
  | n + 1 => (tuples A n).flatMap (fun s => A.map (· :: s))

theorem mem_tuples {A : List Item} : ∀ {n : Nat} {π : List Item},
    π ∈ tuples A n ↔ π.length = n ∧ ∀ q ∈ π, q ∈ A
  | 0, π => by cases π <;> simp [tuples]
  | n + 1, π => by
    rcases π with _ | ⟨q, π⟩
    · simp [tuples]
    · simp only [tuples, List.mem_flatMap, List.mem_map, List.cons.injEq, List.length_cons,
        List.mem_cons, forall_eq_or_imp, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨s, hs, q', hq', rfl, rfl⟩
        exact ⟨(mem_tuples.1 hs).1, hq', (mem_tuples.1 hs).2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨π, mem_tuples.2 ⟨h1, h3⟩, q, h2, rfl, rfl⟩

/-- the indices of `π` are a permutation of `0, …, t-1` -/
def isPermIdx (t : Nat) (π : List Item) : Bool :=
  natListEq ((π.map Prod.fst).insertionSort (· ≤ ·)) (List.range t)

theorem isPermIdx_iff {t : Nat} {π : List Item} :
    isPermIdx t π = true ↔ (π.map Prod.fst).Perm (List.range t) := by
  unfold isPermIdx
  rw [natListEq_iff]
  constructor
  · intro h; rw [← h]; exact (List.perm_insertionSort _ _).symm
  · intro h
    exact List.Perm.eq_of_sortedLE List.sortedLE_insertionSort List.pairwise_le_range.sortedLE
      ((List.perm_insertionSort _ _).trans h)

/-- the signed permutations of `t` blocks -/
def signedPerms (t : Nat) : List (List Item) := (tuples (itemsBelow t) t).filter (isPermIdx t)

theorem mem_signedPerms {t : Nat} {π : List Item} :
    π ∈ signedPerms t ↔ (π.map Prod.fst).Perm (List.range t) := by
  rw [signedPerms, List.mem_filter, isPermIdx_iff, mem_tuples]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨by simpa using h.length_eq, fun q hq => ?_⟩, h⟩
    have hq' : q.1 < t := List.mem_range.1 (h.mem_iff.1 (List.mem_map_of_mem hq))
    obtain ⟨i, b⟩ := q
    simp only [itemsBelow, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff,
      or_false]
    exact ⟨i, hq', by cases b <;> simp⟩

theorem flipAll_mem_signedPerms {t : Nat} {π : List Item} (h : π ∈ signedPerms t) :
    flipAll π ∈ signedPerms t := by
  rw [mem_signedPerms] at *
  have : (flipAll π).map Prod.fst = (π.map Prod.fst).reverse := by
    simp [flipAll, List.map_reverse, Function.comp_def]
  rw [this]; exact (List.reverse_perm _).trans h

/-! ### the pure world of a signed permutation -/

def pureG (t : Nat) (π : List Item) : GWorld := ⟨zP t, π, [], []⟩

/-- `t` segments in the order of `X`, `X' = π`, no facts. -/
def pureW (t : Nat) (π : List Item) : World := toWorld (pureG t π)

theorem covers_pureG {t : Nat} {π : List Item} (h : π ∈ signedPerms t) :
    covers (pureG t π) = true := by
  rw [mem_signedPerms] at h
  simp only [covers, pureG, List.append_nil, List.all_nil, Bool.and_true, List.all_eq_true]
  intro q hq
  have hq' : q.1 < t := List.mem_range.1 (h.mem_iff.1 (List.mem_map_of_mem hq))
  simp only [occurs, zP, List.any_map, List.any_eq_true, List.mem_range, Function.comp_apply,
    beq_iff_eq]
  exact ⟨q.1, hq', rfl⟩

/-! ### list lemmas -/

variable {V : Type u}

theorem flatMap_range_getD_nil : ∀ l : List (List V),
    (List.range l.length).flatMap (fun i => l.getD i []) = l.flatten
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getD_cons_zero, List.flatten_cons, Function.comp_def, List.getD_cons_succ]
    rw [flatMap_range_getD_nil l]

theorem peval_zP_getD (l : List (List V)) :
    peval (fun i => l.getD i []) (zP l.length) = l.flatten := by
  rw [← flatMap_range_getD_nil l]
  simp [peval, zP, pe, List.flatMap_map]

theorem getLastD_eq_of_ne {a : List V} (h : a ≠ []) (d : V) : a.getLastD d = a.getLast h := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast h]; rfl

theorem headD_eq_of_ne {a : List V} (h : a ≠ []) (d : V) : a.headD d = a.head h := by
  cases a with
  | nil => exact absurd rfl h
  | cons x a => rfl

/-- the junction edges of a list of blocks -/
def junc (d0 : V) : List (List V) → List (Sym2 V)
  | a :: b :: r => s(a.getLastD d0, b.headD d0) :: junc d0 (b :: r)
  | _ => []

theorem junc_length (d0 : V) : ∀ bs : List (List V), (junc d0 bs).length = bs.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: r => by
    simp only [junc, List.length_cons, junc_length d0 (b :: r)]; omega

theorem junc_sublist (d0 : V) : ∀ bs : List (List V), [] ∉ bs →
    (junc d0 bs).Sublist (pathEdges bs.flatten)
  | [], _ => List.nil_sublist _
  | [_], _ => List.nil_sublist _
  | a :: b :: r, hne => by
    have ha : a ≠ [] := fun h => hne (h ▸ List.mem_cons_self)
    have hb : b ≠ [] := fun h => hne (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hne' : [] ∉ b :: r := fun h => hne (List.mem_cons_of_mem _ h)
    rw [List.flatten_cons, pathEdges_append_of (a := a.getLastD d0) (b := b.headD d0)
      (by rw [getLastD_eq_of_ne ha d0]; exact List.getLast?_eq_getLast ha)
      (by rw [List.flatten_cons, List.head?_append, headD_eq_of_ne hb d0,
            List.head?_eq_some_head hb]; rfl)]
    exact ((junc_sublist d0 (b :: r) hne').cons₂ _).trans (List.sublist_append_right _ _)

theorem junc_not_mem (d0 : V) {r : V → V → Bool} {Q : List V}
    (hr : ∀ x y, r x y = false → s(x, y) ∉ pathEdges Q) : ∀ bs : List (List V),
    bs.IsChain (fun a b => ∃ ha hb, r (a.getLast ha) (b.head hb) = false) →
    ∀ e ∈ junc d0 bs, e ∉ pathEdges Q
  | [], _ => by simp [junc]
  | [_], _ => by simp [junc]
  | a :: b :: bs, hc => by
    intro e he
    simp only [junc, List.mem_cons] at he
    have hc' := List.isChain_cons_cons.1 hc
    rcases he with rfl | he
    · obtain ⟨ha, hb, hf⟩ := hc'.1
      rw [getLastD_eq_of_ne ha, headD_eq_of_ne hb]
      exact hr _ _ hf
    · exact junc_not_mem d0 hr (b :: bs) hc'.2 e he

theorem length_le_ncard {l : List (Sym2 V)} (hnd : l.Nodup) {S : Set (Sym2 V)}
    (hS : ∀ e ∈ l, e ∈ S) (hfin : S.Finite) : l.length ≤ S.ncard := by
  classical
  rw [← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun e he => hS e (by simpa using he)) hfin

/-- a block whose consecutive pairs are edges of `X'` is traversed by `X'` in one direction -/
theorem chain_infix_core {X' : List V} (hX' : X'.Nodup) {y z : V} {D : List V}
    (hin : (z :: D) <:+: X') (hyz : s(y, z) ∈ pathEdges X') (hy : y ∉ z :: D) :
    (y :: z :: D) <:+: X' ∨ (y :: z :: D).reverse <:+: X' := by
  obtain ⟨P, Q, hPQ⟩ := hin
  obtain ⟨L, a, b, R, hL, he⟩ := mem_pathEdges.1 hyz
  have hz : P ++ z :: (D ++ Q) = X' := by rw [← hPQ]; simp
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h2 : (L ++ [y]) ++ z :: R = P ++ z :: (D ++ Q) := by rw [hz, hL]; simp
    obtain ⟨h3, h4⟩ := pos_unique (by rw [h2, hz]; exact hX') h2
    left; exact ⟨L, Q, by rw [← hz, ← h3]; simp⟩
  · have h2 : L ++ z :: y :: R = P ++ z :: (D ++ Q) := by rw [hz, hL]
    obtain ⟨h3, h4⟩ := pos_unique (by rw [h2, hz]; exact hX') h2
    rcases D with _ | ⟨d, D⟩
    · right; exact ⟨L, R, by rw [hL]; simp⟩
    · simp only [List.cons_append, List.cons.injEq] at h4
      exact absurd (h4.1 ▸ List.mem_cons_of_mem _ List.mem_cons_self) hy

theorem chain_infix {X' : List V} (hX' : X'.Nodup) : ∀ {B : List V}, B ≠ [] → B.Nodup →
    B.IsChain (fun x y => s(x, y) ∈ pathEdges X') → (∀ x ∈ B, x ∈ X') →
    B <:+: X' ∨ B.reverse <:+: X'
  | [], h, _, _, _ => absurd rfl h
  | [y], _, _, _, hm => by
    obtain ⟨L, R, h⟩ := List.append_of_mem (hm y List.mem_cons_self)
    left; exact ⟨L, R, by rw [h]; simp⟩
  | y :: z :: D, _, hnd, hch, hm => by
    have hy : y ∉ z :: D := (List.nodup_cons.1 hnd).1
    have hch' := List.isChain_cons_cons.1 hch
    have ih := chain_infix hX' (B := z :: D) (by simp) (List.nodup_cons.1 hnd).2 hch'.2
      (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    rcases ih with ih | ih
    · exact chain_infix_core hX' ih hch'.1 hy
    · have h := chain_infix_core (X' := X'.reverse) (List.nodup_reverse.2 hX')
        (by simpa using List.reverse_infix.2 ih) (mem_pathEdges_reverse.2 hch'.1) hy
      rcases h with h | h
      · right; simpa using List.reverse_infix.2 h
      · left; simpa using List.reverse_infix.2 h

theorem infix_of_disjoint {b c r : List V} (h : b <:+: c ++ r) (hd : ∀ x ∈ b, x ∉ c)
    (hb : b ≠ []) : b <:+: r := by
  obtain ⟨A, C, hAC⟩ := h
  rw [List.append_assoc] at hAC
  rcases List.append_eq_append_iff.1 hAC with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · rcases as with _ | ⟨x, as⟩
    · exact ⟨[], C, by simpa using h2⟩
    · exfalso
      obtain ⟨y, b', rfl⟩ := List.exists_cons_of_ne_nil hb
      simp only [List.cons_append, List.cons.injEq] at h2
      exact hd y List.mem_cons_self (by rw [h1, h2.1]; simp)
  · exact ⟨bs, C, by rw [h2]; simp⟩

theorem prefix_of_head {C Y : List V} {x : V} (h : C <:+: x :: Y) (hx : x ∈ C)
    (hnd : (x :: Y).Nodup) : ∃ R, x :: Y = C ++ R := by
  obtain ⟨A, D, hAD⟩ := h
  rcases A with _ | ⟨a, A⟩
  · exact ⟨D, by simpa using hAD.symm⟩
  · exfalso
    simp only [List.cons_append, List.cons.injEq, List.append_assoc] at hAD
    obtain ⟨rfl, h2⟩ := hAD
    rw [← h2] at hnd
    exact (List.nodup_cons.1 hnd).1 (List.mem_append_right _ (List.mem_append_left _ hx))

/-- `X'` is a signed permutation of the blocks. -/
theorem assemble (τ : Nat → List V) : ∀ (n : Nat) (Y : List V) (S : List Nat), Y.length ≤ n →
    Y.Nodup → S.Nodup → (∀ i ∈ S, τ i ≠ []) → (S.flatMap τ).Perm Y →
    (∀ i ∈ S, τ i <:+: Y ∨ (τ i).reverse <:+: Y) →
    ∃ π : List Item, (π.map Prod.fst).Perm S ∧ Y = peval τ π
  | n, [], S, _, _, _, hne, hp, _ => by
    have : S.flatMap τ = [] := List.Perm.eq_nil hp
    rcases S with _ | ⟨i, S⟩
    · exact ⟨[], List.Perm.refl _, rfl⟩
    · simp only [List.flatMap_cons, List.append_eq_nil_iff] at this
      exact absurd this.1 (hne i List.mem_cons_self)
  | 0, _ :: _, _, hlen, _, _, _, _, _ => by simp at hlen
  | n + 1, x :: Y, S, hlen, hY, hS, hne, hp, hinf => by
    classical
    have hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ z ∈ τ i, z ∉ τ j := by
      have hnd := (hp.nodup_iff.2 hY)
      rw [List.nodup_flatMap] at hnd
      intro i hi j hj hij z hzi hzj
      have : Std.Symm (fun a b => (τ a).Disjoint (τ b)) := ⟨fun _ _ h => h.symm⟩
      exact (List.Pairwise.forall (R := fun a b => (τ a).Disjoint (τ b)) hnd.2 hi hj hij) hzi hzj
    obtain ⟨i, hi, hxi⟩ : ∃ i ∈ S, x ∈ τ i := by
      have := hp.mem_iff.2 List.mem_cons_self
      simpa [List.mem_flatMap] using this
    obtain ⟨c, flag, hc, hcτ⟩ : ∃ c flag, (c <:+: x :: Y) ∧ c = pe τ (i, flag) := by
      rcases hinf i hi with h | h
      · exact ⟨τ i, false, h, rfl⟩
      · exact ⟨(τ i).reverse, true, h, rfl⟩
    have hxc : x ∈ c := by rw [hcτ]; cases flag <;> simpa [pe] using hxi
    have hcperm : c.Perm (τ i) := by rw [hcτ]; cases flag <;> simp [pe, List.reverse_perm]
    obtain ⟨R, hR⟩ := prefix_of_head hc hxc hY
    have hcne : c ≠ [] := List.ne_nil_of_mem hxc
    have hS' : S.Perm (i :: S.erase i) := List.perm_cons_erase hi
    have hpR : ((S.erase i).flatMap τ).Perm R := by
      have h1 : (S.flatMap τ).Perm (τ i ++ (S.erase i).flatMap τ) := by
        simpa using hS'.flatMap_right τ
      have h2 : (τ i ++ (S.erase i).flatMap τ).Perm (τ i ++ R) := by
        refine (h1.symm.trans hp).trans ?_
        rw [hR]; exact hcperm.append_right R
      exact (List.perm_append_left_iff _).1 h2
    have hYR : (x :: Y) = c ++ R := hR
    have hRnd : R.Nodup := by rw [hYR] at hY; exact (List.nodup_append.1 hY).2.1
    have hRlen : R.length ≤ n := by
      have := congrArg List.length hYR
      simp only [List.length_cons, List.length_append] at this
      have := List.length_pos_iff.2 hcne
      simp only [List.length_cons] at hlen; omega
    have hinf' : ∀ j ∈ S.erase i, τ j <:+: R ∨ (τ j).reverse <:+: R := by
      intro j hj
      have hjS : j ∈ S := List.mem_of_mem_erase hj
      have hji : j ≠ i := fun h => (List.Nodup.not_mem_erase hS) (h ▸ hj)
      have hdc : ∀ z ∈ τ j, z ∉ c := fun z hz hzc =>
        hdisj j hjS i hi hji z hz (hcperm.mem_iff.1 hzc)
      rw [hYR] at hinf
      rcases hinf j hjS with h | h
      · exact Or.inl (infix_of_disjoint h hdc (hne j hjS))
      · exact Or.inr (infix_of_disjoint h (fun z hz => hdc z (List.mem_reverse.1 hz))
          (by simpa using hne j hjS))
    obtain ⟨π', hπ', hRπ⟩ := assemble τ n R (S.erase i) hRlen hRnd (hS.erase i)
      (fun j hj => hne j (List.mem_of_mem_erase hj)) hpR hinf'
    refine ⟨(i, flag) :: π', ?_, ?_⟩
    · simp only [List.map_cons]; exact (hπ'.cons i).trans hS'.symm
    · rw [hYR, hRπ, hcτ]; rfl

/-- **Decomposition into blocks.** -/
theorem decomp {X X' : List V} (hXn : X.Nodup) (hX'n : X'.Nodup) (hmem : ∀ x, x ∈ X ↔ x ∈ X')
    (hne : X ≠ []) :
    ∃ t, 1 ≤ t ∧ t ≤ edgeDist X X' + 1 ∧ ∃ π ∈ signedPerms t, ∃ τ : Nat → List V,
      (∀ i < t, τ i ≠ []) ∧ X = peval τ (zP t) ∧ X' = peval τ π := by
  classical
  set r : V → V → Bool := fun x y => decide (s(x, y) ∈ pathEdges X') with hr
  set bs := X.splitBy r with hbs
  set τ : Nat → List V := fun i => bs.getD i [] with hτ
  obtain ⟨d0, -⟩ := List.exists_mem_of_ne_nil X hne
  have hflat : bs.flatten = X := List.flatten_splitBy r X
  have hnil : [] ∉ bs := List.nil_notMem_splitBy r X
  have hτne : ∀ i < bs.length, τ i ≠ [] := by
    intro i hi h
    apply hnil
    have : bs.getD i [] = bs[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [hτ] at h; simp only at h
    rw [this] at h; rw [← h]; exact List.getElem_mem hi
  refine ⟨bs.length, ?_, ?_, ?_⟩
  · exact List.length_pos_iff.2 ((List.splitBy_ne_nil).2 hne)
  · -- the junction edges are distinct edges of `X` missing from `X'`
    have hsub := junc_sublist d0 bs hnil
    rw [hflat] at hsub
    have hjnd := (pathEdges_nodup hXn).sublist hsub
    have hmiss : ∀ e ∈ junc d0 bs, e ∉ pathEdges X' :=
      junc_not_mem d0 (fun x y h => by simpa [hr] using h) bs
        (List.isChain_getLast_head_splitBy r X)
    have hle := length_le_ncard hjnd (S := {e | e ∈ pathEdges X ∧ e ∉ pathEdges X'})
      (fun e he => ⟨hsub.subset he, hmiss e he⟩)
      ((List.finite_toSet (pathEdges X)).subset (fun e he => he.1))
    rw [junc_length] at hle
    unfold edgeDist; omega
  · -- `X'` as a signed permutation of the blocks
    have hperm : ((List.range bs.length).flatMap τ).Perm X' := by
      rw [hτ, flatMap_range_getD_nil, hflat]
      exact (List.perm_ext_iff_of_nodup hXn hX'n).2 hmem
    have hinf : ∀ i ∈ List.range bs.length, τ i <:+: X' ∨ (τ i).reverse <:+: X' := by
      intro i hi
      rw [List.mem_range] at hi
      have hmemb : τ i ∈ bs := by
        simp only [hτ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      have hndb : (τ i).Nodup := by
        rw [← hflat] at hXn
        exact hXn.sublist (List.sublist_flatten_of_mem hmemb)
      refine chain_infix hX'n (hτne i hi) hndb ?_ ?_
      · have := List.isChain_of_mem_splitBy hmemb
        simpa [hr] using this
      · intro x hx
        exact (hmem x).1 (hflat ▸ List.mem_flatten_of_mem hmemb hx)
    obtain ⟨π, hπ, hX'π⟩ := assemble τ X'.length X' (List.range bs.length) le_rfl hX'n
      List.nodup_range (fun i hi => hτne i (List.mem_range.1 hi)) hperm hinf
    exact ⟨π, mem_signedPerms.2 hπ, τ, hτne, by rw [peval_zP_getD, hflat], hX'π⟩

/-! ### `(L_0)` and the step `(L_k) ⇒ (L_{k+1})` -/

variable [Fintype V]

theorem ham_nil_iff {F : SimpleGraph V} {X X' : List V} (hX : IsHamPath F X)
    (hX' : IsHamPath F X') : X = [] → X' = [] := by
  intro h
  rcases X' with _ | ⟨x, X'⟩
  · rfl
  · exact absurd (h ▸ hX.2.1 x) (by simp)

theorem decomp_ham {F : SimpleGraph V} {X X' : List V} (hX : IsHamPath F X)
    (hX' : IsHamPath F X') (hne : X ≠ []) :
    ∃ t, 1 ≤ t ∧ t ≤ edgeDist X X' + 1 ∧ ∃ π ∈ signedPerms t, ∃ τ : Nat → List V,
      (∀ i < t, τ i ≠ []) ∧ X = peval τ (zP t) ∧ X' = peval τ π :=
  decomp hX.1 hX'.1 (fun x => ⟨fun _ => hX'.2.1 x, fun _ => hX.2.1 x⟩) hne

/-- `(L_0)` holds in every graph. -/
theorem lk_zero (F : SimpleGraph V) : Lk F 0 := by
  intro X X' hX hX' hd
  by_cases hne : X = []
  · rw [hne, ham_nil_iff hX hX' hne]; exact Reach.rfl'
  obtain ⟨t, h1, ht, π, hπ, τ, -, rfl, rfl⟩ := decomp_ham hX hX' hne
  obtain rfl : t = 1 := by omega
  have : signedPerms 1 = [[(0, false)], [(0, true)]] := by decide +kernel
  rw [this] at hπ
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hπ
  rcases hπ with rfl | rfl
  · exact Reach.rfl'
  · simpa [zP, peval, pe] using reach_reverse (G := F) (τ 0)

/-- **The step `(L_k) ⇒ (L_{k+1})`** from the validity in `M_k` of the pure worlds. -/
theorem lk_succ (mode : Mode) (k : Nat)
    (hc : ∀ t < k + 3, 1 ≤ t → ∀ π ∈ signedPerms t,
      ValidM.{u} mode k (pureW t π) ∨ ValidM.{u} mode k (pureW t (flipAll π)))
    {F : SimpleGraph V} (hF : mode.Holds F) (hk : Lk F k) : Lk F (k + 1) := by
  intro X X' hX hX' hd
  by_cases hd' : edgeDist X X' ≤ k
  · exact hk X X' hX hX' hd'
  by_cases hne : X = []
  · rw [hne, ham_nil_iff hX hX' hne]; exact Reach.rfl'
  obtain ⟨d0, -⟩ := List.exists_mem_of_ne_nil X hne
  obtain ⟨t, h1, ht, π, hπ, τ, hτ, rfl, rfl⟩ := decomp_ham hX hX' hne
  have hzP : ∀ q ∈ (pureG t π).x, τ q.1 ≠ [] := by
    intro q hq
    simp only [pureG, zP, List.mem_map, List.mem_range] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    exact hτ i hi
  rcases hc t (by omega) h1 π hπ with hv | hv
  · have hcov := covers_pureG hπ
    have hM := model_toWorld (pureG t π) τ d0 hcov hzP hX hX' (by simp [pureG]) (by simp [pureG])
    have h := hv V F hF hk _ hM
    rwa [pureW, eval_xArr_toWorld, eval_xp_toWorld _ _ _ hcov] at h
  · have hπ' := flipAll_mem_signedPerms hπ
    have hcov := covers_pureG hπ'
    have hXr : IsHamPath F (peval τ (pureG t (flipAll π)).xp) := by
      simp only [pureG, peval_flipAll]; exact isHamPath_reverse.2 hX'
    have hM := model_toWorld (pureG t (flipAll π)) τ d0 hcov hzP hX hXr (by simp [pureG])
      (by simp [pureG])
    have h := hv V F hF hk _ hM
    rw [pureW, eval_xArr_toWorld, eval_xp_toWorld _ _ _ hcov] at h
    simp only [pureG, peval_flipAll] at h
    exact h.trans (reach_reverse' _)

end Kazazi
