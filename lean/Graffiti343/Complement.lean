import Graffiti343.Annihilation
import Graffiti343.Tree

namespace Graffiti343
open Finset SimpleGraph

private theorem cap_sum {l : List ℕ} {b : ℕ} (hl : ∀ x ∈ l, x ≤ b) :
    l.sum ≤ l.length*b := by simpa using List.sum_le_length_nsmul l b hl

private theorem cap_eq {l : List ℕ} {b : ℕ} (hl : ∀ x ∈ l, x ≤ b) :
    l.sum = l.length*b ↔ ∀ x ∈ l, b = x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have hr : ∀ x ∈ l, x ≤ b := fun x hx => hl x (by simp [hx])
    have := cap_sum hr
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul,List.forall_mem_cons]
    rw [← ih hr]
    omega

private theorem tail_max {l : List ℕ} {b k : ℕ} (hs : l.Pairwise (· ≤ ·))
    (hb : ∀ x ∈ l, x ≤ b) :
    (l.drop k).sum = (l.drop k).length*b ↔ (l.drop k).length ≤ l.count b := by
  have hsplit : (l.take k).count b + (l.drop k).count b = l.count b := by
    rw [← List.count_append, List.take_append_drop]
  rw [cap_eq (fun x hx => hb x (List.mem_of_mem_drop hx)), ← List.count_eq_length]
  by_cases ht : b ∈ l.take k
  · have he := (List.count_eq_length (l := l.drop k) (a := b)).mpr (fun x hx =>
      le_antisymm (hs.rel_of_mem_take_of_mem_drop ht hx) (hb _ (List.mem_of_mem_drop hx)))
    omega
  · have hzero := List.count_eq_zero.mpr ht
    have := List.count_le_length (a := b) (l := l.drop k)
    omega

variable {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]

omit [DecidableEq V] in
private theorem seq_sum (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeSeq G).sum = ∑ v, G.degree v := by
  rw [sum_degreeSeq, G.sum_degrees_eq_twice_card_edges]

/-- The exact annihilation number of the complement, counting leaves in T. -/
theorem annihilationNumber_compl_tree (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    annihilationNumber Tᶜ = Fintype.card V / 2 +
      (if Fintype.card V % 2 = 1 ∧ (Fintype.card V - 1)/2 ≤
        (univ.filter fun v => T.degree v = 1).card then 1 else 0) := by
  classical
  let n := Fintype.card V
  let b := n-2
  let l := degreeSeq Tᶜ
  let leaves := (univ.filter fun v => T.degree v = 1).card
  let A := annihilationNumber Tᶜ
  change A = n/2 + (if n%2 = 1 ∧ (n-1)/2 ≤ leaves then 1 else 0)
  change 2 < n at hn
  have hb : 0 < b := by dsimp [b]; omega
  have hdeg (v : V) : Tᶜ.degree v + T.degree v = n-1 := by
    rw [degree_compl]; have := T.degree_lt_card_verts v; dsimp [n]; omega
  have hp (v : V) := Graffiti343.degree_pos hT.connected (by change 1 < n; omega) v
  have hle : ∀ x ∈ l, x ≤ b := by
    intro x hx
    simp only [l, degreeSeq, Multiset.mem_sort, Multiset.mem_map] at hx
    obtain ⟨v,_,rfl⟩ := hx
    have := hdeg v; have := hp v; dsimp [b]; omega
  have hcount : l.count b = leaves := by
    rw [← Multiset.coe_count]
    dsimp only [l]
    simp only [degreeSeq,Multiset.sort_eq,Multiset.count_map]
    change (univ.filter fun v => b = Tᶜ.degree v).card = (univ.filter fun v => T.degree v = 1).card
    congr 1
    apply filter_congr
    intro v _
    have := hdeg v; dsimp [b]; omega
  have hsum : l.sum = (n-1)*b := by
    have htot : (∑ v, Tᶜ.degree v) + (∑ v, T.degree v) = n*(n-1) := by
      rw [← sum_add_distrib]; simp [hdeg,n]
    rw [T.sum_degrees_eq_twice_card_edges] at htot
    have he := hT.card_edgeFinset
    change #T.edgeFinset + 1 = n at he
    have hh : n = b+2 := by dsimp [b]; omega
    change (degreeSeq Tᶜ).sum = _
    rw [seq_sum]
    have heq : #T.edgeFinset = n-1 := by omega
    have heq' : n*(n-1) = (n-1)*b + 2*(n-1) := by
      calc
        n*(n-1) = (b+2)*(n-1) := congrArg (· * (n-1)) hh
        _ = _ := by rw [Nat.add_mul,Nat.mul_comm b]
    rw [heq,heq'] at htot
    omega
  have len : l.length = n := length_degreeSeq _
  have splitSum (k : ℕ) : (l.take k).sum + (l.drop k).sum = l.sum := by
    rw [← List.sum_append,List.take_append_drop]
  have cap (k : ℕ) : (l.drop k).sum ≤ (n-k)*b := by
    simpa only [List.length_drop,len] using cap_sum (b := b)
      (fun x (hx : x ∈ l.drop k) => hle x (List.mem_of_mem_drop hx))
  have good : 2*(l.take A).sum ≤ l.sum :=
    Nat.findGreatest_spec (P := fun k => 2*(l.take k).sum ≤ l.sum) (Nat.zero_le n) (by simp : 2*(l.take 0).sum ≤ l.sum)
  have low : n/2 ≤ A := half_card_le_annihilationNumber _
  have hAn : A ≤ n := Nat.findGreatest_le _
  have bound : n-1 ≤ 2*(n-A) := by
    apply Nat.le_of_mul_le_mul_right (c := b) _ hb
    rw [Nat.mul_assoc, ← hsum]
    have := cap A; have := splitSum A; omega
  have mid (odd : n%2 = 1) :
      2*(l.take (n/2+1)).sum ≤ l.sum ↔ (n-1)/2 ≤ leaves := by
    let k := n/2+1
    have hk : 2*(n-k) = n-1 := by dsimp [k]; omega
    have hm : (l.drop k).length = (n-1)/2 := by rw [List.length_drop,len]; dsimp [k]; omega
    have hmul : 2*((n-k)*b) = l.sum := by rw [← Nat.mul_assoc,hk,hsum]
    have hx := tail_max (k := k) (degreeSeq_pairwise Tᶜ) hle
    change (l.drop k).sum = (l.drop k).length*b ↔ (l.drop k).length ≤ l.count b at hx
    rw [hcount,hm] at hx
    rw [← hx]
    change 2*(l.take k).sum ≤ l.sum ↔ _
    have he : (n-1)/2 = n-k := by dsimp [k]; omega
    rw [he]
    have := cap k; have := splitSum k; omega
  split_ifs with h
  · have hk : n/2+1 ≤ A := Nat.le_findGreatest (by omega : n/2+1 ≤ n) ((mid h.1).mpr h.2)
    omega
  · by_contra! hbad
    have odd : n%2 = 1 := by omega
    have ha : A = n/2+1 := by omega
    rw [ha] at good
    exact h ⟨odd,(mid odd).mp good⟩

/-- Comparison with the annihilation number of the tree itself. -/
theorem half_le_compl_le_tree (hT : T.IsTree) (hn : 2 < Fintype.card V) :
    Fintype.card V/2 ≤ annihilationNumber Tᶜ ∧ annihilationNumber Tᶜ ≤ annihilationNumber T := by
  refine ⟨half_card_le_annihilationNumber _, ?_⟩
  rw [annihilationNumber_compl_tree T hT hn]
  split_ifs with h
  · let n := Fintype.card V
    let k := n/2+1
    let l := degreeSeq T
    have odd : n%2=1 := h.1
    have hk : k ≤ n := by dsimp [k]; omega
    apply Nat.le_findGreatest hk
    change 2*(l.take k).sum ≤ l.sum
    have len : l.length = n := length_degreeSeq _
    have sum : l.sum = 2*(n-1) := by
      rw [show l = degreeSeq T from rfl,sum_degreeSeq]
      have := hT.card_edgeFinset; dsimp [n]; omega
    have split : (l.take k).sum + (l.drop k).sum = l.sum := by
      rw [← List.sum_append,List.take_append_drop]
    by_cases hall : ∀ x ∈ l.drop k, 2 ≤ x
    · have hl := List.length_nsmul_le_sum (l.drop k) 2 hall
      simp only [List.length_drop,len,smul_eq_mul] at hl
      dsimp [k] at *; omega
    · push Not at hall
      obtain ⟨x,hx,hsmall⟩ := hall
      have hx' : ∀ y ∈ l.take k, y ≤ 1 := fun y hy =>
        le_trans ((degreeSeq_pairwise T).rel_of_mem_take_of_mem_drop hy hx) (by omega)
      have hl := cap_sum hx'
      simp only [List.length_take,len,min_eq_left hk,Nat.mul_one] at hl
      dsimp [k,n] at *; omega
  · simpa using half_card_le_annihilationNumber T

end Graffiti343
