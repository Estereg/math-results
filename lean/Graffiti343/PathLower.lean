import Graffiti343.Defs
import Mathlib.Combinatorics.SimpleGraph.Hasse

namespace Graffiti343
open Finset SimpleGraph

private theorem exists_min_tds {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hne : ∀ v, ∃ w, G.Adj v w) :
    ∃ D : Finset V, IsTotalDominating G D ∧ D.card = totalDominationNumber G := by
  apply Nat.sInf_mem (s := {k | ∃ D : Finset V, IsTotalDominating G D ∧ D.card = k})
  exact ⟨_, univ, fun v => (hne v).imp fun _ hw => ⟨mem_univ _, hw⟩, rfl⟩

/-- Counting open neighborhoods of a minimum total dominating set. -/
theorem card_le_twice_totalDominationNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hne : ∀ v, ∃ w, G.Adj v w) (hdeg : ∀ v, G.degree v ≤ 2) :
    Fintype.card V ≤ 2 * totalDominationNumber G := by
  classical
  obtain ⟨D,hD,hs⟩ := exists_min_tds hne
  have cover : univ ⊆ D.biUnion (fun w => G.neighborFinset w) := by
    intro v _
    obtain ⟨w,hw,hadj⟩ := hD v
    exact mem_biUnion.mpr ⟨w,hw,(G.mem_neighborFinset _ _).mpr hadj.symm⟩
  calc
    _ = #(univ : Finset V) := card_univ.symm
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ w ∈ D, #(G.neighborFinset w) := card_biUnion_le
    _ ≤ ∑ _w ∈ D, 2 := sum_le_sum fun w _ => by simpa using hdeg w
    _ = _ := by simp [hs, Nat.mul_comm]

/-- Specialization of the counting bound to every nontrivial path. -/
theorem path_lower (n : ℕ) (hn : 2 ≤ n) :
    n ≤ 2 * totalDominationNumber (pathGraph n) := by
  let G := pathGraph n
  have hnbr (v : Fin n) : ∃ w, G.Adj v w := by
    by_cases hv : v.val = 0
    · exact ⟨⟨1, hn⟩, pathGraph_adj.mpr (Or.inl (by simp [hv]))⟩
    · exact ⟨⟨v.val-1,by have := v.isLt; omega⟩, pathGraph_adj.mpr (Or.inr (by simp; omega))⟩
  have hdeg (v : Fin n) : G.degree v ≤ 2 := by
    let f (w : G.neighborSet v) : Bool := decide (v.val+1 = w.val.val)
    have hf : Function.Injective f := by
      intro x y h
      have hx := pathGraph_adj.mp x.prop
      have hy := pathGraph_adj.mp y.prop
      change decide _ = decide _ at h
      simp only [decide_eq_decide] at h
      apply Subtype.ext
      apply Fin.ext
      omega
    rw [← G.card_neighborSet_eq_degree v]
    exact (Fintype.card_le_of_injective f hf).trans_eq (by decide : Fintype.card Bool = 2)
  simpa using card_le_twice_totalDominationNumber G hnbr hdeg

/-- Vertices 4i and 4i+1, for 0 ≤ i ≤ k, have pairwise disjoint open
neighborhoods. Their witnesses in a total dominating set are all distinct. -/
theorem exceptional_path_lower (k : ℕ) :
    2 * k + 2 ≤ totalDominationNumber (pathGraph (4*k+2)) := by
  let G := pathGraph (4*k+2)
  have hn : ∀ v, ∃ w, G.Adj v w := by
    intro v
    by_cases hv : v.val = 0
    · exact ⟨⟨1,by omega⟩, pathGraph_adj.mpr (Or.inl (by simp [hv]))⟩
    · exact ⟨⟨v.val-1,by have := v.isLt; omega⟩, pathGraph_adj.mpr (Or.inr (by simp; omega))⟩
  obtain ⟨D,hD,hs⟩ := exists_min_tds hn
  let x (i : Fin (2*k+2)) : Fin (4*k+2) := ⟨4*(i.val/2)+i.val%2, by have := i.isLt; omega⟩
  choose w hw ha using fun i => hD (x i)
  let f (i : Fin (2*k+2)) : D := ⟨w i, hw i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have e : w i = w j := congrArg Subtype.val hij
    have hi := pathGraph_adj.mp (ha i)
    have hj := pathGraph_adj.mp (ha j)
    simp only [x, e] at hi hj
    apply Fin.ext
    omega
  simpa [hs] using Fintype.card_le_of_injective f hf

end Graffiti343
