/-
From the mixing lemma to weights: pairwise comparison of the marginals `T k (a B)` with a
positive integer weight `ω`, the transfer of the abundance inequality, and the tuple-sum identities
that connect `T` with the product family used in `FranklA.symmetric_power`.
-/
import FranklB
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Algebra.BigOperators.Fin

open Finset

namespace FranklA

section Sandwich

variable {ι : Type} {S : Finset ι} {a : ι → ℕ} {q : ℕ}

/-- Pairwise comparison, in `q`-th powers, between the marginals and the weights. -/
theorem pair_bound (hq : 0 < q) (hS : S.Nonempty) {k : ℕ} {lo hi ε : ℚ}
    (hb : Bound S a q k lo hi) (hlo : 1 ≤ lo) (hlohi : lo ≤ hi) (hε : 0 ≤ ε)
    (hhi : hi ≤ lo + ε) {D : ℕ} (hεD : (1 + ε) ^ (q * D) ≤ 2) {ω : ι → ℕ} {wmin : ℕ}
    (hR1 : ∀ B ∈ S, 2 ^ a B * wmin ^ q ≤ 2 * ω B ^ q)
    (hR2 : ∀ B ∈ S, ω B ^ q ≤ 2 ^ (a B + 1) * wmin ^ q)
    (haD : ∀ B ∈ S, a B ≤ D) {B B' : ι} (hB : B ∈ S) (hB' : B' ∈ S) :
    ((T S a q k (a B) : ℚ) * ω B') ^ q ≤ 8 * ((T S a q k (a B') : ℚ) * ω B) ^ q := by
  have hlo0 : (0 : ℚ) ≤ lo := by linarith
  have hhi0 : (0 : ℚ) ≤ hi := by linarith
  obtain ⟨hL, hH⟩ := bound_period hq hS hb hlo0 hhi0
  have hLq0 : (0 : ℚ) ≤ lo ^ q := pow_nonneg hlo0 q
  have hHq0 : (0 : ℚ) ≤ hi ^ q := pow_nonneg hhi0 q
  have h1ε : (1 : ℚ) ≤ 1 + ε := by linarith
  have hE0 : (0 : ℚ) ≤ (1 + ε) ^ q := pow_nonneg (by linarith) q
  have hE1 : (1 : ℚ) ≤ (1 + ε) ^ q := one_le_pow₀ h1ε
  have hED : ((1 + ε) ^ q) ^ D ≤ 2 := by rw [← pow_mul]; exact hεD
  have hHE : hi ^ q ≤ lo ^ q * (1 + ε) ^ q := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ hhi0 ?_ q
    nlinarith
  have hMnn : ∀ c, (0 : ℚ) ≤ T S a q k c := fun c => by positivity
  have hwq0 : (0 : ℚ) ≤ (wmin : ℚ) ^ q := by positivity
  have r1 : ∀ C ∈ S, (2 : ℚ) ^ a C * (wmin : ℚ) ^ q ≤ 2 * (ω C : ℚ) ^ q := fun C hC => by
    exact_mod_cast hR1 C hC
  have r2 : ∀ C ∈ S, (ω C : ℚ) ^ q ≤ 2 ^ (a C + 1) * (wmin : ℚ) ^ q := fun C hC => by
    exact_mod_cast hR2 C hC
  rcases le_total (a B') (a B) with hle | hle
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    have hjD : j ≤ D := by
      have := haD B hB
      omega
    have hM : (T S a q k (a B) : ℚ) ≤ hi ^ j * T S a q k (a B') := by
      rw [hj]
      exact bound_pow_upper hb hhi0 _ j
    have hMq : (T S a q k (a B) : ℚ) ^ q ≤ (hi ^ q) ^ j * (T S a q k (a B') : ℚ) ^ q := by
      have := pow_le_pow_left₀ (hMnn _) hM q
      rwa [mul_pow, pow_right_comm] at this
    have hHj : (hi ^ q) ^ j ≤ 2 ^ j * 2 := by
      calc (hi ^ q) ^ j ≤ (lo ^ q * (1 + ε) ^ q) ^ j := pow_le_pow_left₀ hHq0 hHE j
        _ ≤ (2 * (1 + ε) ^ q) ^ j :=
            pow_le_pow_left₀ (mul_nonneg hLq0 hE0) (mul_le_mul_of_nonneg_right hL hE0) j
        _ = 2 ^ j * ((1 + ε) ^ q) ^ j := mul_pow _ _ _
        _ ≤ 2 ^ j * 2 :=
            mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hE1 hjD).trans hED) (by positivity)
    have e2 : (2 : ℚ) ^ a B = 2 ^ a B' * 2 ^ j := by rw [hj, pow_add]
    calc ((T S a q k (a B) : ℚ) * ω B') ^ q
        = (T S a q k (a B) : ℚ) ^ q * (ω B' : ℚ) ^ q := mul_pow _ _ _
      _ ≤ ((hi ^ q) ^ j * (T S a q k (a B') : ℚ) ^ q) * (2 ^ (a B' + 1) * (wmin : ℚ) ^ q) :=
          mul_le_mul hMq (r2 B' hB') (by positivity)
            (mul_nonneg (pow_nonneg hHq0 j) (pow_nonneg (hMnn _) q))
      _ ≤ (2 ^ j * 2 * (T S a q k (a B') : ℚ) ^ q) * (2 ^ (a B' + 1) * (wmin : ℚ) ^ q) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hHj (pow_nonneg (hMnn _) q)
      _ = 4 * (T S a q k (a B') : ℚ) ^ q * (2 ^ a B * (wmin : ℚ) ^ q) := by
          rw [e2, pow_succ]
          ring
      _ ≤ 4 * (T S a q k (a B') : ℚ) ^ q * (2 * (ω B : ℚ) ^ q) :=
          mul_le_mul_of_nonneg_left (r1 B hB) (by positivity)
      _ = 8 * ((T S a q k (a B') : ℚ) * ω B) ^ q := by
          rw [mul_pow]
          ring
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    have hjD : j ≤ D := by
      have := haD B' hB'
      omega
    have hM : lo ^ j * (T S a q k (a B) : ℚ) ≤ T S a q k (a B') := by
      rw [hj]
      exact bound_pow_lower hb hlo0 _ j
    have hMq : (lo ^ q) ^ j * (T S a q k (a B) : ℚ) ^ q ≤ (T S a q k (a B') : ℚ) ^ q := by
      have := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hlo0 j) (hMnn _)) hM q
      rwa [mul_pow, pow_right_comm] at this
    have hLj : (2 : ℚ) ^ j ≤ (lo ^ q) ^ j * 2 := by
      calc (2 : ℚ) ^ j ≤ (hi ^ q) ^ j := pow_le_pow_left₀ (by norm_num) hH j
        _ ≤ (lo ^ q * (1 + ε) ^ q) ^ j := pow_le_pow_left₀ hHq0 hHE j
        _ = (lo ^ q) ^ j * ((1 + ε) ^ q) ^ j := mul_pow _ _ _
        _ ≤ (lo ^ q) ^ j * 2 :=
            mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hE1 hjD).trans hED)
              (pow_nonneg hLq0 j)
    have h3 : (2 : ℚ) ^ j * (T S a q k (a B) : ℚ) ^ q ≤ 2 * (T S a q k (a B') : ℚ) ^ q := by
      calc (2 : ℚ) ^ j * (T S a q k (a B) : ℚ) ^ q
          ≤ (lo ^ q) ^ j * 2 * (T S a q k (a B) : ℚ) ^ q :=
            mul_le_mul_of_nonneg_right hLj (pow_nonneg (hMnn _) q)
        _ = 2 * ((lo ^ q) ^ j * (T S a q k (a B) : ℚ) ^ q) := by ring
        _ ≤ 2 * (T S a q k (a B') : ℚ) ^ q := mul_le_mul_of_nonneg_left hMq (by norm_num)
    have e2 : (2 : ℚ) ^ (a B' + 1) = 2 * (2 ^ j * 2 ^ a B) := by
      rw [hj, pow_succ, pow_add]
      ring
    calc ((T S a q k (a B) : ℚ) * ω B') ^ q
        = (T S a q k (a B) : ℚ) ^ q * (ω B' : ℚ) ^ q := mul_pow _ _ _
      _ ≤ (T S a q k (a B) : ℚ) ^ q * (2 ^ (a B' + 1) * (wmin : ℚ) ^ q) :=
          mul_le_mul_of_nonneg_left (r2 B' hB') (pow_nonneg (hMnn _) q)
      _ = 2 * ((2 ^ j * (T S a q k (a B) : ℚ) ^ q) * (2 ^ a B * (wmin : ℚ) ^ q)) := by
          rw [e2]
          ring
      _ ≤ 2 * ((2 * (T S a q k (a B') : ℚ) ^ q) * (2 * (ω B : ℚ) ^ q)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul h3 (r1 B hB) (by positivity) (by positivity)
      _ = 8 * ((T S a q k (a B') : ℚ) * ω B) ^ q := by
          rw [mul_pow]
          ring

/-- Extracting the `q`-th root with a rational bound `ρ`, `8 ≤ ρ ^ q`. -/
theorem pair_bound_root (hq : 0 < q) {x y ρ : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hρ : 0 ≤ ρ)
    (h8 : 8 ≤ ρ ^ q) (h : x ^ q ≤ 8 * y ^ q) : x ≤ ρ * y := by
  have h' : x ^ q ≤ (ρ * y) ^ q := by
    rw [mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_right h8 (pow_nonneg hy q))
  exact (pow_le_pow_iff_left₀ hx (mul_nonneg hρ hy) hq.ne').1 h'

end Sandwich

/-- If two positive weights are pairwise proportional up to a factor `ρ`, an abundance inequality
for one transfers to the other with a loss `ρ ^ 2`. -/
theorem weights_transfer {ι : Type} (S X : Finset ι) (hS : S.Nonempty) (ω M : ι → ℚ)
    (hω : ∀ B ∈ S, 0 ≤ ω B) (hM : ∀ B ∈ S, 0 < M B) (hX : X ⊆ S) {ρ : ℚ} (hρ : 0 ≤ ρ)
    (hpair : ∀ B ∈ S, ∀ B' ∈ S, M B * ω B' ≤ ρ * (M B' * ω B))
    (h : ∑ B ∈ S, M B ≤ 2 * ∑ B ∈ X, M B) :
    ∑ B ∈ S, ω B ≤ ρ ^ 2 * (2 * ∑ B ∈ X, ω B) := by
  obtain ⟨Bs, hBs⟩ := hS
  have hMs := hM Bs hBs
  have h1 : M Bs * ∑ B ∈ S, ω B ≤ ρ * ω Bs * ∑ B ∈ S, M B := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun B hB => ?_
    have := hpair Bs hBs B hB
    linarith
  have h2 : ρ * ω Bs * ∑ B ∈ S, M B ≤ ρ * ω Bs * (2 * ∑ B ∈ X, M B) :=
    mul_le_mul_of_nonneg_left h (mul_nonneg hρ (hω Bs hBs))
  have h3 : ω Bs * ∑ B ∈ X, M B ≤ ρ * M Bs * ∑ B ∈ X, ω B := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun B hB => ?_
    have := hpair B (hX hB) Bs hBs
    linarith
  have h4 : M Bs * ∑ B ∈ S, ω B ≤ M Bs * (ρ ^ 2 * (2 * ∑ B ∈ X, ω B)) := by
    have h5 : ρ * ω Bs * (2 * ∑ B ∈ X, M B) ≤ ρ * (2 * (ρ * M Bs * ∑ B ∈ X, ω B)) := by
      have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hρ (by norm_num : (0 : ℚ) ≤ 2))
      linarith
    have e : ρ * (2 * (ρ * M Bs * ∑ B ∈ X, ω B)) = M Bs * (ρ ^ 2 * (2 * ∑ B ∈ X, ω B)) := by
      ring
    linarith
  exact le_of_mul_le_mul_left h4 hMs

section Tuples

/-- Splitting off the first coordinate of a sum over tuples. -/
theorem sum_piFinset_succ {γ β : Type} [AddCommMonoid β] (F : Finset γ) (k : ℕ)
    (f : (Fin (k + 1) → γ) → β) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin (k + 1) => F), f t =
      ∑ B ∈ F, ∑ s ∈ Fintype.piFinset (fun _ : Fin k => F), f (Fin.cons B s) := by
  refine (Finset.sum_nbij' (fun t => (t 0, Fin.tail t)) (fun p => Fin.cons p.1 p.2)
    ?_ ?_ ?_ ?_ ?_).trans
    (Finset.sum_product' F (Fintype.piFinset (fun _ : Fin k => F))
      (fun B s => f (Fin.cons B s)))
  · intro t ht
    rw [Fintype.mem_piFinset] at ht
    rw [mem_product, Fintype.mem_piFinset]
    exact ⟨ht 0, fun i => ht i.succ⟩
  · rintro ⟨B, s⟩ hp
    rw [mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hp.1
    · simpa using hp.2 i
  · intro t _
    exact Fin.cons_self_tail t
  · rintro ⟨B, s⟩ _
    simp
  · intro t _
    simp

variable {ι : Type} (S : Finset ι) (a : ι → ℕ) (q : ℕ)

/-- `T k c` is the sum over `k`-tuples of indices. -/
theorem sum_tuples (k c : ℕ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin k => S), 2 ^ ((c + ∑ i, a (t i)) / q) =
      T S a q k c := by
  induction k generalizing c with
  | zero => simp [T_zero]
  | succ k ih =>
    rw [sum_piFinset_succ, T_succ]
    refine sum_congr rfl fun B _ => ?_
    rw [← ih (c + a B)]
    refine sum_congr rfl fun s _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [add_assoc]

/-- Marginal of the tuple weight on the first coordinate. -/
theorem sum_tuples_filter (k : ℕ) (p : ι → Prop) [DecidablePred p] :
    ∑ A ∈ (Fintype.piFinset (fun _ : Fin (k + 1) => S)).filter (fun A => p (A 0)),
        2 ^ ((∑ i, a (A i)) / q) =
      ∑ B ∈ S.filter p, T S a q k (a B) := by
  rw [sum_filter, sum_piFinset_succ, sum_filter]
  refine sum_congr rfl fun B _ => ?_
  simp only [Fin.cons_zero]
  split_ifs with h
  · rw [← sum_tuples S a q k (a B)]
    refine sum_congr rfl fun s _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  · simp

theorem sum_tuples_all (k : ℕ) :
    ∑ A ∈ Fintype.piFinset (fun _ : Fin (k + 1) => S), 2 ^ ((∑ i, a (A i)) / q) =
      ∑ B ∈ S, T S a q k (a B) := by
  have h := sum_tuples_filter S a q k (fun _ => True)
  simpa using h

end Tuples

end FranklA
