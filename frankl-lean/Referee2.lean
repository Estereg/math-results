/-
Referee file 2: non-vacuity, concrete instantiations, the numerical value of the constant, and
"the chain does not prove too much" checks.  Compile with `lake env lean Referee2.lean`.
-/
import FranklK

open Finset

namespace Referee

/-! ### 1. The constant -/

theorem const_lb : (0.38 : ℝ) < (3 - Real.sqrt 5) / 2 := by
  have : Real.sqrt 5 < (2.24 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem const_lb' : (0.3819 : ℝ) < (3 - Real.sqrt 5) / 2 := by
  have : Real.sqrt 5 < (2.2361 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem const_ub : (3 - Real.sqrt 5) / 2 < (0.3820 : ℝ) := by
  have : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- The constant is `1 - 1/φ = 2 - φ`, and it is strictly below `1/2`. -/
theorem const_lt_half : (3 - Real.sqrt 5) / 2 < 1 / 2 := by
  have := const_ub; linarith

/-! ### 2. A purely natural-number corollary (no reals, no casts in the statement) -/

/-- Some element lies in strictly more than 38% of the members. -/
theorem freq_nat (α : Type) [Fintype α] [DecidableEq α] (F : Finset (Finset α))
    (hUC : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, 38 * F.card < 100 * (F.filter (fun A => x ∈ A)).card := by
  obtain ⟨x, hx⟩ := FranklK.union_closed_freq α F hUC hne
  refine ⟨x, ?_⟩
  obtain ⟨A, hA, -⟩ := hne
  have hpos : (0 : ℝ) < (F.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨A, hA⟩
  have h1 : (0.38 : ℝ) * (F.card : ℝ) < (3 - Real.sqrt 5) / 2 * (F.card : ℝ) :=
    mul_lt_mul_of_pos_right const_lb hpos
  have h2 : (38 : ℝ) * (F.card : ℝ) < 100 * ((F.filter (fun A => x ∈ A)).card : ℝ) := by
    linarith
  exact_mod_cast h2

/-! ### 3. Explicit instance: `α = Fin 2`, `F = {∅, {0}}` -/

abbrev F2 : Finset (Finset (Fin 2)) := {∅, {0}}

theorem F2_uc : ∀ A ∈ F2, ∀ B ∈ F2, A ∪ B ∈ F2 := by decide

theorem F2_ne : ∃ A ∈ F2, A.Nonempty := ⟨{0}, by decide, ⟨0, by simp⟩⟩

/-- Raw instance of the audited theorem. -/
theorem F2_raw : ∃ x : Fin 2,
    (3 - Real.sqrt 5) / 2 * (F2.card : ℝ) ≤ ((F2.filter (fun A => x ∈ A)).card : ℝ) :=
  FranklK.union_closed_freq (Fin 2) F2 F2_uc F2_ne

/-- Expected concrete consequence: some element is in at least one member (card 2, 38% → ≥ 1). -/
theorem F2_conseq : ∃ x : Fin 2, 1 ≤ (F2.filter (fun A => x ∈ A)).card := by
  obtain ⟨x, hx⟩ := freq_nat (Fin 2) F2 F2_uc F2_ne
  exact ⟨x, by omega⟩

/-- In `F2` every element lies in at most one of the two members: the frequency is exactly 1/2
at best, so no constant above 1/2 can hold. -/
theorem F2_max (x : Fin 2) : (F2.filter (fun A => x ∈ A)).card ≤ 1 := by
  fin_cases x <;> decide

theorem F2_card : F2.card = 2 := by decide

/-! ### 4. Explicit instance: `α = Fin 3`, `F` = the full power set (8 members) -/

abbrev F3 : Finset (Finset (Fin 3)) := univ

theorem F3_uc : ∀ A ∈ F3, ∀ B ∈ F3, A ∪ B ∈ F3 := fun _ _ _ _ => mem_univ _

theorem F3_ne : ∃ A ∈ F3, A.Nonempty := ⟨{0}, mem_univ _, ⟨0, by simp⟩⟩

theorem F3_card : F3.card = 8 := by decide

/-- Expected concrete consequence: 0.3819… * 8 = 3.05…, so some element is in ≥ 4 members. -/
theorem F3_conseq : ∃ x : Fin 3, 4 ≤ (F3.filter (fun A => x ∈ A)).card := by
  obtain ⟨x, hx⟩ := freq_nat (Fin 3) F3 F3_uc F3_ne
  rw [F3_card] at hx
  exact ⟨x, by omega⟩

/-- (Independent ground truth: every element is in exactly 4 of the 8 members.) -/
theorem F3_truth (x : Fin 3) : (F3.filter (fun A => x ∈ A)).card = 4 := by
  fin_cases x <;> decide

/-! ### 5. Weighted instance with a non-constant monotone weight
`α = Fin 2`, `F = {∅, {0}, {0,1}}` (a chain), `ω A = |A|`, total weight 3. -/

abbrev Fc : Finset (Finset (Fin 2)) := {∅, {0}, {0, 1}}

theorem Fc_uc : ∀ A ∈ Fc, ∀ B ∈ Fc, A ∪ B ∈ Fc := by decide

theorem Fc_total : ∑ A ∈ Fc, ((A.card : ℝ)) = 3 := by
  have : ∑ A ∈ Fc, A.card = 3 := by decide
  exact_mod_cast this

/-- Raw instance. -/
theorem Fc_raw : ∃ x : Fin 2, (3 - Real.sqrt 5) / 2 * ∑ A ∈ Fc, ((A.card : ℝ))
    ≤ ∑ A ∈ Fc.filter (fun A => x ∈ A), ((A.card : ℝ)) :=
  FranklK.union_closed_weighted (Fin 2) Fc Fc_uc (fun A => (A.card : ℝ))
    (fun A _ => Nat.cast_nonneg _)
    (fun A _ B _ hAB => by exact_mod_cast Finset.card_le_card hAB)
    ⟨{0}, by decide, ⟨0, by simp⟩, by simp⟩

/-- Expected concrete consequence: weight through some element exceeds 1.14 (= 0.38 * 3), hence
(the weights being integers) is at least 2. -/
theorem Fc_conseq : ∃ x : Fin 2, 2 ≤ ∑ A ∈ Fc.filter (fun A => x ∈ A), A.card := by
  obtain ⟨x, hx⟩ := Fc_raw
  refine ⟨x, ?_⟩
  rw [Fc_total] at hx
  have h1 : (1 : ℝ) < ∑ A ∈ Fc.filter (fun A => x ∈ A), ((A.card : ℝ)) := by
    have := const_lb; linarith
  have h2 : (1 : ℝ) < ((∑ A ∈ Fc.filter (fun A => x ∈ A), A.card : ℕ) : ℝ) := by
    push_cast; exact h1
  have h3 : 1 < ∑ A ∈ Fc.filter (fun A => x ∈ A), A.card := by exact_mod_cast h2
  omega

/-! ### 6. The chain does not prove too much -/

/-- `W (Fin 2) c` is FALSE for every `c > 1/2` (witness `F2`). -/
theorem not_W_fin2 (c : ℝ) (hc : 1 / 2 < c) : ¬ FranklG.W (Fin 2) c := by
  intro hW
  obtain ⟨x, hx⟩ := FranklG.W_imp_freq (Fin 2) c hW F2 F2_uc F2_ne
  have h1 : ((F2.filter (fun A => x ∈ A)).card : ℝ) ≤ 1 := by exact_mod_cast F2_max x
  have h2 : (F2.card : ℝ) = 2 := by exact_mod_cast F2_card
  rw [h2] at hx
  linarith

/-- Hence the entropy hypothesis `E (Fin 2) c` is false for `1/2 < c ≤ 1`. -/
theorem not_E_fin2 (c : ℝ) (hc : 1 / 2 < c) (hc1 : c ≤ 1) : ¬ FranklG.E (Fin 2) c :=
  fun hE => not_W_fin2 c hc (FranklG.transfer (Fin 2) c hc1 hE)

/-- Hence the two-variable inequality is false for every constant `K > 1`. -/
theorem not_TwoVar (K : ℝ) (hK : 1 < K) : ¬ FranklH.TwoVar K := by
  intro h
  have hK0 : (0 : ℝ) < K := by linarith
  have e : 2 * K * (1 - (1 - 1 / (2 * K))) = 1 := by field_simp; ring
  have hinv : 1 / (2 * K) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hinv0 : 0 < 1 / (2 * K) := by positivity
  have hW : FranklG.W (Fin 2) (1 - 1 / (2 * K)) :=
    FranklH.weighted_of_twoVar hK0.le h e.ge (by linarith)
  exact not_W_fin2 _ (by linarith) hW

/-- The hypotheses of the parametric assembly lemma `FranklJ.W_of_oneVar` can never be met with
`c > 1/2`: they force `c ≤ 1/2`. -/
theorem assembly_forces_le_half {lam c : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2)
    (hc : 1 ≤ lam * (1 - c)) : c ≤ 1 / 2 := by
  by_contra hcon
  push Not at hcon
  have : lam * (1 - c) ≤ 2 * (1 - c) ∨ 1 - c < 0 := by
    by_cases h : 0 ≤ 1 - c
    · exact Or.inl (mul_le_mul_of_nonneg_right h2 h)
    · exact Or.inr (not_le.mp h)
  rcases this with h | h
  · linarith
  · have := mul_nonneg h0 (neg_nonneg.mpr h.le)
    linarith

/-- The one-variable inequality is false for every constant above the golden ratio (evaluate at
`x = 1/φ`, where `x² = 1 - x`).  So `OneVar φ` is the best the method can use, and the chain could
not have produced a constant better than `(3 - √5)/2` by changing `lam`. -/
theorem not_OneVar (lam : ℝ) (h : Sharp1.phi < lam) : ¬ FranklJ.OneVar lam := by
  intro H
  have hψ := Sharp1.psi_pos
  have hψ1 := Sharp1.psi_lt_one
  have h1 := H (Sharp1.phi - 1) hψ hψ1
  rw [Sharp1.psi_sq, Sharp1.bin_symm] at h1
  have hb : 0 < FranklG.bin (Sharp1.phi - 1) :=
    add_pos (FranklG.eta_pos hψ hψ1) (FranklG.eta_pos (by linarith) (by linarith))
  have e : Sharp1.phi * (Sharp1.phi - 1) = 1 := by linear_combination Sharp1.phi_sq
  have e' : Sharp1.phi * ((Sharp1.phi - 1) * FranklG.bin (Sharp1.phi - 1))
      = FranklG.bin (Sharp1.phi - 1) := by rw [← mul_assoc, e, one_mul]
  have hp : 0 < (lam - Sharp1.phi) * ((Sharp1.phi - 1) * FranklG.bin (Sharp1.phi - 1)) :=
    mul_pos (sub_pos.mpr h) (mul_pos hψ hb)
  nlinarith

/-- In particular `OneVar 2` — which through `W_of_oneVar` would give `W α (1/2)`, the weighted
Frankl conjecture — is false, so that route is closed. -/
theorem not_OneVar_two : ¬ FranklJ.OneVar 2 := not_OneVar 2 (by linarith [Sharp1.phi_ub])

/-! ### 7. Lean-convention probes -/

/-- `eta` at 0 uses `log 0 = 0`; this agrees with the convention `0 log 0 = 0`. -/
example : FranklG.eta 0 = 0 := by simp [FranklG.eta]

/-- `eta` is NOT entropy-like outside `[0,1]`: `eta 2 < 0`.  (All uses in the chain are guarded by
`0 ≤ ·` / `IsDist` hypotheses, so this is harmless — recorded for the report.) -/
example : FranklG.eta 2 < 0 := by
  unfold FranklG.eta
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- The hypothesis `∃ A ∈ F, A.Nonempty` of `union_closed_freq` is genuinely needed: for `α` empty
and `F = {∅}` (union-closed) the conclusion fails, there being no `x` at all. -/
example : ¬ ∃ x : Fin 0, (3 - Real.sqrt 5) / 2 * (({∅} : Finset (Finset (Fin 0))).card : ℝ)
    ≤ ((({∅} : Finset (Finset (Fin 0))).filter (fun A => x ∈ A)).card : ℝ) :=
  fun ⟨x, _⟩ => x.elim0

end Referee

#print axioms Referee.freq_nat
#print axioms Referee.F2_conseq
#print axioms Referee.F3_conseq
#print axioms Referee.Fc_conseq
#print axioms Referee.not_W_fin2
#print axioms Referee.not_TwoVar
#print axioms Referee.not_OneVar
