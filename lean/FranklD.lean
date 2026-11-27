/-
Frankl's conjecture is equivalent to its monotone-weighted form (natural-number weights).

Main results:
* `FranklA.frankl_imp_mwf` : assuming Frankl's conjecture, every union-closed family with a
  monotone weight `ω : members → ℕ` that is positive on a nonempty member has an element carrying
  at least half of the total weight.
* `FranklA.frankl_iff_mwf` : `Frankl ↔ MWF`.

Neither statement proves Frankl's conjecture; it is a hypothesis / one side of an equivalence.
-/
import FranklC

open Finset

namespace FranklA

section Arithmetic

theorem one_add_pow_le (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 + x) ^ m ≤ 1 + (2 ^ m - 1) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : (1 : ℚ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hxx : x * x ≤ x := by nlinarith
    calc (1 + x) ^ (m + 1) = (1 + x) ^ m * (1 + x) := pow_succ _ _
      _ ≤ (1 + (2 ^ m - 1) * x) * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + 2 ^ m * x + (2 ^ m - 1) * (x * x) := by ring
      _ ≤ 1 + 2 ^ m * x + (2 ^ m - 1) * x :=
          by have := mul_le_mul_of_nonneg_left hxx (by linarith : (0 : ℚ) ≤ 2 ^ m - 1); linarith
      _ = 1 + (2 ^ (m + 1) - 1) * x := by rw [pow_succ]; ring

theorem one_add_inv_pow_le_two (n : ℕ) : (1 + 1 / (2 : ℚ) ^ n) ^ n ≤ 2 := by
  have hp : (0 : ℚ) < 2 ^ n := by positivity
  have h1 : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hx0 : (0 : ℚ) ≤ 1 / 2 ^ n := by positivity
  have hx1 : (1 : ℚ) / 2 ^ n ≤ 1 := by rw [div_le_one hp]; exact h1
  have h := one_add_pow_le _ hx0 hx1 n
  have e : ((2 : ℚ) ^ n - 1) * (1 / 2 ^ n) = 1 - 1 / 2 ^ n := by
    field_simp
  rw [e] at h
  linarith

theorem rho_sq_lt (s : ℚ) (hs : 1 ≤ s) : (1 + 1 / (2 * s)) ^ 2 * (s - 1) < s := by
  have hs0 : (0 : ℚ) < s := by linarith
  have e : (1 + 1 / (2 * s)) ^ 2 * (s - 1) = (4 * s ^ 3 - 3 * s - 1) / (4 * s ^ 2) := by
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  nlinarith

end Arithmetic

variable {α : Type} [DecidableEq α]

section Rounding

/-- Rounded-down base-`2^(1/q)` logarithm of `ω B / wmin`. -/
def a₀ (ω : Finset α → ℕ) (wmin q : ℕ) (B : Finset α) : ℕ :=
  Nat.log 2 (ω B ^ q / wmin ^ q)

/-- The exponent used in the construction: `a₀`, made odd at the top member. -/
def aExp (ω : Finset α → ℕ) (wmin q : ℕ) (top B : Finset α) : ℕ :=
  a₀ ω wmin q B + (if B = top ∧ Even (a₀ ω wmin q top) then 1 else 0)

variable {ω : Finset α → ℕ} {wmin q : ℕ} {top : Finset α}

theorem a₀_spec (hw : 0 < wmin) {B : Finset α} (hB : wmin ≤ ω B) :
    2 ^ a₀ ω wmin q B * wmin ^ q ≤ ω B ^ q ∧ ω B ^ q < 2 ^ (a₀ ω wmin q B + 1) * wmin ^ q := by
  have hwq : 0 < wmin ^ q := pow_pos hw q
  have hx : ω B ^ q / wmin ^ q ≠ 0 :=
    (Nat.div_pos (Nat.pow_le_pow_left hB q) hwq).ne'
  constructor
  · calc 2 ^ a₀ ω wmin q B * wmin ^ q ≤ ω B ^ q / wmin ^ q * wmin ^ q :=
          Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hx)
      _ ≤ ω B ^ q := Nat.div_mul_le_self _ _
  · exact (Nat.div_lt_iff_lt_mul hwq).1 (Nat.lt_pow_succ_log_self (by norm_num) _)

theorem a₀_le_aExp (B : Finset α) : a₀ ω wmin q B ≤ aExp ω wmin q top B := Nat.le_add_right _ _

theorem aExp_le (B : Finset α) : aExp ω wmin q top B ≤ a₀ ω wmin q B + 1 := by
  unfold aExp
  split_ifs <;> omega

theorem aExp_R1 (hw : 0 < wmin) {B : Finset α} (hB : wmin ≤ ω B) :
    2 ^ aExp ω wmin q top B * wmin ^ q ≤ 2 * ω B ^ q := by
  have h1 := (a₀_spec (q := q) hw hB).1
  have h2 : 2 ^ aExp ω wmin q top B ≤ 2 ^ (a₀ ω wmin q B + 1) :=
    Nat.pow_le_pow_right (by norm_num) (aExp_le B)
  calc 2 ^ aExp ω wmin q top B * wmin ^ q ≤ 2 ^ (a₀ ω wmin q B + 1) * wmin ^ q :=
        Nat.mul_le_mul_right _ h2
    _ = 2 * (2 ^ a₀ ω wmin q B * wmin ^ q) := by rw [pow_succ]; ring
    _ ≤ 2 * ω B ^ q := Nat.mul_le_mul_left _ h1

theorem aExp_R2 (hw : 0 < wmin) {B : Finset α} (hB : wmin ≤ ω B) :
    ω B ^ q ≤ 2 ^ (aExp ω wmin q top B + 1) * wmin ^ q := by
  have h1 := (a₀_spec (q := q) hw hB).2
  have h2 : 2 ^ (a₀ ω wmin q B + 1) ≤ 2 ^ (aExp ω wmin q top B + 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (a₀_le_aExp B))
  exact h1.le.trans (Nat.mul_le_mul_right _ h2)

theorem a₀_mono {B B' : Finset α} (h : ω B ≤ ω B') : a₀ ω wmin q B ≤ a₀ ω wmin q B' :=
  Nat.log_mono_right (Nat.div_le_div_right (Nat.pow_le_pow_left h q))

theorem aExp_mono {B B' : Finset α} (h : ω B ≤ ω B') (htop : B = top → B' = top) :
    aExp ω wmin q top B ≤ aExp ω wmin q top B' := by
  have h0 := a₀_mono (wmin := wmin) (q := q) h
  unfold aExp
  by_cases hB : B = top ∧ Even (a₀ ω wmin q top)
  · have hB' : B' = top ∧ Even (a₀ ω wmin q top) := ⟨htop hB.1, hB.2⟩
    rw [if_pos hB, if_pos hB']
    omega
  · rw [if_neg hB]
    split_ifs <;> omega

theorem aExp_top_odd : Odd (aExp ω wmin q top top) := by
  unfold aExp
  by_cases h : Even (a₀ ω wmin q top)
  · rw [if_pos ⟨rfl, h⟩]
    exact h.add_one
  · rw [if_neg (fun hh => h hh.2), add_zero]
    exact Nat.not_even_iff_odd.1 h

theorem aExp_eq_zero (hw : 0 < wmin) {B : Finset α} (hB : ω B = wmin) (hne : B ≠ top) :
    aExp ω wmin q top B = 0 := by
  unfold aExp a₀
  rw [if_neg (fun hh => hne hh.1), hB, Nat.div_self (pow_pos hw q), Nat.log_one_right]

end Rounding

/-- The positive case: all members have positive weight. -/
theorem mwf_pos (hF : Frankl) (F : Finset (Finset α)) (hUC : UnionClosed F)
    (ω : Finset α → ℕ) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B)
    (hpos : ∀ A ∈ F, 0 < ω A) (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, ∑ A ∈ F, ω A ≤ 2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A := by
  classical
  by_contra hcon
  push Not at hcon
  have hFne : F.Nonempty := let ⟨A, hA, _⟩ := hne; ⟨A, hA⟩
  -- the top member
  have htop : F.sup' hFne id ∈ F := by
    have := Finset.sup'_mem (↑F : Set (Finset α))
      (fun x hx y hy => by exact_mod_cast hUC x (by exact_mod_cast hx) y (by exact_mod_cast hy))
      F hFne id (fun i hi => by exact_mod_cast hi)
    exact_mod_cast this
  have hsub : ∀ B ∈ F, B ⊆ F.sup' hFne id := fun B hB => Finset.le_sup' id hB
  generalize F.sup' hFne id = top at htop hsub
  -- the minimum weight
  obtain ⟨B₀, hB₀, hmin⟩ := Finset.exists_min_image F ω hFne
  have hwpos : 0 < ω B₀ := hpos B₀ hB₀
  by_cases hconst : ω top = ω B₀
  · -- constant weight: this is Frankl's conjecture itself
    have hall : ∀ B ∈ F, ω B = ω B₀ := fun B hB =>
      le_antisymm ((hmono B hB top htop (hsub B hB)).trans hconst.le) (hmin B hB)
    obtain ⟨x, hx⟩ := hF α F hUC hne
    have h1 : ∑ A ∈ F, ω A = F.card * ω B₀ := by
      rw [sum_congr rfl hall, sum_const, smul_eq_mul]
    have h2 : ∑ A ∈ F.filter (fun A => x ∈ A), ω A = (F.filter (fun A => x ∈ A)).card * ω B₀ := by
      rw [sum_congr rfl (fun B hB => hall B (mem_filter.1 hB).1), sum_const, smul_eq_mul]
    have := hcon x
    rw [h1, h2] at this
    have h3 : F.card * ω B₀ ≤ 2 * (F.filter (fun A => x ∈ A)).card * ω B₀ :=
      Nat.mul_le_mul_right _ hx
    rw [mul_assoc] at h3
    exact absurd h3 (not_le.2 this)
  · have hlt : ω B₀ < ω top := lt_of_le_of_ne (hmin top htop) (Ne.symm hconst)
    have hB₀top : B₀ ≠ top := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    -- parameters
    have hSpos : (1 : ℚ) ≤ ((∑ A ∈ F, ω A : ℕ) : ℚ) := by
      have : 1 ≤ ∑ A ∈ F, ω A := (hpos B₀ hB₀).trans_le (single_le_sum (fun _ _ => Nat.zero_le _) hB₀)
      exact_mod_cast this
    generalize hSdef : ((∑ A ∈ F, ω A : ℕ) : ℚ) = s at hSpos
    have hs0 : (0 : ℚ) < s := by linarith
    have hρ1 : (1 : ℚ) < 1 + 1 / (2 * s) := by
      have : (0 : ℚ) < 1 / (2 * s) := by positivity
      linarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8 : ℚ) hρ1
    have hq : 0 < 2 ^ (n + 1) := by positivity
    have h8 : (8 : ℚ) ≤ (1 + 1 / (2 * s)) ^ (2 ^ (n + 1)) := by
      have hle : n ≤ 2 ^ (n + 1) :=
        (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
      exact hn.le.trans (pow_le_pow_right₀ hρ1.le hle)
    generalize hqdef : 2 ^ (n + 1) = q at hq h8
    have hw : ∀ B ∈ F, ω B₀ ≤ ω B := hmin
    -- the exponents
    have haD : ∀ B ∈ F, aExp ω (ω B₀) q top B ≤ aExp ω (ω B₀) q top top := fun B hB =>
      aExp_mono (hmono B hB top htop (hsub B hB)) (fun _ => rfl)
    have hD : ∀ B ∈ F, aExp ω (ω B₀) q top B ≤ aExp ω (ω B₀) q top top * q := fun B hB =>
      (haD B hB).trans (Nat.le_mul_of_pos_right _ hq)
    have ha₀ : aExp ω (ω B₀) q top B₀ = 0 := aExp_eq_zero hwpos rfl hB₀top
    have hcop : Nat.Coprime (aExp ω (ω B₀) q top top) q := by
      rw [← hqdef]
      exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 aExp_top_odd)
    have hamono : ∀ B ∈ F, ∀ B' ∈ F, B ⊆ B' →
        aExp ω (ω B₀) q top B ≤ aExp ω (ω B₀) q top B' := fun B hB B' hB' h =>
      aExp_mono (hmono B hB B' hB' h) (fun hBt => Finset.Subset.antisymm (hsub B' hB') (hBt ▸ h))
    generalize hadef : aExp ω (ω B₀) q top = a at haD hD ha₀ hcop hamono
    have hR1 : ∀ B ∈ F, 2 ^ a B * ω B₀ ^ q ≤ 2 * ω B ^ q := fun B hB => by
      rw [← hadef]; exact aExp_R1 hwpos (hw B hB)
    have hR2 : ∀ B ∈ F, ω B ^ q ≤ 2 ^ (a B + 1) * ω B₀ ^ q := fun B hB => by
      rw [← hadef]; exact aExp_R2 hwpos (hw B hB)
    -- mixing
    have hε : (0 : ℚ) < 1 / 2 ^ (q * a top) := by positivity
    obtain ⟨k, lo, hi, hb, hlo, hlohi, hhi⟩ :=
      exists_tight_bound (S := F) (a := a) hq hFne hD hB₀ ha₀ htop hcop hε
    have hpair : ∀ B ∈ F, ∀ B' ∈ F,
        (T F a q k (a B) : ℚ) * (ω B' : ℚ) ≤
          (1 + 1 / (2 * s)) * ((T F a q k (a B') : ℚ) * (ω B : ℚ)) := by
      intro B hB B' hB'
      have h := pair_bound hq hFne hb hlo hlohi hε.le hhi (one_add_inv_pow_le_two _) hR1 hR2
        haD hB hB'
      exact pair_bound_root hq (by positivity) (by positivity) (by linarith) h8 h
    -- the symmetric power
    have hmonoG : ∀ A ∈ Fintype.piFinset (fun _ : Fin (k + 1) => F),
        ∀ B ∈ Fintype.piFinset (fun _ : Fin (k + 1) => F), (∀ i, A i ⊆ B i) →
          (∑ i, a (A i)) / q ≤ (∑ i, a (B i)) / q := by
      intro A hA B hB h
      rw [Fintype.mem_piFinset] at hA hB
      exact Nat.div_le_div_right (sum_le_sum fun i _ => hamono _ (hA i) _ (hB i) (h i))
    have hsymm : ∀ (σ : Equiv.Perm (Fin (k + 1))) (A : Fin (k + 1) → Finset α),
        (∑ i, a ((A ∘ σ) i)) / q = (∑ i, a (A i)) / q := by
      intro σ A
      have : ∑ i, a ((A ∘ σ) i) = ∑ i, a (A i) := Equiv.sum_comp σ (fun i => a (A i))
      rw [this]
    have hzero : ∃ A ∈ Fintype.piFinset (fun _ : Fin (k + 1) => F), (∑ i, a (A i)) / q = 0 := by
      refine ⟨fun _ => B₀, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        exact fun _ => hB₀
      · simp [ha₀]
    obtain ⟨x, hx⟩ := symmetric_power hF F hUC hne k (fun A => (∑ i, a (A i)) / q)
      hmonoG hsymm hzero
    rw [sum_tuples_all F a q k, sum_tuples_filter F a q k (fun B => x ∈ B)] at hx
    have hxQ : ∑ B ∈ F, (T F a q k (a B) : ℚ) ≤
        2 * ∑ B ∈ F.filter (fun B => x ∈ B), (T F a q k (a B) : ℚ) := by
      exact_mod_cast hx
    have htr := weights_transfer F (F.filter (fun B => x ∈ B)) hFne (fun B => (ω B : ℚ))
      (fun B => (T F a q k (a B) : ℚ)) (fun B _ => by positivity)
      (fun B _ => by exact_mod_cast T_pos hFne k (a B)) (filter_subset _ _) (by linarith)
      hpair hxQ
    have hc := hcon x
    have hcQ : 2 * ∑ B ∈ F.filter (fun B => x ∈ B), (ω B : ℚ) ≤ s - 1 := by
      have : 2 * ∑ B ∈ F.filter (fun B => x ∈ B), ω B + 1 ≤ ∑ A ∈ F, ω A := hc
      rw [← hSdef]
      have h' : ((2 * ∑ B ∈ F.filter (fun B => x ∈ B), ω B + 1 : ℕ) : ℚ) ≤
          ((∑ A ∈ F, ω A : ℕ) : ℚ) := by exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have hsQ : ∑ B ∈ F, (ω B : ℚ) = s := by
      rw [← hSdef]
      push_cast
      rfl
    rw [hsQ] at htr
    have hfin : s ≤ (1 + 1 / (2 * s)) ^ 2 * (s - 1) :=
      htr.trans (mul_le_mul_of_nonneg_left hcQ (by positivity))
    exact absurd hfin (not_le.2 (rho_sq_lt s hSpos))

/-- **Frankl's conjecture implies its monotone-weighted form.** -/
theorem frankl_imp_mwf (hF : Frankl) (F : Finset (Finset α)) (hUC : UnionClosed F)
    (ω : Finset α → ℕ) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B)
    (hpos : ∃ A ∈ F, A.Nonempty ∧ 0 < ω A) :
    ∃ x : α, ∑ A ∈ F, ω A ≤ 2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A := by
  classical
  have hUC' : UnionClosed (F.filter (fun A => 0 < ω A)) := by
    intro A hA B hB
    rw [mem_filter] at hA hB ⊢
    have hAB := hUC A hA.1 B hB.1
    exact ⟨hAB, hA.2.trans_le (hmono A hA.1 _ hAB subset_union_left)⟩
  obtain ⟨A₁, hA₁, hA₁ne, hA₁pos⟩ := hpos
  obtain ⟨x, hx⟩ := mwf_pos hF (F.filter (fun A => 0 < ω A)) hUC' ω
    (fun A hA B hB h => hmono A (mem_filter.1 hA).1 B (mem_filter.1 hB).1 h)
    (fun A hA => (mem_filter.1 hA).2) ⟨A₁, mem_filter.2 ⟨hA₁, hA₁pos⟩, hA₁ne⟩
  refine ⟨x, ?_⟩
  have e1 : ∑ A ∈ F.filter (fun A => 0 < ω A), ω A = ∑ A ∈ F, ω A := by
    rw [sum_filter]
    refine sum_congr rfl fun A _ => ?_
    split_ifs with h
    · rfl
    · omega
  have e2 : ∑ A ∈ (F.filter (fun A => 0 < ω A)).filter (fun A => x ∈ A), ω A =
      ∑ A ∈ F.filter (fun A => x ∈ A), ω A := by
    rw [filter_comm, sum_filter]
    refine sum_congr rfl fun A _ => ?_
    split_ifs with h
    · rfl
    · omega
  rw [e1, e2] at hx
  exact hx

/-- The monotone-weighted form of Frankl's conjecture (natural-number weights). -/
def MWF : Prop :=
  ∀ (β : Type) [DecidableEq β] (F : Finset (Finset β)) (ω : Finset β → ℕ),
    UnionClosed F → (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
      (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) →
        ∃ x : β, ∑ A ∈ F, ω A ≤ 2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A

/-- **Frankl's conjecture is equivalent to its monotone-weighted form.** -/
theorem frankl_iff_mwf : Frankl ↔ MWF := by
  constructor
  · intro hF β _ F ω hUC hmono hpos
    exact frankl_imp_mwf hF F hUC ω hmono hpos
  · intro h β _ F hUC hne
    obtain ⟨A, hA, hAne⟩ := hne
    obtain ⟨x, hx⟩ := h β F (fun _ => 1) hUC (fun _ _ _ _ _ => le_rfl)
      ⟨A, hA, hAne, Nat.one_pos⟩
    refine ⟨x, ?_⟩
    simpa using hx

end FranklA
