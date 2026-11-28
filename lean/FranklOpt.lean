/-
Theorem B of notes/ADDENDA.md §2: if the optimal constant of the union-closed conjecture is
attained, the monotone-weighted form has the same optimal constant.

Main results (namespace `FranklOpt`):
* `theorem_B` : `FUNC c` (every union-closed family with a nonempty member has an element of
  frequency `≥ c`) and a union-closed `H₀` with a nonempty member whose elements all have
  frequency `≤ c` give `WR c` (the weighted statement with constant `c`, real weights).
* `theorem_B_optimal` : under the same hypotheses `c` is also the largest constant for `WR`.
* `ext_of_attained` : the `H₀`-extension (the analogue of `FranklA.cube_extension`, base `|H₀|`).

The approximation step is that of `FranklB`–`FranklD` with base `b = |H₀|` instead of `2` and the
constant `m / b` instead of `1/2`.  The first sections below are copies of `FranklB.lean`,
`FranklC.lean` and `FranklD.lean` with this change (`T`, `Bound`, `contract`, `exists_tight_bound`,
`pair_bound` with constant `2 b²`, `weights_transfer`, `aExp`).  Nothing here proves Frankl's
conjecture: `FUNC c` and the attainment are hypotheses.
-/
import FranklD
import FranklDual

open Finset

set_option linter.unusedSectionVars false


namespace FranklOpt

section Mixing

variable {ι : Type} (S : Finset ι) (a : ι → ℕ) (q b : ℕ)

/-- Total weight of `k`-step paths started at offset `c`. -/
def T : ℕ → ℕ → ℕ
  | 0, c => b ^ (c / q)
  | k + 1, c => ∑ B ∈ S, T k (c + a B)

theorem T_zero (c : ℕ) : T S a q b 0 c = b ^ (c / q) := rfl

theorem T_succ (k c : ℕ) : T S a q b (k + 1) c = ∑ B ∈ S, T S a q b k (c + a B) := rfl

variable {S a q b} [Fact (1 < b)]

theorem T_pos (hS : S.Nonempty) (k c : ℕ) : 0 < T S a q b k c := by
  induction k generalizing c with
  | zero => rw [T_zero]; exact pow_pos (zero_lt_one.trans Fact.out) _
  | succ k ih =>
    rw [T_succ]
    exact sum_pos (fun B _ => ih _) hS

theorem T_add_q (hq : 0 < q) (k c : ℕ) : T S a q b k (c + q) = b * T S a q b k c := by
  induction k generalizing c with
  | zero => rw [T_zero, T_zero, Nat.add_div_right c hq, pow_succ, mul_comm]
  | succ k ih =>
    simp only [T_succ]
    rw [mul_sum]
    refine sum_congr rfl fun B _ => ?_
    rw [add_right_comm, ih]

theorem T_le_succ_arg (k c : ℕ) : T S a q b k c ≤ T S a q b k (c + 1) := by
  induction k generalizing c with
  | zero =>
    rw [T_zero, T_zero]
    exact Nat.pow_le_pow_right (zero_lt_one.trans Fact.out) (Nat.div_le_div_right (Nat.le_succ c))
  | succ k ih =>
    simp only [T_succ]
    refine sum_le_sum fun B _ => ?_
    rw [add_right_comm]
    exact ih _

theorem T_mono (k : ℕ) {c c' : ℕ} (h : c ≤ c') : T S a q b k c ≤ T S a q b k c' :=
  monotone_nat_of_le_succ (fun c => T_le_succ_arg (S := S) (a := a) (q := q) k c) h

theorem T_add_mul_q (hq : 0 < q) (k c D : ℕ) :
    T S a q b k (c + D * q) = b ^ D * T S a q b k c := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Nat.succ_mul, ← add_assoc, T_add_q hq, ih, pow_succ]
    ring

theorem T_succ_le (hq : 0 < q) {D : ℕ} (hD : ∀ B ∈ S, a B ≤ D * q) (k c : ℕ) :
    T S a q b (k + 1) c ≤ S.card * b ^ D * T S a q b k c := by
  rw [T_succ]
  calc ∑ B ∈ S, T S a q b k (c + a B) ≤ ∑ _B ∈ S, b ^ D * T S a q b k c := by
        refine sum_le_sum fun B hB => ?_
        rw [← T_add_mul_q hq]
        exact T_mono k (Nat.add_le_add_left (hD B hB) c)
    _ = S.card * b ^ D * T S a q b k c := by
        rw [sum_const, smul_eq_mul]
        ring

variable (S a q b) in
/-- Two-sided bound on the ratios `T k (c+1) / T k c`, uniformly in `c`. -/
def Bound (k : ℕ) (lo hi : ℚ) : Prop :=
  ∀ c, lo * (T S a q b k c : ℚ) ≤ T S a q b k (c + 1) ∧ (T S a q b k (c + 1) : ℚ) ≤ hi * T S a q b k c

theorem bound_zero (hq : 0 < q) : Bound S a q b 0 1 b := by
  intro c
  have h1 : T S a q b 0 c ≤ T S a q b 0 (c + 1) := T_le_succ_arg 0 c
  have h2 : T S a q b 0 (c + 1) ≤ b * T S a q b 0 c := by
    rw [← T_add_q hq]
    exact T_mono 0 (Nat.add_le_add_left hq c)
  constructor
  · rw [one_mul]
    exact_mod_cast h1
  · exact_mod_cast h2

theorem bound_succ {k : ℕ} {lo hi : ℚ} (h : Bound S a q b k lo hi) :
    Bound S a q b (k + 1) lo hi := by
  intro c
  simp only [T_succ]
  push_cast
  rw [mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun B _ => ?_
    have := (h (c + a B)).1
    rw [add_right_comm c 1 (a B)]
    exact this
  · refine sum_le_sum fun B _ => ?_
    have := (h (c + a B)).2
    rw [add_right_comm c 1 (a B)]
    exact this

theorem bound_add {k : ℕ} {lo hi : ℚ} (h : Bound S a q b k lo hi) (i : ℕ) :
    Bound S a q b (k + i) lo hi := by
  induction i with
  | zero => exact h
  | succ i ih => exact bound_succ ih

/-- The ratio inequality at `c` only depends on `c` modulo `q`. -/
theorem ratio_shift (hq : 0 < q) (k : ℕ) (m : ℚ) (c : ℕ) :
    m * (T S a q b k (c + q) : ℚ) ≤ T S a q b k (c + q + 1) ↔
      m * (T S a q b k c : ℚ) ≤ T S a q b k (c + 1) := by
  rw [add_right_comm c q 1, T_add_q hq, T_add_q hq]
  push_cast
  have hb0 : (0 : ℚ) < b := by exact_mod_cast (zero_lt_one.trans (Fact.out : 1 < b))
  have e : m * ((b : ℚ) * (T S a q b k c : ℚ)) = (b : ℚ) * (m * (T S a q b k c : ℚ)) := by ring
  rw [e]
  exact mul_le_mul_iff_right₀ hb0

theorem ratio_shift_mul (hq : 0 < q) (k : ℕ) (m : ℚ) (r n : ℕ) :
    m * (T S a q b k (r + n * q) : ℚ) ≤ T S a q b k (r + n * q + 1) ↔
      m * (T S a q b k r : ℚ) ≤ T S a q b k (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : r + (n + 1) * q = r + n * q + q := by ring
    rw [e, ratio_shift hq, ih]

theorem ratio_periodic (hq : 0 < q) (k : ℕ) (m : ℚ) {c cs : ℕ} (h : c % q = cs % q) :
    m * (T S a q b k c : ℚ) ≤ T S a q b k (c + 1) ↔
      m * (T S a q b k cs : ℚ) ≤ T S a q b k (cs + 1) := by
  have e1 : c = c % q + (c / q) * q := by
    have := Nat.mod_add_div c q
    rw [mul_comm] at this
    exact this.symm
  have e2 : cs = c % q + (cs / q) * q := by
    have := Nat.mod_add_div cs q
    rw [mul_comm, ← h] at this
    exact this.symm
  have i1 := ratio_shift_mul (S := S) (a := a) (b := b) hq k m (c % q) (c / q)
  have i2 := ratio_shift_mul (S := S) (a := a) (b := b) hq k m (c % q) (cs / q)
  rw [← e1] at i1
  rw [← e2] at i2
  exact i1.trans i2.symm

/-- One step of the dynamics spreads an improved lower bound, losing a factor `1/(|S|·2^D)`. -/
theorem step_improve (hq : 0 < q) (hS : S.Nonempty) {D : ℕ} (hD : ∀ B ∈ S, a B ≤ D * q)
    {K : ℕ} {lo hi e : ℚ} (hb : Bound S a q b K lo hi) (he : 0 ≤ e) {Bs : ι} (hBs : Bs ∈ S)
    {c : ℕ}
    (h : (lo + e) * (T S a q b K (c + a Bs) : ℚ) ≤ T S a q b K (c + a Bs + 1)) :
    (lo + e * (1 / ((S.card : ℚ) * b ^ D))) * (T S a q b (K + 1) c : ℚ) ≤
      T S a q b (K + 1) (c + 1) := by
  have hden : (0 : ℚ) < (S.card : ℚ) * b ^ D := by
    have : (0 : ℚ) < S.card := by exact_mod_cast Finset.card_pos.2 hS
    have hb0 : (0 : ℚ) < b := by exact_mod_cast (zero_lt_one.trans (Fact.out : 1 < b))
    positivity
  have f1 : (T S a q b (K + 1) c : ℚ) ≤ (S.card : ℚ) * b ^ D * T S a q b K c := by
    exact_mod_cast T_succ_le hq hD K c
  have f2 : (T S a q b K c : ℚ) ≤ T S a q b K (c + a Bs) := by
    exact_mod_cast T_mono K (Nat.le_add_right c (a Bs))
  have hsum : (T S a q b (K + 1) (c + 1) : ℚ) - lo * T S a q b (K + 1) c =
      ∑ B ∈ S, ((T S a q b K (c + a B + 1) : ℚ) - lo * T S a q b K (c + a B)) := by
    simp only [T_succ]
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun B _ => ?_
    rw [add_right_comm c 1 (a B)]
  have hterm : ∀ B ∈ S, 0 ≤ (T S a q b K (c + a B + 1) : ℚ) - lo * T S a q b K (c + a B) :=
    fun B _ => sub_nonneg.2 (hb _).1
  have hsingle := single_le_sum hterm hBs
  rw [add_mul] at h
  have h4 : e * (T S a q b K c : ℚ) ≤ e * T S a q b K (c + a Bs) :=
    mul_le_mul_of_nonneg_left f2 he
  have h5 : (T S a q b (K + 1) c : ℚ) / ((S.card : ℚ) * b ^ D) ≤ T S a q b K c := by
    rw [div_le_iff₀ hden]
    linarith
  have h6 : e * ((T S a q b (K + 1) c : ℚ) / ((S.card : ℚ) * b ^ D)) ≤ e * T S a q b K c :=
    mul_le_mul_of_nonneg_left h5 he
  have e7 : (lo + e * (1 / ((S.card : ℚ) * b ^ D))) * (T S a q b (K + 1) c : ℚ) =
      lo * T S a q b (K + 1) c + e * ((T S a q b (K + 1) c : ℚ) / ((S.card : ℚ) * b ^ D)) := by
    ring
  rw [e7]
  linarith

/-- An improved lower bound at one residue class spreads to the classes reachable in `i` steps. -/
theorem improve (hq : 0 < q) (hS : S.Nonempty) {D : ℕ} (hD : ∀ B ∈ S, a B ≤ D * q)
    {B₀ B₁ : ι} (hB₀ : B₀ ∈ S) (ha₀ : a B₀ = 0) (hB₁ : B₁ ∈ S)
    {k : ℕ} {lo hi mid : ℚ} (hb : Bound S a q b k lo hi) (hmid : lo ≤ mid) {cs : ℕ}
    (hcs : mid * (T S a q b k cs : ℚ) ≤ T S a q b k (cs + 1)) :
    ∀ i j c, j ≤ i → (c + j * a B₁) % q = cs % q →
      (lo + (mid - lo) * (1 / ((S.card : ℚ) * b ^ D)) ^ i) * (T S a q b (k + i) c : ℚ) ≤
        T S a q b (k + i) (c + 1) := by
  intro i
  induction i with
  | zero =>
    intro j c hj hc
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    simp only [zero_mul, add_zero] at hc
    have e : lo + (mid - lo) * (1 / ((S.card : ℚ) * b ^ D)) ^ 0 = mid := by
      rw [pow_zero]; ring
    rw [e]
    exact (ratio_periodic hq k mid hc).2 hcs
  | succ i ih =>
    intro j c hj hc
    have hbi : Bound S a q b (k + i) lo hi := bound_add hb i
    have hδ : (0 : ℚ) ≤ 1 / ((S.card : ℚ) * b ^ D) := by positivity
    have he : 0 ≤ (mid - lo) * (1 / ((S.card : ℚ) * b ^ D)) ^ i :=
      mul_nonneg (sub_nonneg.2 hmid) (pow_nonneg hδ _)
    rcases Nat.lt_or_ge j (i + 1) with hlt | hge
    · have h := ih j c (Nat.lt_succ_iff.1 hlt) hc
      have h' : (lo + (mid - lo) * (1 / ((S.card : ℚ) * b ^ D)) ^ i) *
          (T S a q b (k + i) (c + a B₀) : ℚ) ≤ T S a q b (k + i) (c + a B₀ + 1) := by
        rw [ha₀, add_zero]
        exact h
      have := step_improve hq hS hD hbi he hB₀ h'
      rw [pow_succ, ← mul_assoc]
      exact this
    · obtain rfl : j = i + 1 := le_antisymm hj hge
      have hc' : (c + a B₁ + i * a B₁) % q = cs % q := by
        rw [← hc]
        congr 1
        ring
      have h := ih i (c + a B₁) le_rfl hc'
      have := step_improve hq hS hD hbi he hB₁ h
      rw [pow_succ, ← mul_assoc]
      exact this

/-- If `a₁` is a unit modulo `q`, every residue is reached from every offset in fewer than `q` steps. -/
theorem exists_steps {q a₁ : ℕ} (hq : 0 < q) (hcop : Nat.Coprime a₁ q) (c cs : ℕ) :
    ∃ j, j < q ∧ (c + j * a₁) % q = cs % q := by
  have : NeZero q := ⟨Nat.pos_iff_ne_zero.1 hq⟩
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime a₁ hcop
  let j : ℕ := ((((cs : ZMod q) - (c : ZMod q)) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q))).val
  refine ⟨j, ZMod.val_lt _, ?_⟩
  have hu : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (a₁ : ZMod q) = 1 := by
    have h1 : ((u : (ZMod q)ˣ) : ZMod q) = (a₁ : ZMod q) := ZMod.coe_unitOfCoprime a₁ hcop
    rw [← h1]
    exact Units.inv_mul u
  have key : ((c + j * a₁ : ℕ) : ZMod q) = ((cs : ℕ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val, mul_assoc, hu]
    ring
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 key

end Mixing

section Contraction

variable {ι : Type} {S : Finset ι} {a : ι → ℕ} {q b : ℕ} [Fact (1 < b)]

theorem delta_bounds (hS : S.Nonempty) (D : ℕ) :
    0 < 1 / ((S.card : ℚ) * b ^ D) ∧ 1 / ((S.card : ℚ) * b ^ D) ≤ 1 := by
  have hcard : (1 : ℚ) ≤ S.card := by exact_mod_cast Finset.card_pos.2 hS
  have hpow : (1 : ℚ) ≤ b ^ D := one_le_pow₀ (by exact_mod_cast (Fact.out : 1 < b).le)
  have hden : (1 : ℚ) ≤ (S.card : ℚ) * b ^ D := by nlinarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by linarith)]
  exact hden

/-- One block of `q` steps shrinks the width of the ratio window by a fixed factor. -/
theorem contract (hq : 0 < q) (hS : S.Nonempty) {D : ℕ} (hD : ∀ B ∈ S, a B ≤ D * q)
    {B₀ B₁ : ι} (hB₀ : B₀ ∈ S) (ha₀ : a B₀ = 0) (hB₁ : B₁ ∈ S) (hcop : Nat.Coprime (a B₁) q)
    {k : ℕ} {lo hi : ℚ} (hb : Bound S a q b k lo hi) (hlohi : lo ≤ hi) :
    ∃ lo' hi' : ℚ, Bound S a q b (k + q) lo' hi' ∧ lo ≤ lo' ∧ lo' ≤ hi' ∧ hi' ≤ hi ∧
      hi' - lo' ≤ (1 - (1 / ((S.card : ℚ) * b ^ D)) ^ q / 2) * (hi - lo) := by
  obtain ⟨hδpos, hδ1⟩ := delta_bounds (b := b) hS D
  have hδq0 : 0 ≤ (1 / ((S.card : ℚ) * b ^ D)) ^ q := pow_nonneg hδpos.le q
  have hδq1 : (1 / ((S.card : ℚ) * b ^ D)) ^ q ≤ 1 := pow_le_one₀ hδpos.le hδ1
  by_cases h : ∃ cs, (lo + hi) / 2 * (T S a q b k cs : ℚ) ≤ T S a q b k (cs + 1)
  · obtain ⟨cs, hcs⟩ := h
    have hmid : lo ≤ (lo + hi) / 2 := by linarith
    refine ⟨lo + ((lo + hi) / 2 - lo) * (1 / ((S.card : ℚ) * b ^ D)) ^ q, hi, ?_, ?_, ?_, le_rfl, ?_⟩
    · intro c
      obtain ⟨j, hj, hjc⟩ := exists_steps hq hcop c cs
      exact ⟨improve hq hS hD hB₀ ha₀ hB₁ hb hmid hcs q j c hj.le hjc, (bound_add hb q c).2⟩
    · nlinarith
    · nlinarith
    · have e : hi - (lo + ((lo + hi) / 2 - lo) * (1 / ((S.card : ℚ) * b ^ D)) ^ q) =
          (1 - (1 / ((S.card : ℚ) * b ^ D)) ^ q / 2) * (hi - lo) := by ring
      rw [e]
  · push Not at h
    refine ⟨lo, (lo + hi) / 2, ?_, le_rfl, by linarith, by linarith, ?_⟩
    · have hb' : Bound S a q b k lo ((lo + hi) / 2) := fun c => ⟨(hb c).1, (h c).le⟩
      exact bound_add hb' q
    · nlinarith

theorem exists_bound_pow (hq : 0 < q) (hS : S.Nonempty) {D : ℕ} (hD : ∀ B ∈ S, a B ≤ D * q)
    {B₀ B₁ : ι} (hB₀ : B₀ ∈ S) (ha₀ : a B₀ = 0) (hB₁ : B₁ ∈ S) (hcop : Nat.Coprime (a B₁) q)
    (m : ℕ) :
    ∃ lo hi : ℚ, Bound S a q b (m * q) lo hi ∧ 1 ≤ lo ∧ lo ≤ hi ∧ hi ≤ b ∧
      hi - lo ≤ (b - 1) * (1 - (1 / ((S.card : ℚ) * b ^ D)) ^ q / 2) ^ m := by
  obtain ⟨hδpos, hδ1⟩ := delta_bounds (b := b) hS D
  have hδq1 : (1 / ((S.card : ℚ) * b ^ D)) ^ q ≤ 1 := pow_le_one₀ hδpos.le hδ1
  have hθ0 : (0 : ℚ) ≤ 1 - (1 / ((S.card : ℚ) * b ^ D)) ^ q / 2 := by linarith
  induction m with
  | zero =>
    have hb1 : (1 : ℚ) ≤ b := by exact_mod_cast (Fact.out : 1 < b).le
    refine ⟨1, b, ?_, le_rfl, hb1, le_rfl, by rw [pow_zero, mul_one]⟩
    rw [zero_mul]
    exact bound_zero hq
  | succ m ih =>
    obtain ⟨lo, hi, hb, h1, h2, h3, h4⟩ := ih
    obtain ⟨lo', hi', hb', g1, g2, g3, g4⟩ := contract hq hS hD hB₀ ha₀ hB₁ hcop hb h2
    refine ⟨lo', hi', ?_, by linarith, g2, by linarith, ?_⟩
    · have e : (m + 1) * q = m * q + q := by ring
      rw [e]
      exact hb'
    · have e : ((b : ℚ) - 1) * (1 - (1 / ((S.card : ℚ) * b ^ D)) ^ q / 2) ^ (m + 1) =
          (1 - (1 / ((S.card : ℚ) * b ^ D)) ^ q / 2) *
            (((b : ℚ) - 1) * (1 - (1 / ((S.card : ℚ) * b ^ D)) ^ q / 2) ^ m) := by ring
      rw [e]
      exact g4.trans (mul_le_mul_of_nonneg_left h4 hθ0)

/-- The ratio window can be made as narrow as desired. -/
theorem exists_tight_bound (hq : 0 < q) (hS : S.Nonempty) {D : ℕ} (hD : ∀ B ∈ S, a B ≤ D * q)
    {B₀ B₁ : ι} (hB₀ : B₀ ∈ S) (ha₀ : a B₀ = 0) (hB₁ : B₁ ∈ S) (hcop : Nat.Coprime (a B₁) q)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ (k : ℕ) (lo hi : ℚ), Bound S a q b k lo hi ∧ 1 ≤ lo ∧ lo ≤ hi ∧ hi ≤ lo + ε := by
  obtain ⟨hδpos, hδ1⟩ := delta_bounds (b := b) hS D
  have hδq0 : 0 < (1 / ((S.card : ℚ) * b ^ D)) ^ q := pow_pos hδpos q
  have hδq1 : (1 / ((S.card : ℚ) * b ^ D)) ^ q ≤ 1 := pow_le_one₀ hδpos.le hδ1
  have hθ0 : (0 : ℚ) ≤ 1 - (1 / ((S.card : ℚ) * b ^ D)) ^ q / 2 := by linarith
  have hθ1 : 1 - (1 / ((S.card : ℚ) * b ^ D)) ^ q / 2 < (1 : ℚ) := by linarith
  have hb1 : (0 : ℚ) < (b : ℚ) - 1 := by
    have : (1 : ℚ) < b := by exact_mod_cast (Fact.out : 1 < b)
    linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hb1) hθ1
  obtain ⟨lo, hi, hb, h1, h2, _, h4⟩ := exists_bound_pow (b := b) hq hS hD hB₀ ha₀ hB₁ hcop m
  have h5 : ((b : ℚ) - 1) * (1 - (1 / ((S.card : ℚ) * b ^ D)) ^ q / 2) ^ m < ε := by
    have := mul_lt_mul_of_pos_left hm hb1
    rwa [mul_div_cancel₀ ε hb1.ne'] at this
  exact ⟨m * q, lo, hi, hb, h1, h2, by linarith⟩

theorem bound_pow_upper {k : ℕ} {lo hi : ℚ} (hb : Bound S a q b k lo hi) (hhi : 0 ≤ hi)
    (c j : ℕ) : (T S a q b k (c + j) : ℚ) ≤ hi ^ j * T S a q b k c := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := (hb (c + j)).2
    rw [← add_assoc, pow_succ]
    calc (T S a q b k (c + j + 1) : ℚ) ≤ hi * T S a q b k (c + j) := h1
      _ ≤ hi * (hi ^ j * T S a q b k c) := mul_le_mul_of_nonneg_left ih hhi
      _ = hi ^ j * hi * T S a q b k c := by ring

theorem bound_pow_lower {k : ℕ} {lo hi : ℚ} (hb : Bound S a q b k lo hi) (hlo : 0 ≤ lo)
    (c j : ℕ) : lo ^ j * (T S a q b k c : ℚ) ≤ T S a q b k (c + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := (hb (c + j)).1
    rw [← add_assoc, pow_succ]
    calc lo ^ j * lo * (T S a q b k c : ℚ) = lo * (lo ^ j * T S a q b k c) := by ring
      _ ≤ lo * T S a q b k (c + j) := mul_le_mul_of_nonneg_left ih hlo
      _ ≤ T S a q b k (c + j + 1) := h1

theorem bound_period (hq : 0 < q) (hS : S.Nonempty) {k : ℕ} {lo hi : ℚ}
    (hb : Bound S a q b k lo hi) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) : lo ^ q ≤ b ∧ b ≤ hi ^ q := by
  have hT : (0 : ℚ) < T S a q b k 0 := by exact_mod_cast T_pos hS k 0
  have h1 := bound_pow_lower hb hlo 0 q
  have h2 := bound_pow_upper hb hhi 0 q
  have e : (T S a q b k (0 + q) : ℚ) = b * T S a q b k 0 := by exact_mod_cast T_add_q hq k 0
  rw [e] at h1 h2
  exact ⟨le_of_mul_le_mul_right h1 hT, le_of_mul_le_mul_right h2 hT⟩

end Contraction

end FranklOpt

namespace FranklOpt

section Sandwich

variable {ι : Type} {S : Finset ι} {a : ι → ℕ} {q b : ℕ} [Fact (1 < b)]

/-- Pairwise comparison, in `q`-th powers, between the marginals and the weights (base `b`,
constant `2 b²`; `FranklA.pair_bound` is the case `b = 2`). -/
theorem pair_bound (hq : 0 < q) (hS : S.Nonempty) {k : ℕ} {lo hi ε : ℚ}
    (hb : Bound S a q b k lo hi) (hlo : 1 ≤ lo) (hlohi : lo ≤ hi) (hε : 0 ≤ ε)
    (hhi : hi ≤ lo + ε) {D : ℕ} (hεD : (1 + ε) ^ (q * D) ≤ 2) {ω : ι → ℕ} {wmin : ℕ}
    (hR1 : ∀ B ∈ S, b ^ a B * wmin ^ q ≤ b * ω B ^ q)
    (hR2 : ∀ B ∈ S, ω B ^ q ≤ b ^ (a B + 1) * wmin ^ q)
    (haD : ∀ B ∈ S, a B ≤ D) {B B' : ι} (hB : B ∈ S) (hB' : B' ∈ S) :
    ((T S a q b k (a B) : ℚ) * ω B') ^ q ≤ 2 * (b : ℚ) ^ 2 * ((T S a q b k (a B') : ℚ) * ω B) ^ q := by
  have hb0 : (0 : ℚ) < b := by exact_mod_cast (zero_lt_one.trans (Fact.out : 1 < b))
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
  have hMnn : ∀ c, (0 : ℚ) ≤ T S a q b k c := fun c => by positivity
  have hwq0 : (0 : ℚ) ≤ (wmin : ℚ) ^ q := by positivity
  have r1 : ∀ C ∈ S, (b : ℚ) ^ a C * (wmin : ℚ) ^ q ≤ b * (ω C : ℚ) ^ q := fun C hC => by
    exact_mod_cast hR1 C hC
  have r2 : ∀ C ∈ S, (ω C : ℚ) ^ q ≤ (b : ℚ) ^ (a C + 1) * (wmin : ℚ) ^ q := fun C hC => by
    exact_mod_cast hR2 C hC
  rcases le_total (a B') (a B) with hle | hle
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    have hjD : j ≤ D := by
      have := haD B hB
      omega
    have hM : (T S a q b k (a B) : ℚ) ≤ hi ^ j * T S a q b k (a B') := by
      rw [hj]
      exact bound_pow_upper hb hhi0 _ j
    have hMq : (T S a q b k (a B) : ℚ) ^ q ≤ (hi ^ q) ^ j * (T S a q b k (a B') : ℚ) ^ q := by
      have := pow_le_pow_left₀ (hMnn _) hM q
      rwa [mul_pow, pow_right_comm] at this
    have hHj : (hi ^ q) ^ j ≤ (b : ℚ) ^ j * 2 := by
      calc (hi ^ q) ^ j ≤ (lo ^ q * (1 + ε) ^ q) ^ j := pow_le_pow_left₀ hHq0 hHE j
        _ ≤ ((b : ℚ) * (1 + ε) ^ q) ^ j :=
            pow_le_pow_left₀ (mul_nonneg hLq0 hE0) (mul_le_mul_of_nonneg_right hL hE0) j
        _ = (b : ℚ) ^ j * ((1 + ε) ^ q) ^ j := mul_pow _ _ _
        _ ≤ (b : ℚ) ^ j * 2 :=
            mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hE1 hjD).trans hED) (by positivity)
    have e2 : (b : ℚ) ^ a B = (b : ℚ) ^ a B' * (b : ℚ) ^ j := by rw [hj, pow_add]
    calc ((T S a q b k (a B) : ℚ) * ω B') ^ q
        = (T S a q b k (a B) : ℚ) ^ q * (ω B' : ℚ) ^ q := mul_pow _ _ _
      _ ≤ ((hi ^ q) ^ j * (T S a q b k (a B') : ℚ) ^ q) *
            ((b : ℚ) ^ (a B' + 1) * (wmin : ℚ) ^ q) :=
          mul_le_mul hMq (r2 B' hB') (by positivity)
            (mul_nonneg (pow_nonneg hHq0 j) (pow_nonneg (hMnn _) q))
      _ ≤ ((b : ℚ) ^ j * 2 * (T S a q b k (a B') : ℚ) ^ q) *
            ((b : ℚ) ^ (a B' + 1) * (wmin : ℚ) ^ q) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hHj (pow_nonneg (hMnn _) q)
      _ = 2 * b * (T S a q b k (a B') : ℚ) ^ q * ((b : ℚ) ^ a B * (wmin : ℚ) ^ q) := by
          rw [e2, pow_succ]
          ring
      _ ≤ 2 * b * (T S a q b k (a B') : ℚ) ^ q * (b * (ω B : ℚ) ^ q) :=
          mul_le_mul_of_nonneg_left (r1 B hB) (by positivity)
      _ = 2 * (b : ℚ) ^ 2 * ((T S a q b k (a B') : ℚ) * ω B) ^ q := by
          rw [mul_pow]
          ring
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    have hjD : j ≤ D := by
      have := haD B' hB'
      omega
    have hM : lo ^ j * (T S a q b k (a B) : ℚ) ≤ T S a q b k (a B') := by
      rw [hj]
      exact bound_pow_lower hb hlo0 _ j
    have hMq : (lo ^ q) ^ j * (T S a q b k (a B) : ℚ) ^ q ≤ (T S a q b k (a B') : ℚ) ^ q := by
      have := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hlo0 j) (hMnn _)) hM q
      rwa [mul_pow, pow_right_comm] at this
    have hLj : (b : ℚ) ^ j ≤ (lo ^ q) ^ j * 2 := by
      calc (b : ℚ) ^ j ≤ (hi ^ q) ^ j := pow_le_pow_left₀ hb0.le hH j
        _ ≤ (lo ^ q * (1 + ε) ^ q) ^ j := pow_le_pow_left₀ hHq0 hHE j
        _ = (lo ^ q) ^ j * ((1 + ε) ^ q) ^ j := mul_pow _ _ _
        _ ≤ (lo ^ q) ^ j * 2 :=
            mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hE1 hjD).trans hED)
              (pow_nonneg hLq0 j)
    have h3 : (b : ℚ) ^ j * (T S a q b k (a B) : ℚ) ^ q ≤ 2 * (T S a q b k (a B') : ℚ) ^ q := by
      calc (b : ℚ) ^ j * (T S a q b k (a B) : ℚ) ^ q
          ≤ (lo ^ q) ^ j * 2 * (T S a q b k (a B) : ℚ) ^ q :=
            mul_le_mul_of_nonneg_right hLj (pow_nonneg (hMnn _) q)
        _ = 2 * ((lo ^ q) ^ j * (T S a q b k (a B) : ℚ) ^ q) := by ring
        _ ≤ 2 * (T S a q b k (a B') : ℚ) ^ q := mul_le_mul_of_nonneg_left hMq (by norm_num)
    have e2 : (b : ℚ) ^ (a B' + 1) = b * ((b : ℚ) ^ j * (b : ℚ) ^ a B) := by
      rw [hj, pow_succ, pow_add]
      ring
    calc ((T S a q b k (a B) : ℚ) * ω B') ^ q
        = (T S a q b k (a B) : ℚ) ^ q * (ω B' : ℚ) ^ q := mul_pow _ _ _
      _ ≤ (T S a q b k (a B) : ℚ) ^ q * ((b : ℚ) ^ (a B' + 1) * (wmin : ℚ) ^ q) :=
          mul_le_mul_of_nonneg_left (r2 B' hB') (pow_nonneg (hMnn _) q)
      _ = b * (((b : ℚ) ^ j * (T S a q b k (a B) : ℚ) ^ q) * ((b : ℚ) ^ a B * (wmin : ℚ) ^ q)) := by
          rw [e2]
          ring
      _ ≤ b * ((2 * (T S a q b k (a B') : ℚ) ^ q) * (b * (ω B : ℚ) ^ q)) := by
          refine mul_le_mul_of_nonneg_left ?_ hb0.le
          exact mul_le_mul h3 (r1 B hB) (by positivity) (by positivity)
      _ = 2 * (b : ℚ) ^ 2 * ((T S a q b k (a B') : ℚ) * ω B) ^ q := by
          rw [mul_pow]
          ring

end Sandwich

/-- Extracting the `q`-th root with a rational bound `ρ`, `K ≤ ρ ^ q`. -/
theorem pair_bound_root {q : ℕ} (hq : 0 < q) {x y ρ K : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hρ : 0 ≤ ρ) (hK : K ≤ ρ ^ q) (h : x ^ q ≤ K * y ^ q) : x ≤ ρ * y := by
  have h' : x ^ q ≤ (ρ * y) ^ q := by
    rw [mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_right hK (pow_nonneg hy q))
  exact (pow_le_pow_iff_left₀ hx (mul_nonneg hρ hy) hq.ne').1 h'

/-- If two positive weights are pairwise proportional up to a factor `ρ`, an inequality
`m ∑_S M ≤ r ∑_X M` transfers to the other weight with a loss `ρ ^ 2`. -/
theorem weights_transfer {ι : Type} (S X : Finset ι) (hS : S.Nonempty) (ω M : ι → ℚ)
    (hω : ∀ B ∈ S, 0 ≤ ω B) (hM : ∀ B ∈ S, 0 < M B) (hX : X ⊆ S) {ρ m r : ℚ} (hρ : 0 ≤ ρ)
    (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hpair : ∀ B ∈ S, ∀ B' ∈ S, M B * ω B' ≤ ρ * (M B' * ω B))
    (h : m * ∑ B ∈ S, M B ≤ r * ∑ B ∈ X, M B) :
    m * ∑ B ∈ S, ω B ≤ ρ ^ 2 * (r * ∑ B ∈ X, ω B) := by
  obtain ⟨Bs, hBs⟩ := hS
  have hMs := hM Bs hBs
  have h1 : M Bs * ∑ B ∈ S, ω B ≤ ρ * ω Bs * ∑ B ∈ S, M B := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun B hB => ?_
    have := hpair Bs hBs B hB
    linarith
  have h2 : m * (ρ * ω Bs * ∑ B ∈ S, M B) ≤ ρ * ω Bs * (r * ∑ B ∈ X, M B) := by
    have := mul_le_mul_of_nonneg_left h (mul_nonneg hρ (hω Bs hBs))
    linarith
  have h3 : ω Bs * ∑ B ∈ X, M B ≤ ρ * M Bs * ∑ B ∈ X, ω B := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun B hB => ?_
    have := hpair B (hX hB) Bs hBs
    linarith
  have h4 : M Bs * (m * ∑ B ∈ S, ω B) ≤ M Bs * (ρ ^ 2 * (r * ∑ B ∈ X, ω B)) := by
    have h1' := mul_le_mul_of_nonneg_left h1 hm
    have h5 : ρ * ω Bs * (r * ∑ B ∈ X, M B) ≤ ρ * (r * (ρ * M Bs * ∑ B ∈ X, ω B)) := by
      have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hρ hr)
      linarith
    have e : ρ * (r * (ρ * M Bs * ∑ B ∈ X, ω B)) = M Bs * (ρ ^ 2 * (r * ∑ B ∈ X, ω B)) := by
      ring
    have e' : M Bs * (m * ∑ B ∈ S, ω B) = m * (M Bs * ∑ B ∈ S, ω B) := by ring
    linarith
  exact le_of_mul_le_mul_left h4 hMs

section Tuples

variable {ι : Type} (S : Finset ι) (a : ι → ℕ) (q b : ℕ)

/-- `T k c` is the sum over `k`-tuples of indices. -/
theorem sum_tuples (k c : ℕ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin k => S), b ^ ((c + ∑ i, a (t i)) / q) =
      T S a q b k c := by
  induction k generalizing c with
  | zero => simp [T_zero]
  | succ k ih =>
    rw [FranklA.sum_piFinset_succ, T_succ]
    refine sum_congr rfl fun B _ => ?_
    rw [← ih (c + a B)]
    refine sum_congr rfl fun s _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [add_assoc]

/-- Marginal of the tuple weight on the first coordinate. -/
theorem sum_tuples_filter (k : ℕ) (p : ι → Prop) [DecidablePred p] :
    ∑ A ∈ (Fintype.piFinset (fun _ : Fin (k + 1) => S)).filter (fun A => p (A 0)),
        b ^ ((∑ i, a (A i)) / q) =
      ∑ B ∈ S.filter p, T S a q b k (a B) := by
  rw [sum_filter, FranklA.sum_piFinset_succ, sum_filter]
  refine sum_congr rfl fun B _ => ?_
  simp only [Fin.cons_zero]
  split_ifs with h
  · rw [← sum_tuples S a q b k (a B)]
    refine sum_congr rfl fun s _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  · simp

theorem sum_tuples_all (k : ℕ) :
    ∑ A ∈ Fintype.piFinset (fun _ : Fin (k + 1) => S), b ^ ((∑ i, a (A i)) / q) =
      ∑ B ∈ S, T S a q b k (a B) := by
  have h := sum_tuples_filter S a q b k (fun _ => True)
  simpa using h

end Tuples

end FranklOpt

namespace FranklOpt

variable {α : Type} [DecidableEq α]

section Rounding

variable {b : ℕ} [Fact (1 < b)]

/-- Rounded-down base-`b^(1/q)` logarithm of `ω B / wmin`. -/
def a₀ (b : ℕ) (ω : Finset α → ℕ) (wmin q : ℕ) (B : Finset α) : ℕ :=
  Nat.log b (ω B ^ q / wmin ^ q)

/-- The exponent used in the construction: `a₀`, made odd at the top member. -/
def aExp (b : ℕ) (ω : Finset α → ℕ) (wmin q : ℕ) (top B : Finset α) : ℕ :=
  a₀ b ω wmin q B + (if B = top ∧ Even (a₀ b ω wmin q top) then 1 else 0)

variable {ω : Finset α → ℕ} {wmin q : ℕ} {top : Finset α}

theorem a₀_spec (hw : 0 < wmin) {B : Finset α} (hB : wmin ≤ ω B) :
    b ^ a₀ b ω wmin q B * wmin ^ q ≤ ω B ^ q ∧
      ω B ^ q < b ^ (a₀ b ω wmin q B + 1) * wmin ^ q := by
  have hwq : 0 < wmin ^ q := pow_pos hw q
  have hx : ω B ^ q / wmin ^ q ≠ 0 :=
    (Nat.div_pos (Nat.pow_le_pow_left hB q) hwq).ne'
  constructor
  · calc b ^ a₀ b ω wmin q B * wmin ^ q ≤ ω B ^ q / wmin ^ q * wmin ^ q :=
          Nat.mul_le_mul_right _ (Nat.pow_log_le_self b hx)
      _ ≤ ω B ^ q := Nat.div_mul_le_self _ _
  · exact (Nat.div_lt_iff_lt_mul hwq).1 (Nat.lt_pow_succ_log_self Fact.out _)

theorem aExp_le (B : Finset α) : aExp b ω wmin q top B ≤ a₀ b ω wmin q B + 1 := by
  unfold aExp
  split_ifs <;> omega

theorem aExp_R1 (hw : 0 < wmin) {B : Finset α} (hB : wmin ≤ ω B) :
    b ^ aExp b ω wmin q top B * wmin ^ q ≤ b * ω B ^ q := by
  have h1 := (a₀_spec (b := b) (q := q) hw hB).1
  have h2 : b ^ aExp b ω wmin q top B ≤ b ^ (a₀ b ω wmin q B + 1) :=
    Nat.pow_le_pow_right (zero_lt_one.trans Fact.out) (aExp_le B)
  calc b ^ aExp b ω wmin q top B * wmin ^ q ≤ b ^ (a₀ b ω wmin q B + 1) * wmin ^ q :=
        Nat.mul_le_mul_right _ h2
    _ = b * (b ^ a₀ b ω wmin q B * wmin ^ q) := by rw [pow_succ]; ring
    _ ≤ b * ω B ^ q := Nat.mul_le_mul_left _ h1

theorem aExp_R2 (hw : 0 < wmin) {B : Finset α} (hB : wmin ≤ ω B) :
    ω B ^ q ≤ b ^ (aExp b ω wmin q top B + 1) * wmin ^ q := by
  have h1 := (a₀_spec (b := b) (q := q) hw hB).2
  have h2 : b ^ (a₀ b ω wmin q B + 1) ≤ b ^ (aExp b ω wmin q top B + 1) :=
    Nat.pow_le_pow_right (zero_lt_one.trans Fact.out) (Nat.succ_le_succ (Nat.le_add_right _ _))
  exact h1.le.trans (Nat.mul_le_mul_right _ h2)

theorem a₀_mono {B B' : Finset α} (h : ω B ≤ ω B') : a₀ b ω wmin q B ≤ a₀ b ω wmin q B' :=
  Nat.log_mono_right (Nat.div_le_div_right (Nat.pow_le_pow_left h q))

theorem aExp_mono {B B' : Finset α} (h : ω B ≤ ω B') (htop : B = top → B' = top) :
    aExp b ω wmin q top B ≤ aExp b ω wmin q top B' := by
  have h0 := a₀_mono (b := b) (wmin := wmin) (q := q) h
  unfold aExp
  by_cases hB : B = top ∧ Even (a₀ b ω wmin q top)
  · have hB' : B' = top ∧ Even (a₀ b ω wmin q top) := ⟨htop hB.1, hB.2⟩
    simp only [hB, hB', and_self, ↓reduceIte]
    omega
  · simp only [hB, ↓reduceIte]
    split_ifs <;> omega

theorem aExp_top_odd : Odd (aExp b ω wmin q top top) := by
  unfold aExp
  by_cases h : Even (a₀ b ω wmin q top)
  · simp only [h, and_self, ↓reduceIte]
    exact h.add_one
  · simp only [h, and_false, ↓reduceIte, add_zero]
    exact Nat.not_even_iff_odd.1 h

theorem aExp_eq_zero (hw : 0 < wmin) {B : Finset α} (hB : ω B = wmin) (hne : B ≠ top) :
    aExp b ω wmin q top B = 0 := by
  unfold aExp a₀
  simp only [hne, false_and, ↓reduceIte, add_zero, hB, Nat.div_self (pow_pos hw q),
    Nat.log_one_right]

end Rounding

end FranklOpt

namespace FranklOpt

/-- The extension property behind Theorem B: in every nontrivial union-closed family with a
monotone exponent `g` vanishing somewhere, some element carries at least the fraction `m / b`
of the total weight `∑ b ^ g`. -/
def Ext (m b : ℕ) : Prop :=
  ∀ (δ : Type) [DecidableEq δ] (K : Finset (Finset δ)), FranklA.UnionClosed K →
    (∃ A ∈ K, A.Nonempty) → ∀ g : Finset δ → ℕ, (∀ A ∈ K, ∀ B ∈ K, A ⊆ B → g A ≤ g B) →
      (∃ A ∈ K, g A = 0) →
        ∃ e : δ, m * ∑ A ∈ K, b ^ g A ≤ b * ∑ A ∈ K.filter (fun A => e ∈ A), b ^ g A

section Gadget

variable {α γ : Type} [DecidableEq α] [DecidableEq γ]

/-- The coordinates `j < n` of a tuple of subsets of `γ`, as one subset of `ℕ × γ`. -/
def lift {n : ℕ} (S : Fin n → Finset γ) : Finset (ℕ × γ) :=
  univ.biUnion (fun j : Fin n => (S j).image (fun y => ((j : ℕ), y)))

theorem mem_lift {n : ℕ} {S : Fin n → Finset γ} {j : ℕ} {y : γ} :
    (j, y) ∈ lift S ↔ ∃ h : j < n, y ∈ S ⟨j, h⟩ := by
  simp only [lift, mem_biUnion, mem_univ, true_and, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨i, z, hz, rfl, rfl⟩
    exact ⟨i.2, hz⟩
  · rintro ⟨h, hy⟩
    exact ⟨⟨j, h⟩, y, hy, rfl, rfl⟩

theorem lift_injective {n : ℕ} : Function.Injective (lift (γ := γ) (n := n)) := by
  intro S S' h
  funext i
  ext y
  constructor
  · intro hy
    have h1 : ((i : ℕ), y) ∈ lift S := mem_lift.2 ⟨i.2, hy⟩
    rw [h] at h1
    obtain ⟨_, hy'⟩ := mem_lift.1 h1
    exact hy'
  · intro hy
    have h1 : ((i : ℕ), y) ∈ lift S' := mem_lift.2 ⟨i.2, hy⟩
    rw [← h] at h1
    obtain ⟨_, hy'⟩ := mem_lift.1 h1
    exact hy'

theorem disjSum_inj' {A A' : Finset α} {S S' : Finset (ℕ × γ)}
    (h : A.disjSum S = A'.disjSum S') : A = A' ∧ S = S' := by
  constructor
  · ext a
    have := congrArg (fun T : Finset (α ⊕ (ℕ × γ)) => Sum.inl a ∈ T) h
    simpa using this
  · ext i
    have := congrArg (fun T : Finset (α ⊕ (ℕ × γ)) => Sum.inr i ∈ T) h
    simpa using this

theorem disjSum_union' (A A' : Finset α) (S S' : Finset (ℕ × γ)) :
    A.disjSum S ∪ A'.disjSum S' = (A ∪ A').disjSum (S ∪ S') := by
  ext x
  cases x <;> simp

variable (H₀ : Finset (Finset γ)) (g : Finset α → ℕ)

/-- The fibre over `A`: `A` together with a tuple of `g A` members of `H₀` on disjoint copies. -/
def hfibre (A : Finset α) : Finset (Finset (α ⊕ (ℕ × γ))) :=
  (Fintype.piFinset (fun _ : Fin (g A) => H₀)).image (fun S => A.disjSum (lift S))

/-- The `H₀`-extension of `K` by `g` (notes/ADDENDA.md §2). -/
def hExt (K : Finset (Finset α)) : Finset (Finset (α ⊕ (ℕ × γ))) :=
  K.biUnion (hfibre H₀ g)

variable {H₀ g}

theorem mem_hExt {K : Finset (Finset α)} {T : Finset (α ⊕ (ℕ × γ))} :
    T ∈ hExt H₀ g K ↔
      ∃ A ∈ K, ∃ S ∈ Fintype.piFinset (fun _ : Fin (g A) => H₀), A.disjSum (lift S) = T := by
  simp [hExt, hfibre]

theorem unionClosed_hExt {K : Finset (Finset α)} (hK : FranklA.UnionClosed K)
    (hH : ∀ A ∈ H₀, ∀ B ∈ H₀, A ∪ B ∈ H₀) (h0 : ∅ ∈ H₀)
    (hmono : ∀ A ∈ K, ∀ B ∈ K, A ⊆ B → g A ≤ g B) : FranklA.UnionClosed (hExt H₀ g K) := by
  intro T hT T' hT'
  rw [mem_hExt] at hT hT' ⊢
  obtain ⟨A, hA, S, hS, rfl⟩ := hT
  obtain ⟨A', hA', S', hS', rfl⟩ := hT'
  have hU : A ∪ A' ∈ K := hK A hA A' hA'
  have h1 : g A ≤ g (A ∪ A') := hmono A hA _ hU subset_union_left
  have h2 : g A' ≤ g (A ∪ A') := hmono A' hA' _ hU subset_union_right
  rw [Fintype.mem_piFinset] at hS hS'
  let S'' : Fin (g (A ∪ A')) → Finset γ := fun j =>
    (if h : (j : ℕ) < g A then S ⟨j, h⟩ else ∅) ∪ (if h : (j : ℕ) < g A' then S' ⟨j, h⟩ else ∅)
  refine ⟨A ∪ A', hU, S'', ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro j
    simp only [S'']
    split_ifs with ha hb hb
    · exact hH _ (hS _) _ (hS' _)
    · rw [union_empty]; exact hS _
    · rw [empty_union]; exact hS' _
    · rw [union_empty]; exact h0
  · rw [disjSum_union']
    congr 1
    ext ⟨j, y⟩
    rw [mem_union, mem_lift, mem_lift, mem_lift]
    constructor
    · rintro ⟨h, hy⟩
      simp only [S'', mem_union] at hy
      rcases hy with hy | hy
      · split_ifs at hy with ha
        · exact Or.inl ⟨ha, hy⟩
        · exact absurd hy (notMem_empty _)
      · split_ifs at hy with ha
        · exact Or.inr ⟨ha, hy⟩
        · exact absurd hy (notMem_empty _)
    · rintro (⟨h, hy⟩ | ⟨h, hy⟩)
      · refine ⟨lt_of_lt_of_le h h1, ?_⟩
        simp only [S'', mem_union, h, dite_true]
        exact Or.inl hy
      · refine ⟨lt_of_lt_of_le h h2, ?_⟩
        simp only [S'', mem_union, h, dite_true]
        exact Or.inr hy

/-- Counting the members of the extension that satisfy a predicate, fibre by fibre. -/
theorem card_filter_hExt (K : Finset (Finset α)) (p : Finset (α ⊕ (ℕ × γ)) → Prop)
    [DecidablePred p] :
    ((hExt H₀ g K).filter p).card =
      ∑ A ∈ K, ((Fintype.piFinset (fun _ : Fin (g A) => H₀)).filter
        (fun S => p (A.disjSum (lift S)))).card := by
  unfold hExt
  rw [filter_biUnion, card_biUnion]
  · refine sum_congr rfl fun A _ => ?_
    unfold hfibre
    rw [filter_image, card_image_of_injective]
    intro S S' h
    exact lift_injective (disjSum_inj' h).2
  · intro A _ A' _ hne
    show Disjoint (filter p (hfibre H₀ g A)) (filter p (hfibre H₀ g A'))
    rw [Finset.disjoint_left]
    intro T hT hT'
    simp only [hfibre, mem_filter, mem_image] at hT hT'
    obtain ⟨⟨S, _, rfl⟩, _⟩ := hT
    obtain ⟨⟨S', _, h⟩, _⟩ := hT'
    exact hne (disjSum_inj' h).1.symm

theorem card_piFinset_const (n : ℕ) :
    (Fintype.piFinset (fun _ : Fin n => H₀)).card = H₀.card ^ n := by
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

/-- In `H₀ ^ n`, the tuples whose coordinate `j₀` contains `y`. -/
theorem card_piFinset_filter (n : ℕ) (j₀ : Fin n) (y : γ) :
    ((Fintype.piFinset (fun _ : Fin n => H₀)).filter (fun S => y ∈ S j₀)).card * H₀.card =
      (H₀.filter (fun A => y ∈ A)).card * H₀.card ^ n := by
  have hset : (Fintype.piFinset (fun _ : Fin n => H₀)).filter (fun S => y ∈ S j₀) =
      Fintype.piFinset (Function.update (fun _ : Fin n => H₀) j₀ (H₀.filter (fun A => y ∈ A))) := by
    ext S
    simp only [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hS, hy⟩ i
      by_cases hi : i = j₀
      · subst hi
        rw [Function.update_self]
        exact mem_filter.2 ⟨hS i, hy⟩
      · rw [Function.update_of_ne hi]
        exact hS i
    · intro hS
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = j₀
        · subst hi
          have := hS i
          rw [Function.update_self] at this
          exact (mem_filter.1 this).1
        · have := hS i
          rwa [Function.update_of_ne hi] at this
      · have := hS j₀
        rw [Function.update_self] at this
        exact (mem_filter.1 this).2
  rw [hset, Fintype.card_piFinset, prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ j₀),
    Function.update_self]
  have hrest : ∏ x ∈ univ \ {j₀},
      (Function.update (fun _ : Fin n => H₀) j₀ (H₀.filter (fun A => y ∈ A)) x).card =
      H₀.card ^ (n - 1) := by
    rw [prod_congr rfl fun x hx => by
      rw [Function.update_of_ne (by simpa using hx)], prod_const, card_sdiff_of_subset
      (subset_univ _), card_univ, Fintype.card_fin, card_singleton]
  rw [hrest, mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2
    (Fin.pos j₀).ne')]

/-- **The `H₀`-extension (Theorem B, first half).**  If `H₀` is union-closed, contains `∅`, has
every element in at most `m` members, and every nontrivial union-closed family has an element in
at least the fraction `m / |H₀|` of its members, then `Ext m |H₀|` holds. -/
theorem ext_of_attained (hH : ∀ A ∈ H₀, ∀ B ∈ H₀, A ∪ B ∈ H₀) (h0 : ∅ ∈ H₀) {m : ℕ}
    (hm : 0 < m) (hmax : ∀ y, (H₀.filter (fun A => y ∈ A)).card ≤ m)
    (hfunc : ∀ (β : Type) [DecidableEq β] (F : Finset (Finset β)), FranklA.UnionClosed F →
      (∃ A ∈ F, A.Nonempty) → ∃ x, m * F.card ≤ H₀.card * (F.filter (fun A => x ∈ A)).card) :
    Ext m H₀.card := by
  intro α _ K hK hne g hmono hzero
  classical
  obtain ⟨A₁, hA₁, a, ha⟩ := hne
  have hne' : ∃ T ∈ hExt H₀ g K, T.Nonempty := by
    refine ⟨A₁.disjSum (lift (fun _ : Fin (g A₁) => ∅)), ?_, ⟨Sum.inl a, by simpa using ha⟩⟩
    rw [mem_hExt]
    exact ⟨A₁, hA₁, _, Fintype.mem_piFinset.2 fun _ => h0, rfl⟩
  obtain ⟨x, hx⟩ := hfunc _ (hExt H₀ g K) (unionClosed_hExt hK hH h0 hmono) hne'
  have hcard : (hExt H₀ g K).card = ∑ A ∈ K, H₀.card ^ g A := by
    have h := card_filter_hExt (H₀ := H₀) (g := g) K (fun _ => True)
    simp only [filter_true_of_mem (fun _ _ => trivial)] at h
    rw [h]
    exact sum_congr rfl fun A _ => card_piFinset_const (H₀ := H₀) (g A)
  rw [hcard, card_filter_hExt] at hx
  rcases x with e | ⟨j, y⟩
  · refine ⟨e, ?_⟩
    have hEq : ∑ A ∈ K, ((Fintype.piFinset (fun _ : Fin (g A) => H₀)).filter
        (fun S => (Sum.inl e : α ⊕ (ℕ × γ)) ∈ A.disjSum (lift S))).card =
        ∑ A ∈ K.filter (fun A => e ∈ A), H₀.card ^ g A := by
      rw [sum_filter]
      refine sum_congr rfl fun A _ => ?_
      by_cases h : e ∈ A
      · simp only [inl_mem_disjSum, h, ↓reduceIte, filter_true_of_mem (fun _ _ => trivial)]
        exact card_piFinset_const (H₀ := H₀) (g A)
      · simp [h]
    rw [hEq] at hx
    exact hx
  · exfalso
    obtain ⟨A₀, hA₀, hg₀⟩ := hzero
    have hterm : ∀ A ∈ K, H₀.card * ((Fintype.piFinset (fun _ : Fin (g A) => H₀)).filter
        (fun S => (Sum.inr (j, y) : α ⊕ (ℕ × γ)) ∈ A.disjSum (lift S))).card ≤
        m * H₀.card ^ g A := by
      intro A _
      by_cases hj : j < g A
      · have e1 : (Fintype.piFinset (fun _ : Fin (g A) => H₀)).filter
            (fun S => (Sum.inr (j, y) : α ⊕ (ℕ × γ)) ∈ A.disjSum (lift S)) =
            (Fintype.piFinset (fun _ : Fin (g A) => H₀)).filter (fun S => y ∈ S ⟨j, hj⟩) := by
          refine filter_congr fun S _ => ?_
          rw [inr_mem_disjSum, mem_lift]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hj, h⟩⟩
        rw [e1, mul_comm, card_piFinset_filter]
        exact Nat.mul_le_mul_right _ (hmax y)
      · have e1 : (Fintype.piFinset (fun _ : Fin (g A) => H₀)).filter
            (fun S => (Sum.inr (j, y) : α ⊕ (ℕ × γ)) ∈ A.disjSum (lift S)) = ∅ := by
          refine filter_eq_empty_iff.2 fun S _ => ?_
          rw [inr_mem_disjSum, mem_lift]
          exact fun ⟨h, _⟩ => hj h
        rw [e1, card_empty, mul_zero]
        exact Nat.zero_le _
    have hlt : ∑ A ∈ K, H₀.card * ((Fintype.piFinset (fun _ : Fin (g A) => H₀)).filter
        (fun S => (Sum.inr (j, y) : α ⊕ (ℕ × γ)) ∈ A.disjSum (lift S))).card <
        ∑ A ∈ K, m * H₀.card ^ g A := by
      refine sum_lt_sum hterm ⟨A₀, hA₀, ?_⟩
      have e1 : (Fintype.piFinset (fun _ : Fin (g A₀) => H₀)).filter
          (fun S => (Sum.inr (j, y) : α ⊕ (ℕ × γ)) ∈ A₀.disjSum (lift S)) = ∅ := by
        refine filter_eq_empty_iff.2 fun S _ => ?_
        rw [inr_mem_disjSum, mem_lift]
        exact fun ⟨h, _⟩ => by omega
      rw [e1, card_empty, mul_zero, hg₀, pow_zero, mul_one]
      exact hm
    rw [← mul_sum, ← mul_sum] at hlt
    omega

end Gadget

end FranklOpt

namespace FranklOpt

open FranklA (UnionClosed tupleSet toTuple mem_tupleSet tupleSet_injective tupleSet_union
  tupleSet_subset toTuple_tupleSet)

variable {α : Type} [DecidableEq α]

/-- **Symmetric power from `Ext`** (`FranklA.symmetric_power` with the cube extension replaced by
the hypothesis `Ext m b`). -/
theorem symmetric_power {m b : ℕ} (hE : Ext m b) (F : Finset (Finset α)) (hUC : UnionClosed F)
    (hne : ∃ A ∈ F, A.Nonempty) (k : ℕ) (G : (Fin (k + 1) → Finset α) → ℕ)
    (hmono : ∀ A ∈ Fintype.piFinset (fun _ : Fin (k + 1) => F),
      ∀ B ∈ Fintype.piFinset (fun _ : Fin (k + 1) => F), (∀ i, A i ⊆ B i) → G A ≤ G B)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (k + 1))) (A : Fin (k + 1) → Finset α), G (A ∘ σ) = G A)
    (hzero : ∃ A ∈ Fintype.piFinset (fun _ : Fin (k + 1) => F), G A = 0) :
    ∃ x : α, m * ∑ A ∈ Fintype.piFinset (fun _ : Fin (k + 1) => F), b ^ G A ≤
      b * ∑ A ∈ (Fintype.piFinset (fun _ : Fin (k + 1) => F)).filter (fun A => x ∈ A 0),
        b ^ G A := by
  classical
  set P := Fintype.piFinset (fun _ : Fin (k + 1) => F) with hP
  have hUCK : UnionClosed (P.image tupleSet) := by
    intro T hT T' hT'
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hT
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hT'
    rw [tupleSet_union]
    refine mem_image.2 ⟨_, ?_, rfl⟩
    rw [hP, Fintype.mem_piFinset] at hA hB ⊢
    exact fun i => hUC _ (hA i) _ (hB i)
  have hneK : ∃ T ∈ P.image tupleSet, T.Nonempty := by
    obtain ⟨A₁, hA₁, a, ha⟩ := hne
    refine ⟨tupleSet (fun _ => A₁), mem_image.2 ⟨_, ?_, rfl⟩, ⟨⟨0, a⟩, mem_tupleSet.2 ha⟩⟩
    rw [hP, Fintype.mem_piFinset]
    exact fun _ => hA₁
  have hmonoK : ∀ T ∈ P.image tupleSet, ∀ T' ∈ P.image tupleSet, T ⊆ T' →
      G (toTuple T) ≤ G (toTuple T') := by
    intro T hT T' hT' hsub
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hT
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hT'
    rw [toTuple_tupleSet, toTuple_tupleSet]
    exact hmono A hA B hB (tupleSet_subset.1 hsub)
  have hzeroK : ∃ T ∈ P.image tupleSet, G (toTuple T) = 0 := by
    obtain ⟨A, hA, h0⟩ := hzero
    exact ⟨tupleSet A, mem_image.2 ⟨A, hA, rfl⟩, by rw [toTuple_tupleSet]; exact h0⟩
  obtain ⟨⟨c, x⟩, hx⟩ := hE _ (P.image tupleSet) hUCK hneK
    (fun T => G (toTuple T)) hmonoK hzeroK
  refine ⟨x, ?_⟩
  rw [filter_image, sum_image (fun A _ B _ h => tupleSet_injective h),
    sum_image (fun A _ B _ h => tupleSet_injective h)] at hx
  simp only [toTuple_tupleSet, mem_tupleSet] at hx
  have hswap : ∑ A ∈ P.filter (fun A => x ∈ A c), b ^ G A =
      ∑ A ∈ P.filter (fun A => x ∈ A 0), b ^ G A := by
    refine sum_nbij' (fun A => A ∘ Equiv.swap 0 c) (fun A => A ∘ Equiv.swap 0 c) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      rw [mem_filter, hP, Fintype.mem_piFinset] at hA ⊢
      exact ⟨fun i => hA.1 _, by simpa using hA.2⟩
    · intro A hA
      rw [mem_filter, hP, Fintype.mem_piFinset] at hA ⊢
      exact ⟨fun i => hA.1 _, by simpa using hA.2⟩
    · intro A _
      funext i
      simp
    · intro A _
      funext i
      simp
    · intro A _
      rw [hsymm]
  rw [hswap] at hx
  exact hx

/-- The positive case: all members have positive weight. -/
theorem weighted_pos {m b : ℕ} [Fact (1 < b)] (hm : 0 < m) (hE : Ext m b)
    (F : Finset (Finset α)) (hUC : UnionClosed F)
    (ω : Finset α → ℕ) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B)
    (hpos : ∀ A ∈ F, 0 < ω A) (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, m * ∑ A ∈ F, ω A ≤ b * ∑ A ∈ F.filter (fun A => x ∈ A), ω A := by
  classical
  by_contra hcon
  push Not at hcon
  have hFne : F.Nonempty := let ⟨A, hA, _⟩ := hne; ⟨A, hA⟩
  have htop : F.sup' hFne id ∈ F := by
    have := Finset.sup'_mem (↑F : Set (Finset α))
      (fun x hx y hy => by exact_mod_cast hUC x (by exact_mod_cast hx) y (by exact_mod_cast hy))
      F hFne id (fun i hi => by exact_mod_cast hi)
    exact_mod_cast this
  have hsub : ∀ B ∈ F, B ⊆ F.sup' hFne id := fun B hB => Finset.le_sup' id hB
  generalize F.sup' hFne id = top at htop hsub
  obtain ⟨B₀, hB₀, hmin⟩ := Finset.exists_min_image F ω hFne
  have hwpos : 0 < ω B₀ := hpos B₀ hB₀
  have hb0 : (0 : ℚ) < b := by exact_mod_cast (zero_lt_one.trans (Fact.out : 1 < b))
  by_cases hconst : ω top = ω B₀
  · have hall : ∀ B ∈ F, ω B = ω B₀ := fun B hB =>
      le_antisymm ((hmono B hB top htop (hsub B hB)).trans hconst.le) (hmin B hB)
    obtain ⟨x, hx⟩ := hE α F hUC hne (fun _ => 0) (fun _ _ _ _ _ => le_rfl) ⟨B₀, hB₀, rfl⟩
    simp only [pow_zero, sum_const, smul_eq_mul, mul_one] at hx
    have h1 : ∑ A ∈ F, ω A = F.card * ω B₀ := by
      rw [sum_congr rfl hall, sum_const, smul_eq_mul]
    have h2 : ∑ A ∈ F.filter (fun A => x ∈ A), ω A =
        (F.filter (fun A => x ∈ A)).card * ω B₀ := by
      rw [sum_congr rfl (fun B hB => hall B (mem_filter.1 hB).1), sum_const, smul_eq_mul]
    have := hcon x
    rw [h1, h2] at this
    have h3 : m * F.card * ω B₀ ≤ b * (F.filter (fun A => x ∈ A)).card * ω B₀ :=
      Nat.mul_le_mul_right _ hx
    rw [mul_assoc, mul_assoc] at h3
    exact absurd h3 (not_le.2 this)
  · have hlt : ω B₀ < ω top := lt_of_le_of_ne (hmin top htop) (Ne.symm hconst)
    have hB₀top : B₀ ≠ top := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hSpos : (1 : ℚ) ≤ ((m * ∑ A ∈ F, ω A : ℕ) : ℚ) := by
      have : 1 ≤ ∑ A ∈ F, ω A :=
        (hpos B₀ hB₀).trans_le (single_le_sum (fun _ _ => Nat.zero_le _) hB₀)
      have : 1 ≤ m * ∑ A ∈ F, ω A := Nat.one_le_iff_ne_zero.2 (by positivity)
      exact_mod_cast this
    generalize hSdef : ((m * ∑ A ∈ F, ω A : ℕ) : ℚ) = s at hSpos
    have hs0 : (0 : ℚ) < s := by linarith
    have hρ1 : (1 : ℚ) < 1 + 1 / (2 * s) := by
      have : (0 : ℚ) < 1 / (2 * s) := by positivity
      linarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * (b : ℚ) ^ 2) hρ1
    have hq : 0 < 2 ^ (n + 1) := by positivity
    have hK : 2 * (b : ℚ) ^ 2 ≤ (1 + 1 / (2 * s)) ^ (2 ^ (n + 1)) := by
      have hle : n ≤ 2 ^ (n + 1) :=
        (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
      exact hn.le.trans (pow_le_pow_right₀ hρ1.le hle)
    generalize hqdef : 2 ^ (n + 1) = q at hq hK
    have hw : ∀ B ∈ F, ω B₀ ≤ ω B := hmin
    have haD : ∀ B ∈ F, aExp b ω (ω B₀) q top B ≤ aExp b ω (ω B₀) q top top := fun B hB =>
      aExp_mono (hmono B hB top htop (hsub B hB)) (fun _ => rfl)
    have hD : ∀ B ∈ F, aExp b ω (ω B₀) q top B ≤ aExp b ω (ω B₀) q top top * q := fun B hB =>
      (haD B hB).trans (Nat.le_mul_of_pos_right _ hq)
    have ha₀ : aExp b ω (ω B₀) q top B₀ = 0 := aExp_eq_zero hwpos rfl hB₀top
    have hcop : Nat.Coprime (aExp b ω (ω B₀) q top top) q := by
      rw [← hqdef]
      exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 aExp_top_odd)
    have hamono : ∀ B ∈ F, ∀ B' ∈ F, B ⊆ B' →
        aExp b ω (ω B₀) q top B ≤ aExp b ω (ω B₀) q top B' := fun B hB B' hB' h =>
      aExp_mono (hmono B hB B' hB' h) (fun hBt => Finset.Subset.antisymm (hsub B' hB') (hBt ▸ h))
    generalize hadef : aExp b ω (ω B₀) q top = a at haD hD ha₀ hcop hamono
    have hR1 : ∀ B ∈ F, b ^ a B * ω B₀ ^ q ≤ b * ω B ^ q := fun B hB => by
      rw [← hadef]; exact aExp_R1 hwpos (hw B hB)
    have hR2 : ∀ B ∈ F, ω B ^ q ≤ b ^ (a B + 1) * ω B₀ ^ q := fun B hB => by
      rw [← hadef]; exact aExp_R2 hwpos (hw B hB)
    have hε : (0 : ℚ) < 1 / 2 ^ (q * a top) := by positivity
    obtain ⟨k, lo, hi, hbd, hlo, hlohi, hhi⟩ :=
      exists_tight_bound (S := F) (a := a) (b := b) hq hFne hD hB₀ ha₀ htop hcop hε
    have hpair : ∀ B ∈ F, ∀ B' ∈ F,
        (T F a q b k (a B) : ℚ) * (ω B' : ℚ) ≤
          (1 + 1 / (2 * s)) * ((T F a q b k (a B') : ℚ) * (ω B : ℚ)) := by
      intro B hB B' hB'
      have h := pair_bound hq hFne hbd hlo hlohi hε.le hhi (FranklA.one_add_inv_pow_le_two _)
        hR1 hR2 haD hB hB'
      exact pair_bound_root hq (by positivity) (by positivity) (by linarith) hK h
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
    obtain ⟨x, hx⟩ := symmetric_power hE F hUC hne k (fun A => (∑ i, a (A i)) / q)
      hmonoG hsymm hzero
    rw [sum_tuples_all F a q b k, sum_tuples_filter F a q b k (fun B => x ∈ B)] at hx
    have hxQ : (m : ℚ) * ∑ B ∈ F, (T F a q b k (a B) : ℚ) ≤
        b * ∑ B ∈ F.filter (fun B => x ∈ B), (T F a q b k (a B) : ℚ) := by
      exact_mod_cast hx
    have htr := weights_transfer F (F.filter (fun B => x ∈ B)) hFne (fun B => (ω B : ℚ))
      (fun B => (T F a q b k (a B) : ℚ)) (fun B _ => by positivity)
      (fun B _ => by exact_mod_cast T_pos hFne k (a B)) (filter_subset _ _) (by linarith)
      (by positivity) hb0.le hpair hxQ
    have hc := hcon x
    have hcQ : (b : ℚ) * ∑ B ∈ F.filter (fun B => x ∈ B), (ω B : ℚ) ≤ s - 1 := by
      have : b * ∑ B ∈ F.filter (fun B => x ∈ B), ω B + 1 ≤ m * ∑ A ∈ F, ω A := hc
      rw [← hSdef]
      have h' : ((b * ∑ B ∈ F.filter (fun B => x ∈ B), ω B + 1 : ℕ) : ℚ) ≤
          ((m * ∑ A ∈ F, ω A : ℕ) : ℚ) := by exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have hsQ : (m : ℚ) * ∑ B ∈ F, (ω B : ℚ) = s := by
      rw [← hSdef]
      push_cast
      rfl
    rw [hsQ] at htr
    have hfin : s ≤ (1 + 1 / (2 * s)) ^ 2 * (s - 1) :=
      htr.trans (mul_le_mul_of_nonneg_left hcQ (by positivity))
    exact absurd hfin (not_le.2 (FranklA.rho_sq_lt s hSpos))

/-- `Ext m b` gives the weighted statement with constant `m / b` for natural-number weights. -/
theorem weighted_nat {m b : ℕ} [Fact (1 < b)] (hm : 0 < m) (hE : Ext m b)
    (F : Finset (Finset α)) (hUC : UnionClosed F)
    (ω : Finset α → ℕ) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B)
    (hpos : ∃ A ∈ F, A.Nonempty ∧ 0 < ω A) :
    ∃ x : α, m * ∑ A ∈ F, ω A ≤ b * ∑ A ∈ F.filter (fun A => x ∈ A), ω A := by
  classical
  have hUC' : UnionClosed (F.filter (fun A => 0 < ω A)) := by
    intro A hA B hB
    rw [mem_filter] at hA hB ⊢
    have hAB := hUC A hA.1 B hB.1
    exact ⟨hAB, hA.2.trans_le (hmono A hA.1 _ hAB subset_union_left)⟩
  obtain ⟨A₁, hA₁, hA₁ne, hA₁pos⟩ := hpos
  obtain ⟨x, hx⟩ := weighted_pos hm hE (F.filter (fun A => 0 < ω A)) hUC' ω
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

end FranklOpt

namespace FranklOpt

open FranklA (UnionClosed)

/-- Frankl's conjecture with constant `c`: every union-closed family with a nonempty member has
an element in at least the fraction `c` of its members. -/
def FUNC (c : ℝ) : Prop :=
  ∀ (β : Type) [DecidableEq β] (F : Finset (Finset β)), UnionClosed F →
    (∃ A ∈ F, A.Nonempty) → ∃ x : β, c * F.card ≤ (F.filter (fun A => x ∈ A)).card

/-- The monotone-weighted form with constant `c` and real weights. -/
def WR (c : ℝ) : Prop :=
  ∀ (β : Type) [DecidableEq β] (F : Finset (Finset β)) (ω : Finset β → ℝ),
    UnionClosed F → (∀ A ∈ F, 0 ≤ ω A) → (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) →
      (∃ A ∈ F, A.Nonempty ∧ 0 < ω A) →
        ∃ x : β, c * ∑ A ∈ F, ω A ≤ ∑ A ∈ F.filter (fun A => x ∈ A), ω A

/-- The weighted form contains the unweighted one (`ω ≡ 1`). -/
theorem func_of_wr {c : ℝ} (h : WR c) : FUNC c := by
  intro β _ F hUC ⟨A, hA, hAne⟩
  obtain ⟨x, hx⟩ := h β F (fun _ => 1) hUC (fun _ _ => zero_le_one) (fun _ _ _ _ _ => le_rfl)
    ⟨A, hA, hAne, zero_lt_one⟩
  exact ⟨x, by simpa using hx⟩

/-- **Theorem B** (notes/ADDENDA.md §2).  Suppose every union-closed family with a nonempty member
has an element of frequency at least `c` (`FUNC c`), and some union-closed family `H₀` with a
nonempty member has every element of frequency at most `c`, so that `c` is the optimal constant
`c*` and `H₀` attains it.  Then the monotone-weighted statement holds with the same constant. -/
theorem theorem_B (c : ℝ) (hF : FUNC c) {γ : Type} [DecidableEq γ] (H₀ : Finset (Finset γ))
    (hUC : UnionClosed H₀) (hne : ∃ A ∈ H₀, A.Nonempty)
    (hatt : ∀ y : γ, ((H₀.filter (fun A => y ∈ A)).card : ℝ) ≤ c * H₀.card) : WR c := by
  classical
  intro β _ F ω hUCF hω hmono hpos
  by_cases hc : c ≤ 0
  · obtain ⟨A₁, hA₁, ⟨x, hx⟩, _⟩ := hpos
    refine ⟨x, le_trans ?_ (sum_nonneg fun A hA => hω A (mem_filter.1 hA).1)⟩
    exact mul_nonpos_of_nonpos_of_nonneg hc (sum_nonneg hω)
  push Not at hc
  -- `∅ ∈ H₀`
  have h0 : ∅ ∈ H₀ := by
    by_contra h0
    have hUC1 : UnionClosed (insert ∅ H₀) := by
      intro A hA B hB
      rw [mem_insert] at hA hB ⊢
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · left; exact empty_union _
      · right; rw [empty_union]; exact hB
      · right; rw [union_empty]; exact hA
      · right; exact hUC A hA B hB
    obtain ⟨A, hA, hAne⟩ := hne
    obtain ⟨x, hx⟩ := hF γ (insert ∅ H₀) hUC1 ⟨A, mem_insert_of_mem hA, hAne⟩
    rw [card_insert_of_notMem h0, filter_insert] at hx
    simp only [notMem_empty, ↓reduceIte] at hx
    have := hatt x
    push_cast at hx
    linarith
  -- `c |H₀|` is an integer `m`
  obtain ⟨x₀, hx₀⟩ := hF γ H₀ hUC hne
  set m := (H₀.filter (fun A => x₀ ∈ A)).card with hmdef
  set b := H₀.card with hbdef
  have hcb : c * b = m := le_antisymm hx₀ (hatt x₀)
  have hb1 : 1 < b := by
    obtain ⟨A, hA, hAne⟩ := hne
    exact one_lt_card.2 ⟨∅, h0, A, hA, fun h => hAne.ne_empty h.symm⟩
  have : Fact (1 < b) := ⟨hb1⟩
  have hbR : (0 : ℝ) < b := by exact_mod_cast (zero_lt_one.trans hb1)
  have hm : 0 < m := by
    have : (0 : ℝ) < m := by rw [← hcb]; positivity
    exact_mod_cast this
  have hmax : ∀ y, (H₀.filter (fun A => y ∈ A)).card ≤ m := by
    intro y
    have h := hatt y
    rw [hcb] at h
    exact_mod_cast h
  have hfunc : ∀ (β : Type) [DecidableEq β] (F : Finset (Finset β)), UnionClosed F →
      (∃ A ∈ F, A.Nonempty) → ∃ x, m * F.card ≤ b * (F.filter (fun A => x ∈ A)).card := by
    intro β _ F hUC' hne'
    obtain ⟨x, hx⟩ := hF β F hUC' hne'
    refine ⟨x, ?_⟩
    have : (m : ℝ) * F.card ≤ b * (F.filter (fun A => x ∈ A)).card := by
      rw [← hcb, mul_comm c, mul_assoc]
      exact mul_le_mul_of_nonneg_left hx hbR.le
    exact_mod_cast this
  have hE : Ext m b := ext_of_attained hUC h0 hm hmax hfunc
  obtain ⟨x, hx⟩ := FranklA.real_of_nat (m : ℝ) (b : ℝ) F (fun ω' hmono' hpos' => by
      obtain ⟨x, hx⟩ := weighted_nat hm hE F hUCF ω' hmono' hpos'
      exact ⟨x, by exact_mod_cast hx⟩) ω hω hmono hpos
  refine ⟨x, ?_⟩
  have : (b : ℝ) * (c * ∑ A ∈ F, ω A) ≤ b * ∑ A ∈ F.filter (fun A => x ∈ A), ω A := by
    rw [← mul_assoc, mul_comm (b : ℝ) c, hcb]
    exact hx
  exact le_of_mul_le_mul_left this hbR

/-- Under the attainment hypothesis of Theorem B, the weighted and the unweighted statement hold
for exactly the same constants `c' ≤ c`, and `c` is the optimal constant of both. -/
theorem theorem_B_optimal (c : ℝ) (hF : FUNC c) {γ : Type} [DecidableEq γ]
    (H₀ : Finset (Finset γ)) (hUC : UnionClosed H₀) (hne : ∃ A ∈ H₀, A.Nonempty)
    (hatt : ∀ y : γ, ((H₀.filter (fun A => y ∈ A)).card : ℝ) ≤ c * H₀.card) :
    WR c ∧ ∀ c' : ℝ, WR c' → c' ≤ c := by
  refine ⟨theorem_B c hF H₀ hUC hne hatt, fun c' hc' => ?_⟩
  obtain ⟨x, hx⟩ := func_of_wr hc' γ H₀ hUC hne
  have hb : (0 : ℝ) < H₀.card := by
    obtain ⟨A, hA, _⟩ := hne
    exact_mod_cast card_pos.2 ⟨A, hA⟩
  have := (hx.trans (hatt x))
  exact le_of_mul_le_mul_right this hb

end FranklOpt
