/-
Mixing lemma for the approximation step (Lemma 3 of THEOREM-A.md), in a purely rational form.

`T k c` is the total weight `∑ 2 ^ ((c + a B₁ + ⋯ + a B_k) / q)` over `k`-tuples of indices.
We show that the ratios `T k (c+1) / T k c` become asymptotically independent of `c`
(a Doeblin-type contraction), with no limits and no real numbers.
-/
import FranklA
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Finset

namespace FranklA

section Mixing

variable {ι : Type} (S : Finset ι) (a : ι → ℕ) (q : ℕ)

/-- Total weight of `k`-step paths started at offset `c`. -/
def T : ℕ → ℕ → ℕ
  | 0, c => 2 ^ (c / q)
  | k + 1, c => ∑ B ∈ S, T k (c + a B)

theorem T_zero (c : ℕ) : T S a q 0 c = 2 ^ (c / q) := rfl

theorem T_succ (k c : ℕ) : T S a q (k + 1) c = ∑ B ∈ S, T S a q k (c + a B) := rfl

variable {S a q}

theorem T_pos (hS : S.Nonempty) (k c : ℕ) : 0 < T S a q k c := by
  induction k generalizing c with
  | zero => rw [T_zero]; positivity
  | succ k ih =>
    rw [T_succ]
    exact sum_pos (fun B _ => ih _) hS

theorem T_add_q (hq : 0 < q) (k c : ℕ) : T S a q k (c + q) = 2 * T S a q k c := by
  induction k generalizing c with
  | zero => rw [T_zero, T_zero, Nat.add_div_right c hq, pow_succ, mul_comm]
  | succ k ih =>
    simp only [T_succ]
    rw [mul_sum]
    refine sum_congr rfl fun B _ => ?_
    rw [add_right_comm, ih]

theorem T_le_succ_arg (k c : ℕ) : T S a q k c ≤ T S a q k (c + 1) := by
  induction k generalizing c with
  | zero =>
    rw [T_zero, T_zero]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right (Nat.le_succ c))
  | succ k ih =>
    simp only [T_succ]
    refine sum_le_sum fun B _ => ?_
    rw [add_right_comm]
    exact ih _

theorem T_mono (k : ℕ) {c c' : ℕ} (h : c ≤ c') : T S a q k c ≤ T S a q k c' :=
  monotone_nat_of_le_succ (fun c => T_le_succ_arg (S := S) (a := a) (q := q) k c) h

theorem T_add_mul_q (hq : 0 < q) (k c D : ℕ) :
    T S a q k (c + D * q) = 2 ^ D * T S a q k c := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Nat.succ_mul, ← add_assoc, T_add_q hq, ih, pow_succ]
    ring

theorem T_succ_le (hq : 0 < q) {D : ℕ} (hD : ∀ B ∈ S, a B ≤ D * q) (k c : ℕ) :
    T S a q (k + 1) c ≤ S.card * 2 ^ D * T S a q k c := by
  rw [T_succ]
  calc ∑ B ∈ S, T S a q k (c + a B) ≤ ∑ _B ∈ S, 2 ^ D * T S a q k c := by
        refine sum_le_sum fun B hB => ?_
        rw [← T_add_mul_q hq]
        exact T_mono k (Nat.add_le_add_left (hD B hB) c)
    _ = S.card * 2 ^ D * T S a q k c := by
        rw [sum_const, smul_eq_mul]
        ring

variable (S a q) in
/-- Two-sided bound on the ratios `T k (c+1) / T k c`, uniformly in `c`. -/
def Bound (k : ℕ) (lo hi : ℚ) : Prop :=
  ∀ c, lo * (T S a q k c : ℚ) ≤ T S a q k (c + 1) ∧ (T S a q k (c + 1) : ℚ) ≤ hi * T S a q k c

theorem bound_zero (hq : 0 < q) : Bound S a q 0 1 2 := by
  intro c
  have h1 : T S a q 0 c ≤ T S a q 0 (c + 1) := T_le_succ_arg 0 c
  have h2 : T S a q 0 (c + 1) ≤ 2 * T S a q 0 c := by
    rw [← T_add_q hq]
    exact T_mono 0 (Nat.add_le_add_left hq c)
  constructor
  · rw [one_mul]
    exact_mod_cast h1
  · exact_mod_cast h2

theorem bound_succ {k : ℕ} {lo hi : ℚ} (h : Bound S a q k lo hi) :
    Bound S a q (k + 1) lo hi := by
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

theorem bound_add {k : ℕ} {lo hi : ℚ} (h : Bound S a q k lo hi) (i : ℕ) :
    Bound S a q (k + i) lo hi := by
  induction i with
  | zero => exact h
  | succ i ih => exact bound_succ ih

/-- The ratio inequality at `c` only depends on `c` modulo `q`. -/
theorem ratio_shift (hq : 0 < q) (k : ℕ) (m : ℚ) (c : ℕ) :
    m * (T S a q k (c + q) : ℚ) ≤ T S a q k (c + q + 1) ↔
      m * (T S a q k c : ℚ) ≤ T S a q k (c + 1) := by
  rw [add_right_comm c q 1, T_add_q hq, T_add_q hq]
  push_cast
  have e : m * (2 * (T S a q k c : ℚ)) = 2 * (m * (T S a q k c : ℚ)) := by ring
  rw [e]
  constructor <;> intro h <;> linarith

theorem ratio_shift_mul (hq : 0 < q) (k : ℕ) (m : ℚ) (r n : ℕ) :
    m * (T S a q k (r + n * q) : ℚ) ≤ T S a q k (r + n * q + 1) ↔
      m * (T S a q k r : ℚ) ≤ T S a q k (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : r + (n + 1) * q = r + n * q + q := by ring
    rw [e, ratio_shift hq, ih]

theorem ratio_periodic (hq : 0 < q) (k : ℕ) (m : ℚ) {c cs : ℕ} (h : c % q = cs % q) :
    m * (T S a q k c : ℚ) ≤ T S a q k (c + 1) ↔
      m * (T S a q k cs : ℚ) ≤ T S a q k (cs + 1) := by
  have e1 : c = c % q + (c / q) * q := by
    have := Nat.mod_add_div c q
    rw [mul_comm] at this
    exact this.symm
  have e2 : cs = c % q + (cs / q) * q := by
    have := Nat.mod_add_div cs q
    rw [mul_comm, ← h] at this
    exact this.symm
  have i1 := ratio_shift_mul (S := S) (a := a) hq k m (c % q) (c / q)
  have i2 := ratio_shift_mul (S := S) (a := a) hq k m (c % q) (cs / q)
  rw [← e1] at i1
  rw [← e2] at i2
  exact i1.trans i2.symm

/-- One step of the dynamics spreads an improved lower bound, losing a factor `1/(|S|·2^D)`. -/
theorem step_improve (hq : 0 < q) (hS : S.Nonempty) {D : ℕ} (hD : ∀ B ∈ S, a B ≤ D * q)
    {K : ℕ} {lo hi e : ℚ} (hb : Bound S a q K lo hi) (he : 0 ≤ e) {Bs : ι} (hBs : Bs ∈ S)
    {c : ℕ}
    (h : (lo + e) * (T S a q K (c + a Bs) : ℚ) ≤ T S a q K (c + a Bs + 1)) :
    (lo + e * (1 / ((S.card : ℚ) * 2 ^ D))) * (T S a q (K + 1) c : ℚ) ≤
      T S a q (K + 1) (c + 1) := by
  have hden : (0 : ℚ) < (S.card : ℚ) * 2 ^ D := by
    have : (0 : ℚ) < S.card := by exact_mod_cast Finset.card_pos.2 hS
    positivity
  have f1 : (T S a q (K + 1) c : ℚ) ≤ (S.card : ℚ) * 2 ^ D * T S a q K c := by
    exact_mod_cast T_succ_le hq hD K c
  have f2 : (T S a q K c : ℚ) ≤ T S a q K (c + a Bs) := by
    exact_mod_cast T_mono K (Nat.le_add_right c (a Bs))
  have hsum : (T S a q (K + 1) (c + 1) : ℚ) - lo * T S a q (K + 1) c =
      ∑ B ∈ S, ((T S a q K (c + a B + 1) : ℚ) - lo * T S a q K (c + a B)) := by
    simp only [T_succ]
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun B _ => ?_
    rw [add_right_comm c 1 (a B)]
  have hterm : ∀ B ∈ S, 0 ≤ (T S a q K (c + a B + 1) : ℚ) - lo * T S a q K (c + a B) :=
    fun B _ => sub_nonneg.2 (hb _).1
  have hsingle := single_le_sum hterm hBs
  rw [add_mul] at h
  have h4 : e * (T S a q K c : ℚ) ≤ e * T S a q K (c + a Bs) :=
    mul_le_mul_of_nonneg_left f2 he
  have h5 : (T S a q (K + 1) c : ℚ) / ((S.card : ℚ) * 2 ^ D) ≤ T S a q K c := by
    rw [div_le_iff₀ hden]
    linarith
  have h6 : e * ((T S a q (K + 1) c : ℚ) / ((S.card : ℚ) * 2 ^ D)) ≤ e * T S a q K c :=
    mul_le_mul_of_nonneg_left h5 he
  have e7 : (lo + e * (1 / ((S.card : ℚ) * 2 ^ D))) * (T S a q (K + 1) c : ℚ) =
      lo * T S a q (K + 1) c + e * ((T S a q (K + 1) c : ℚ) / ((S.card : ℚ) * 2 ^ D)) := by
    ring
  rw [e7]
  linarith

/-- An improved lower bound at one residue class spreads to the classes reachable in `i` steps. -/
theorem improve (hq : 0 < q) (hS : S.Nonempty) {D : ℕ} (hD : ∀ B ∈ S, a B ≤ D * q)
    {B₀ B₁ : ι} (hB₀ : B₀ ∈ S) (ha₀ : a B₀ = 0) (hB₁ : B₁ ∈ S)
    {k : ℕ} {lo hi mid : ℚ} (hb : Bound S a q k lo hi) (hmid : lo ≤ mid) {cs : ℕ}
    (hcs : mid * (T S a q k cs : ℚ) ≤ T S a q k (cs + 1)) :
    ∀ i j c, j ≤ i → (c + j * a B₁) % q = cs % q →
      (lo + (mid - lo) * (1 / ((S.card : ℚ) * 2 ^ D)) ^ i) * (T S a q (k + i) c : ℚ) ≤
        T S a q (k + i) (c + 1) := by
  intro i
  induction i with
  | zero =>
    intro j c hj hc
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    simp only [zero_mul, add_zero] at hc
    have e : lo + (mid - lo) * (1 / ((S.card : ℚ) * 2 ^ D)) ^ 0 = mid := by
      rw [pow_zero]; ring
    rw [e]
    exact (ratio_periodic hq k mid hc).2 hcs
  | succ i ih =>
    intro j c hj hc
    have hbi : Bound S a q (k + i) lo hi := bound_add hb i
    have hδ : (0 : ℚ) ≤ 1 / ((S.card : ℚ) * 2 ^ D) := by positivity
    have he : 0 ≤ (mid - lo) * (1 / ((S.card : ℚ) * 2 ^ D)) ^ i :=
      mul_nonneg (sub_nonneg.2 hmid) (pow_nonneg hδ _)
    rcases Nat.lt_or_ge j (i + 1) with hlt | hge
    · have h := ih j c (Nat.lt_succ_iff.1 hlt) hc
      have h' : (lo + (mid - lo) * (1 / ((S.card : ℚ) * 2 ^ D)) ^ i) *
          (T S a q (k + i) (c + a B₀) : ℚ) ≤ T S a q (k + i) (c + a B₀ + 1) := by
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

variable {ι : Type} {S : Finset ι} {a : ι → ℕ} {q : ℕ}

theorem delta_bounds (hS : S.Nonempty) (D : ℕ) :
    0 < 1 / ((S.card : ℚ) * 2 ^ D) ∧ 1 / ((S.card : ℚ) * 2 ^ D) ≤ 1 := by
  have hcard : (1 : ℚ) ≤ S.card := by exact_mod_cast Finset.card_pos.2 hS
  have hpow : (1 : ℚ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  have hden : (1 : ℚ) ≤ (S.card : ℚ) * 2 ^ D := by nlinarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by linarith)]
  exact hden

/-- One block of `q` steps shrinks the width of the ratio window by a fixed factor. -/
theorem contract (hq : 0 < q) (hS : S.Nonempty) {D : ℕ} (hD : ∀ B ∈ S, a B ≤ D * q)
    {B₀ B₁ : ι} (hB₀ : B₀ ∈ S) (ha₀ : a B₀ = 0) (hB₁ : B₁ ∈ S) (hcop : Nat.Coprime (a B₁) q)
    {k : ℕ} {lo hi : ℚ} (hb : Bound S a q k lo hi) (hlohi : lo ≤ hi) :
    ∃ lo' hi' : ℚ, Bound S a q (k + q) lo' hi' ∧ lo ≤ lo' ∧ lo' ≤ hi' ∧ hi' ≤ hi ∧
      hi' - lo' ≤ (1 - (1 / ((S.card : ℚ) * 2 ^ D)) ^ q / 2) * (hi - lo) := by
  obtain ⟨hδpos, hδ1⟩ := delta_bounds hS D
  have hδq0 : 0 ≤ (1 / ((S.card : ℚ) * 2 ^ D)) ^ q := pow_nonneg hδpos.le q
  have hδq1 : (1 / ((S.card : ℚ) * 2 ^ D)) ^ q ≤ 1 := pow_le_one₀ hδpos.le hδ1
  by_cases h : ∃ cs, (lo + hi) / 2 * (T S a q k cs : ℚ) ≤ T S a q k (cs + 1)
  · obtain ⟨cs, hcs⟩ := h
    have hmid : lo ≤ (lo + hi) / 2 := by linarith
    refine ⟨lo + ((lo + hi) / 2 - lo) * (1 / ((S.card : ℚ) * 2 ^ D)) ^ q, hi, ?_, ?_, ?_, le_rfl, ?_⟩
    · intro c
      obtain ⟨j, hj, hjc⟩ := exists_steps hq hcop c cs
      exact ⟨improve hq hS hD hB₀ ha₀ hB₁ hb hmid hcs q j c hj.le hjc, (bound_add hb q c).2⟩
    · nlinarith
    · nlinarith
    · have e : hi - (lo + ((lo + hi) / 2 - lo) * (1 / ((S.card : ℚ) * 2 ^ D)) ^ q) =
          (1 - (1 / ((S.card : ℚ) * 2 ^ D)) ^ q / 2) * (hi - lo) := by ring
      rw [e]
  · push_neg at h
    refine ⟨lo, (lo + hi) / 2, ?_, le_rfl, by linarith, by linarith, ?_⟩
    · have hb' : Bound S a q k lo ((lo + hi) / 2) := fun c => ⟨(hb c).1, (h c).le⟩
      exact bound_add hb' q
    · nlinarith

theorem exists_bound_pow (hq : 0 < q) (hS : S.Nonempty) {D : ℕ} (hD : ∀ B ∈ S, a B ≤ D * q)
    {B₀ B₁ : ι} (hB₀ : B₀ ∈ S) (ha₀ : a B₀ = 0) (hB₁ : B₁ ∈ S) (hcop : Nat.Coprime (a B₁) q)
    (m : ℕ) :
    ∃ lo hi : ℚ, Bound S a q (m * q) lo hi ∧ 1 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 2 ∧
      hi - lo ≤ (1 - (1 / ((S.card : ℚ) * 2 ^ D)) ^ q / 2) ^ m := by
  obtain ⟨hδpos, hδ1⟩ := delta_bounds hS D
  have hδq1 : (1 / ((S.card : ℚ) * 2 ^ D)) ^ q ≤ 1 := pow_le_one₀ hδpos.le hδ1
  have hθ0 : (0 : ℚ) ≤ 1 - (1 / ((S.card : ℚ) * 2 ^ D)) ^ q / 2 := by linarith
  induction m with
  | zero =>
    refine ⟨1, 2, ?_, le_rfl, by norm_num, le_rfl, by norm_num⟩
    rw [zero_mul]
    exact bound_zero hq
  | succ m ih =>
    obtain ⟨lo, hi, hb, h1, h2, h3, h4⟩ := ih
    obtain ⟨lo', hi', hb', g1, g2, g3, g4⟩ := contract hq hS hD hB₀ ha₀ hB₁ hcop hb h2
    refine ⟨lo', hi', ?_, by linarith, g2, by linarith, ?_⟩
    · have e : (m + 1) * q = m * q + q := by ring
      rw [e]
      exact hb'
    · rw [pow_succ, mul_comm]
      exact g4.trans (mul_le_mul_of_nonneg_left h4 hθ0)

/-- The ratio window can be made as narrow as desired. -/
theorem exists_tight_bound (hq : 0 < q) (hS : S.Nonempty) {D : ℕ} (hD : ∀ B ∈ S, a B ≤ D * q)
    {B₀ B₁ : ι} (hB₀ : B₀ ∈ S) (ha₀ : a B₀ = 0) (hB₁ : B₁ ∈ S) (hcop : Nat.Coprime (a B₁) q)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ (k : ℕ) (lo hi : ℚ), Bound S a q k lo hi ∧ 1 ≤ lo ∧ lo ≤ hi ∧ hi ≤ lo + ε := by
  obtain ⟨hδpos, hδ1⟩ := delta_bounds hS D
  have hδq0 : 0 < (1 / ((S.card : ℚ) * 2 ^ D)) ^ q := pow_pos hδpos q
  have hδq1 : (1 / ((S.card : ℚ) * 2 ^ D)) ^ q ≤ 1 := pow_le_one₀ hδpos.le hδ1
  have hθ0 : (0 : ℚ) ≤ 1 - (1 / ((S.card : ℚ) * 2 ^ D)) ^ q / 2 := by linarith
  have hθ1 : 1 - (1 / ((S.card : ℚ) * 2 ^ D)) ^ q / 2 < (1 : ℚ) := by linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hθ1
  obtain ⟨lo, hi, hb, h1, h2, _, h4⟩ := exists_bound_pow hq hS hD hB₀ ha₀ hB₁ hcop m
  exact ⟨m * q, lo, hi, hb, h1, h2, by linarith⟩

theorem bound_pow_upper {k : ℕ} {lo hi : ℚ} (hb : Bound S a q k lo hi) (hhi : 0 ≤ hi)
    (c j : ℕ) : (T S a q k (c + j) : ℚ) ≤ hi ^ j * T S a q k c := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := (hb (c + j)).2
    rw [← add_assoc, pow_succ]
    calc (T S a q k (c + j + 1) : ℚ) ≤ hi * T S a q k (c + j) := h1
      _ ≤ hi * (hi ^ j * T S a q k c) := mul_le_mul_of_nonneg_left ih hhi
      _ = hi ^ j * hi * T S a q k c := by ring

theorem bound_pow_lower {k : ℕ} {lo hi : ℚ} (hb : Bound S a q k lo hi) (hlo : 0 ≤ lo)
    (c j : ℕ) : lo ^ j * (T S a q k c : ℚ) ≤ T S a q k (c + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := (hb (c + j)).1
    rw [← add_assoc, pow_succ]
    calc lo ^ j * lo * (T S a q k c : ℚ) = lo * (lo ^ j * T S a q k c) := by ring
      _ ≤ lo * T S a q k (c + j) := mul_le_mul_of_nonneg_left ih hlo
      _ ≤ T S a q k (c + j + 1) := h1

theorem bound_period (hq : 0 < q) (hS : S.Nonempty) {k : ℕ} {lo hi : ℚ}
    (hb : Bound S a q k lo hi) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) : lo ^ q ≤ 2 ∧ 2 ≤ hi ^ q := by
  have hT : (0 : ℚ) < T S a q k 0 := by exact_mod_cast T_pos hS k 0
  have h1 := bound_pow_lower hb hlo 0 q
  have h2 := bound_pow_upper hb hhi 0 q
  have e : (T S a q k (0 + q) : ℚ) = 2 * T S a q k 0 := by exact_mod_cast T_add_q hq k 0
  rw [e] at h1 h2
  exact ⟨le_of_mul_le_mul_right h1 hT, le_of_mul_le_mul_right h2 hT⟩

end Contraction

end FranklA
