import Liu.Main
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The repair of Liu's Theorem 12, finitely supported case

This file formalizes Proposition `prop:repair` of `liu-psd-hypothesis/paper/liu-psd.tex` (Section 6.1).

Liu's Theorem 12 (arXiv:2306.08824v1) treats the optimization (43) over the couplings (45),
`P_{SR₂} = q P₁ ⊗ P₁ + q̄ P₀ ⊗ P₀`. With `Ψ(P) = ∫∫ h(s̄ t̄) dP dP` and
`Φ(P) = ∫∫ h(Π_{s,t}(0,0)) dP dP` (`Liu.Phi`), the objective is
`J(P₀,P₁) = β̄ Ψ(q̄P₀ + qP₁) + β (q̄ Φ(P₀) + q Φ(P₁)) - ∫ h d(q̄P₀ + qP₁)`.

The paper's proposition: for `f(x) = x x̄`, `c, β, q ∈ [0,1]` and a finite `A ⊂ [0,1]`, among pairs
`(P₀,P₁)` of probability measures supported on `A` with `E_{q̄P₀+qP₁}[S] ≤ c`, the infimum of `J` is
attained at a pair in which each of `P₀`, `P₁` has at most three atoms (weights chosen
independently).

A probability measure supported on the finite set `A` is `Σ_{a ∈ A} p(a) δ_a` with `p` a probability
vector on `A`; here it is the vector `p : A → ℝ`.

**The statement as printed is false when no pair is admissible** (for example `A = {1}`,
`c = 1/2`): then there is no pair at all, so no infimum is attained (`not_repairAsPrinted`).
Admissible pairs exist exactly when `min A ≤ c` (`repair_feasible_iff`). With this hypothesis
added the proposition holds (`repair`). The hypotheses `0 ≤ c ≤ 1` are not used.

The proof follows the paper. A minimizer exists by compactness. At a minimizer, if `P₀` has at
least four atoms, some nonzero direction `v` supported on those atoms keeps the three linear
constraints `∫ dv = ∫ s dv = ∫ f(s̄) dv = 0` (four unknowns, three equations). Along `P₀ + τ v` the
objective is a quadratic in `τ` whose leading coefficient is `≤ 0`: the `Φ`-part by Liu's
hypothesis (`negForm_nonneg`) and the `Ψ`-part by the identity of Alweiss, Huang and Sellke
(`Psi_nonpos`, proved here for finitely supported measures). Moving to the end of the admissible
segment in the right direction does not increase `J` and removes an atom. This replaces the
paper's appeal to vertices of a polytope; it is the same argument, one edge at a time.
-/

namespace Liu
open Real Finset

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- `Ψ(P) = ∫∫ h(s̄ t̄) dP dP` for `P = Σ_i p_i δ_{s_i}` (the i.i.d. coupling term) -/
def Psi (s p : ι → ℝ) : ℝ := ∑ i, ∑ j, p i * p j * h ((1 - s i) * (1 - s j))

/-- the mixture `q̄ P₀ + q P₁` -/
def mix (q : ℝ) (p0 p1 : ι → ℝ) : ι → ℝ := fun i => (1 - q) * p0 i + q * p1 i

/-- Liu's objective (43) on the couplings (45):
`J(P₀,P₁) = β̄ Ψ(q̄P₀ + qP₁) + β (q̄ Φ(P₀) + q Φ(P₁)) - ∫ h(s) d(q̄P₀ + qP₁)(s)` -/
def Jobj (β q : ℝ) (s p0 p1 : ι → ℝ) : ℝ :=
  (1 - β) * Psi s (mix q p0 p1) + β * ((1 - q) * Phi s p0 + q * Phi s p1)
    - ∑ i, mix q p0 p1 i * h (s i)

/-- `P₀`, `P₁` are probability vectors and `E_{q̄P₀+qP₁}[S] ≤ c` -/
def RepairFeasible (c q : ℝ) (s p0 p1 : ι → ℝ) : Prop :=
  IsProb p0 ∧ IsProb p1 ∧ ∑ i, mix q p0 p1 i * s i ≤ c

/-- the weight vector `p` has at most three atoms -/
def AtMostThreeAtoms (p : ι → ℝ) : Prop := ∃ T : Finset ι, T.card ≤ 3 ∧ ∀ i, i ∉ T → p i = 0

/-- **Proposition `prop:repair` exactly as printed in the paper.** It is false
(`not_repairAsPrinted`). -/
def RepairAsPrinted : Prop :=
  ∀ (c β q : ℝ), 0 ≤ c → c ≤ 1 → 0 ≤ β → β ≤ 1 → 0 ≤ q → q ≤ 1 →
  ∀ A : Finset ℝ, (∀ a ∈ A, 0 ≤ a ∧ a ≤ 1) →
    ∃ p0 p1 : A → ℝ, RepairFeasible c q (fun a : A => (a : ℝ)) p0 p1 ∧
      AtMostThreeAtoms p0 ∧ AtMostThreeAtoms p1 ∧
      ∀ p0' p1' : A → ℝ, RepairFeasible c q (fun a : A => (a : ℝ)) p0' p1' →
        Jobj β q (fun a : A => (a : ℝ)) p0 p1 ≤ Jobj β q (fun a : A => (a : ℝ)) p0' p1'

/-- **Proposition `prop:repair`, corrected**: the same with the hypothesis `∃ a ∈ A, a ≤ c`, which
says that some admissible pair exists (`repair_feasible_iff`). -/
def RepairStatement : Prop :=
  ∀ (c β q : ℝ), 0 ≤ c → c ≤ 1 → 0 ≤ β → β ≤ 1 → 0 ≤ q → q ≤ 1 →
  ∀ A : Finset ℝ, (∀ a ∈ A, 0 ≤ a ∧ a ≤ 1) → (∃ a ∈ A, a ≤ c) →
    ∃ p0 p1 : A → ℝ, RepairFeasible c q (fun a : A => (a : ℝ)) p0 p1 ∧
      AtMostThreeAtoms p0 ∧ AtMostThreeAtoms p1 ∧
      ∀ p0' p1' : A → ℝ, RepairFeasible c q (fun a : A => (a : ℝ)) p0' p1' →
        Jobj β q (fun a : A => (a : ℝ)) p0 p1 ≤ Jobj β q (fun a : A => (a : ℝ)) p0' p1'

/-! ### The `Ψ`-part: the identity of Alweiss, Huang and Sellke, finitely supported -/

/-- For `μ = Σ v_i δ_{s_i}` with `∫ dμ = ∫ s dμ = 0`: `Ψ(μ) = ∫∫ h(s̄ t̄) dμ dμ ≤ 0`.
In `x = s̄` this is `-∫∫ h(xy) dμ dμ = Σ_{k≥2} M_k² / (k(k-1)) ≥ 0` under `M_1 = 0`. -/
theorem Psi_nonpos (s v : ι → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (h0 : ∑ i, v i = 0)
    (h1 : ∑ i, v i * s i = 0) : Psi s v ≤ 0 := by
  set x : ι → ℝ := fun i => 1 - s i with hxdef
  have hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun i =>
    ⟨by simp only [x]; linarith [(hs i).2], by simp only [x]; linarith [(hs i).1]⟩
  have hm : ∑ i, v i * x i = 0 := by
    simp only [x, mul_sub, mul_one, sum_sub_distrib, h0, h1, sub_zero]
  have pt : ∀ i j, h (x i * x j) = -(x i * x j * log (x i)) - x i * x j * log (x j)
      + x i * x j - G (x i * x j) := by
    intro i j
    have hl : x i * x j * log (x i * x j) = x i * x j * log (x i) + x i * x j * log (x j) := by
      rcases eq_or_ne (x i) 0 with hi | hi
      · simp [hi]
      rcases eq_or_ne (x j) 0 with hj | hj
      · simp [hj]
      rw [log_mul hi hj]; ring
    unfold h G
    linear_combination (-1 : ℝ) * hl
  have T1 : ∑ i, ∑ j, v i * v j * (x i * x j * log (x i)) = 0 := by
    have e : ∀ i, ∑ j, v i * v j * (x i * x j * log (x i)) =
        v i * x i * log (x i) * ∑ j, v j * x j := by
      intro i; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp [e, hm]
  have T2 : ∑ i, ∑ j, v i * v j * (x i * x j * log (x j)) = 0 := by
    have e : ∀ i, ∑ j, v i * v j * (x i * x j * log (x j)) =
        v i * x i * ∑ j, v j * x j * log (x j) := by
      intro i; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp [e, ← sum_mul, hm]
  have T3 : ∑ i, ∑ j, v i * v j * (x i * x j) = 0 := by
    have e : ∀ i, ∑ j, v i * v j * (x i * x j) = v i * x i * ∑ j, v j * x j := by
      intro i; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp [e, hm]
  have hG : 0 ≤ ∑ i, ∑ j, v i * v j * G (x i * x j) := by
    have HS : HasSum (fun k => ∑ i, ∑ j, v i * v j * gterm (x i * x j) k)
        (∑ i, ∑ j, v i * v j * G (x i * x j)) :=
      hasSum_sum fun i _ => hasSum_sum fun j _ =>
        (hasSum_G (mul_nonneg (hx i).1 (hx j).1)
          (by nlinarith [(hx i).1, (hx i).2, (hx j).1, (hx j).2])).mul_left _
    refine HS.nonneg fun k => ?_
    have e : ∑ i, ∑ j, v i * v j * gterm (x i * x j) k =
        (∑ i, v i * x i ^ (k + 2)) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 1)) := by
      rw [sq, sum_mul_sum, sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      unfold gterm; rw [mul_pow]; ring
    rw [e]; positivity
  have expand : ∀ i j, v i * v j * h ((1 - s i) * (1 - s j)) =
      -(v i * v j * (x i * x j * log (x i))) - v i * v j * (x i * x j * log (x j))
        + v i * v j * (x i * x j) - v i * v j * G (x i * x j) := by
    intro i j
    have := pt i j
    simp only [x] at this ⊢
    rw [this]; ring
  unfold Psi
  simp only [expand, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, T1, T2, T3]
  linarith

/-! ### `J` along a line -/

lemma dsum_line (K : ι → ι → ℝ) (u w : ι → ℝ) (τ : ℝ) :
    ∑ i, ∑ j, (u i + τ * w i) * (u j + τ * w j) * K i j =
      ∑ i, ∑ j, u i * u j * K i j + τ * ∑ i, ∑ j, (u i * w j + w i * u j) * K i j
        + τ ^ 2 * ∑ i, ∑ j, w i * w j * K i j := by
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma Psi_line (s u w : ι → ℝ) (τ : ℝ) :
    Psi s (fun i => u i + τ * w i) = Psi s u
      + τ * ∑ i, ∑ j, (u i * w j + w i * u j) * h ((1 - s i) * (1 - s j)) + τ ^ 2 * Psi s w :=
  dsum_line (fun i j => h ((1 - s i) * (1 - s j))) u w τ

lemma Phi_line (s u w : ι → ℝ) (τ : ℝ) :
    Phi s (fun i => u i + τ * w i) = Phi s u
      + τ * ∑ i, ∑ j, (u i * w j + w i * u j) * h (Pi00 (s i) (s j)) + τ ^ 2 * Phi s w :=
  dsum_line (fun i j => h (Pi00 (s i) (s j))) u w τ

/-- `τ ↦ J(P₀ + τ w, P₁)` is a quadratic with the displayed leading coefficient -/
lemma Jobj_line (β q : ℝ) (s p0 p1 w : ι → ℝ) : ∃ B, ∀ τ : ℝ,
    Jobj β q s (fun i => p0 i + τ * w i) p1 = Jobj β q s p0 p1 + τ * B +
      τ ^ 2 * ((1 - β) * Psi s (fun i => (1 - q) * w i) + β * ((1 - q) * Phi s w)) := by
  set u := mix q p0 p1 with hu
  set w' : ι → ℝ := fun i => (1 - q) * w i with hw'
  refine ⟨(1 - β) * (∑ i, ∑ j, (u i * w' j + w' i * u j) * h ((1 - s i) * (1 - s j)))
      + β * ((1 - q) * ∑ i, ∑ j, (p0 i * w j + w i * p0 j) * h (Pi00 (s i) (s j)))
      - ∑ i, w' i * h (s i), fun τ => ?_⟩
  have e1 : mix q (fun i => p0 i + τ * w i) p1 = fun i => u i + τ * w' i := by
    funext i; simp only [mix, u, w']; ring
  have e2 : ∑ i, (u i + τ * w' i) * h (s i) = ∑ i, u i * h (s i) + τ * ∑ i, w' i * h (s i) := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  unfold Jobj
  rw [e1, Psi_line s u w' τ, Phi_line s p0 w τ, e2]
  ring

/-! ### Moving to the end of an admissible segment -/

lemma endpoint (p w : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsupp : ∀ i, p i = 0 → w i = 0)
    (hneg : ∃ i, w i < 0) :
    ∃ τ : ℝ, 0 ≤ τ ∧ (∀ i, 0 ≤ p i + τ * w i) ∧ ∃ i0, p i0 ≠ 0 ∧ p i0 + τ * w i0 = 0 := by
  set N := univ.filter fun i => w i < 0
  have hN : N.Nonempty := by
    obtain ⟨i, hi⟩ := hneg; exact ⟨i, by simp [N, hi]⟩
  obtain ⟨i0, hi0N, hmin⟩ := N.exists_min_image (fun i => p i / (-w i)) hN
  have hw0 : w i0 < 0 := by simpa [N] using hi0N
  refine ⟨p i0 / (-w i0), div_nonneg (hp i0) (by linarith), fun i => ?_, i0, ?_, ?_⟩
  · rcases le_or_gt 0 (w i) with hwi | hwi
    · exact add_nonneg (hp i) (mul_nonneg (div_nonneg (hp i0) (by linarith)) hwi)
    · have hle := hmin i (by simp [N, hwi])
      have hle' : p i0 / (-w i0) * (-w i) ≤ p i := by
        rwa [le_div_iff₀ (by linarith)] at hle
      linarith
  · intro h0; exact hw0.ne (hsupp i0 h0)
  · have e : p i0 / (-w i0) * w i0 = -p i0 := by
      rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
    linarith

/-! ### The reduction step -/

omit [Fintype ι] in
lemma swap_mix (q : ℝ) (p0 p1 : ι → ℝ) : mix (1 - q) p1 p0 = mix q p0 p1 := by
  funext i; simp only [mix]; ring

lemma swap_Jobj (β q : ℝ) (s p0 p1 : ι → ℝ) : Jobj β (1 - q) s p1 p0 = Jobj β q s p0 p1 := by
  unfold Jobj; rw [swap_mix]; ring

lemma swap_feasible (c q : ℝ) (s p0 p1 : ι → ℝ) :
    RepairFeasible c (1 - q) s p1 p0 ↔ RepairFeasible c q s p0 p1 := by
  unfold RepairFeasible; rw [swap_mix]; tauto

/-- a minimizer `(P₀,P₁)` in which `P₀` has at least four atoms can be replaced by a minimizer
`(P₀',P₁)` in which `P₀'` has fewer atoms -/
lemma reduce0 {c β q : ℝ} {s p0 p1 : ι → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hq1 : q ≤ 1)
    (hF : RepairFeasible c q s p0 p1)
    (hmin : ∀ p0' p1', RepairFeasible c q s p0' p1' → Jobj β q s p0 p1 ≤ Jobj β q s p0' p1')
    (hcard : 3 < (univ.filter fun i => p0 i ≠ 0).card) :
    ∃ p0', RepairFeasible c q s p0' p1 ∧
      (∀ p0'' p1'', RepairFeasible c q s p0'' p1'' → Jobj β q s p0' p1 ≤ Jobj β q s p0'' p1'') ∧
      (univ.filter fun i => p0' i ≠ 0).card < (univ.filter fun i => p0 i ≠ 0).card := by
  obtain ⟨⟨hp0, hp0s⟩, hP1, hmean⟩ := hF
  set S := univ.filter fun i => p0 i ≠ 0 with hS
  -- a nonzero direction on the atoms of `P₀` that keeps `∫ dv`, `∫ s dv`, `∫ f(s̄) dv`
  set vecs : ι → (Fin 3 → ℝ) := fun i => ![1, s i, f (1 - s i)]
  have hnli : ¬ LinearIndepOn ℝ vecs (S : Set ι) := by
    intro hli
    have := LinearIndependent.fintype_card_le_finrank (R := ℝ) hli
    simp only [Module.finrank_fin_fun, Finset.coe_sort_coe, Fintype.card_coe] at this
    omega
  rw [linearIndepOn_finset_iff] at hnli
  push Not at hnli
  obtain ⟨g, hrel, i1, hi1S, hgi1⟩ := hnli
  set v : ι → ℝ := fun i => if p0 i ≠ 0 then g i else 0 with hv
  have hsum : ∀ φ : ι → ℝ, ∑ i, v i * φ i = ∑ i ∈ S, g i * φ i := by
    intro φ
    rw [hS, sum_filter]
    exact sum_congr rfl fun i _ => by by_cases h : p0 i ≠ 0 <;> simp [v, h]
  have hc : ∀ k : Fin 3, ∑ i ∈ S, g i * vecs i k = 0 := by
    intro k
    have := congrFun hrel k
    simpa [Finset.sum_apply] using this
  have hv0 : ∑ i, v i = 0 := by
    have := hsum (fun _ => 1); simp only [mul_one] at this; rw [this]
    simpa [vecs] using hc 0
  have hv1 : ∑ i, v i * s i = 0 := by rw [hsum]; simpa [vecs] using hc 1
  have hv2 : ∑ i, v i * f (1 - s i) = 0 := by rw [hsum]; simpa [vecs] using hc 2
  have hvsupp : ∀ i, p0 i = 0 → v i = 0 := fun i h0 => by simp [v, h0]
  have hvi1 : v i1 ≠ 0 := by
    have : p0 i1 ≠ 0 := by simpa [S] using hi1S
    simpa [v, this] using hgi1
  -- `v` takes both signs, since `∑ v = 0` and `v ≠ 0`
  have hneg : ∃ i, v i < 0 := by
    by_contra hcon; push Not at hcon
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hcon i)).1 hv0 i1 (mem_univ _)
    exact hvi1 this
  have hpos : ∃ i, (-v) i < 0 := by
    by_contra hcon; push Not at hcon
    have hz : ∑ i, (-v) i = 0 := by simp [hv0]
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hcon i)).1 hz i1 (mem_univ _)
    exact hvi1 (by simpa using this)
  -- the leading coefficient is `≤ 0`
  obtain ⟨B, hB⟩ := Jobj_line β q s p0 p1 v
  set Q := (1 - β) * Psi s (fun i => (1 - q) * v i) + β * ((1 - q) * Phi s v)
  have hQ : Q ≤ 0 := by
    have hPsi : Psi s (fun i => (1 - q) * v i) ≤ 0 :=
      Psi_nonpos s _ hs (by rw [← mul_sum, hv0, mul_zero])
        (by simp only [mul_assoc, ← mul_sum, hv1, mul_zero])
    have hPhi : Phi s v ≤ 0 := by
      have := negForm_nonneg s v ⟨hs, hv0, hv1, hv2⟩
      unfold negForm at this; unfold Phi; linarith
    have a1 : (1 - β) * Psi s (fun i => (1 - q) * v i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hPsi
    have a2 : β * ((1 - q) * Phi s v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hβ0 (mul_nonpos_of_nonneg_of_nonpos (by linarith) hPhi)
    linarith
  -- choose the direction in which `J` does not increase, and go to the end of the segment
  obtain ⟨τ, hJτ, hτpos, i0, hi0, hi0z⟩ : ∃ τ : ℝ,
      Jobj β q s (fun i => p0 i + τ * v i) p1 ≤ Jobj β q s p0 p1 ∧
      (∀ i, 0 ≤ p0 i + τ * v i) ∧ ∃ i0, p0 i0 ≠ 0 ∧ p0 i0 + τ * v i0 = 0 := by
    rcases le_or_gt B 0 with hBn | hBp
    · obtain ⟨τ, hτ0, hnn, i0, h1, h2⟩ := endpoint p0 v hp0 hvsupp hneg
      refine ⟨τ, ?_, hnn, i0, h1, h2⟩
      rw [hB τ]
      have : τ * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ0 hBn
      have : τ ^ 2 * Q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hQ
      linarith
    · obtain ⟨τ, hτ0, hnn, i0, h1, h2⟩ :=
        endpoint p0 (-v) hp0 (fun i h => by simp [hvsupp i h]) hpos
      refine ⟨-τ, ?_, fun i => by simpa using hnn i, i0, h1, by simpa using h2⟩
      rw [hB (-τ)]
      have : -τ * B ≤ 0 := by nlinarith
      have : (-τ) ^ 2 * Q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hQ
      linarith
  set p0' : ι → ℝ := fun i => p0 i + τ * v i
  have hF' : RepairFeasible c q s p0' p1 := by
    refine ⟨⟨hτpos, ?_⟩, hP1, ?_⟩
    · simp only [p0', sum_add_distrib, ← mul_sum, hv0, mul_zero, add_zero, hp0s]
    · have e : ∑ i, mix q p0' p1 i * s i = ∑ i, mix q p0 p1 i * s i
          + (1 - q) * τ * ∑ i, v i * s i := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by simp only [mix, p0']; ring
      rw [e, hv1, mul_zero, add_zero]; exact hmean
  refine ⟨p0', hF', fun p0'' p1'' hF'' => hJτ.trans (hmin p0'' p1'' hF''), ?_⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · have hz : p0' i0 = 0 := hi0z
    refine ⟨i0, by rw [hS]; simp [hi0], ?_⟩
    simp [hz]
  · intro i hi
    rw [hS]
    simp only [Finset.mem_filter, mem_univ, true_and] at hi ⊢
    intro h0
    apply hi
    show p0 i + τ * v i = 0
    rw [h0, hvsupp i h0]; ring

/-! ### Existence of a minimizer -/

lemma isClosed_feasible (c q : ℝ) (s : ι → ℝ) :
    IsClosed {x : (ι → ℝ) × (ι → ℝ) | RepairFeasible c q s x.1 x.2} := by
  have e : {x : (ι → ℝ) × (ι → ℝ) | RepairFeasible c q s x.1 x.2} =
      ((⋂ i, {x : (ι → ℝ) × (ι → ℝ) | 0 ≤ x.1 i}) ∩ {x | ∑ i, x.1 i = 1}) ∩
      (((⋂ i, {x : (ι → ℝ) × (ι → ℝ) | 0 ≤ x.2 i}) ∩ {x | ∑ i, x.2 i = 1}) ∩
      {x | ∑ i, ((1 - q) * x.1 i + q * x.2 i) * s i ≤ c}) := by
    ext x
    simp only [RepairFeasible, IsProb, mix, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine ((isClosed_iInter fun i => ?_).inter ?_).inter
    (((isClosed_iInter fun i => ?_).inter ?_).inter ?_)
  · exact isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst)
      continuous_const
  · exact isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd)
      continuous_const
  · refine isClosed_le (continuous_finsetSum _ fun i _ => ?_) continuous_const
    exact (((continuous_const.mul ((continuous_apply i).comp continuous_fst)).add
      (continuous_const.mul ((continuous_apply i).comp continuous_snd)))).mul continuous_const

omit [Fintype ι] in
lemma continuous_mix (q : ℝ) :
    Continuous fun x : (ι → ℝ) × (ι → ℝ) => mix q x.1 x.2 :=
  continuous_pi fun i => (continuous_const.mul ((continuous_apply i).comp continuous_fst)).add
    (continuous_const.mul ((continuous_apply i).comp continuous_snd))

lemma continuous_dsum (K : ι → ι → ℝ) :
    Continuous fun p : ι → ℝ => ∑ i, ∑ j, p i * p j * K i j :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply i).mul (continuous_apply j)).mul continuous_const

lemma continuous_Jobj (β q : ℝ) (s : ι → ℝ) :
    Continuous fun x : (ι → ℝ) × (ι → ℝ) => Jobj β q s x.1 x.2 := by
  have hPsi : Continuous fun p : ι → ℝ => Psi s p := continuous_dsum _
  have hPhi : Continuous fun p : ι → ℝ => Phi s p := continuous_dsum _
  have hlin : Continuous fun p : ι → ℝ => ∑ i, p i * h (s i) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  unfold Jobj
  exact ((continuous_const.mul (hPsi.comp (continuous_mix q))).add (continuous_const.mul
    ((continuous_const.mul (hPhi.comp continuous_fst)).add
      (continuous_const.mul (hPhi.comp continuous_snd))))).sub (hlin.comp (continuous_mix q))

lemma exists_minimizer {c β q : ℝ} {s : ι → ℝ} (hne : ∃ p0 p1, RepairFeasible c q s p0 p1) :
    ∃ p0 p1, RepairFeasible c q s p0 p1 ∧
      ∀ p0' p1', RepairFeasible c q s p0' p1' → Jobj β q s p0 p1 ≤ Jobj β q s p0' p1' := by
  let F : Set ((ι → ℝ) × (ι → ℝ)) := {x | RepairFeasible c q s x.1 x.2}
  let K : Set (ι → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 1
  have one : ∀ p : ι → ℝ, IsProb p → p ∈ K := by
    intro p ⟨hp, hs1⟩ i _
    refine ⟨hp i, ?_⟩
    rw [← hs1]
    exact Finset.single_le_sum (f := p) (fun j _ => hp j) (mem_univ i)
  have hsub : F ⊆ K ×ˢ K := fun x hx => ⟨one _ hx.1, one _ hx.2.1⟩
  have hK : IsCompact (K ×ˢ K) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hcomp : IsCompact F := hK.of_isClosed_subset (isClosed_feasible c q s) hsub
  obtain ⟨p0, p1, hp⟩ := hne
  have hFne : F.Nonempty := ⟨(p0, p1), hp⟩
  obtain ⟨x, hxF, hxmin⟩ := hcomp.exists_isMinOn hFne (continuous_Jobj β q s).continuousOn
  refine ⟨x.1, x.2, hxF, fun p0' p1' h => ?_⟩
  have hmem : (p0', p1') ∈ F := h
  exact isMinOn_iff.mp hxmin (p0', p1') hmem

/-! ### The proposition -/

lemma atMostThree_of_card {p : ι → ℝ} (h : (univ.filter fun i => p i ≠ 0).card ≤ 3) :
    AtMostThreeAtoms p :=
  ⟨univ.filter fun i => p i ≠ 0, h, fun i hi => by simpa using hi⟩

/-- **The repair proposition for an arbitrary finite family of atoms `s_i ∈ [0,1]`** (atoms may
repeat). If some admissible pair exists, the infimum of `J` over admissible pairs is attained at a
pair in which each of `P₀`, `P₁` has at most three nonzero weights. -/
theorem repair_general {c β q : ℝ} {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hne : ∃ p0 p1, RepairFeasible c q s p0 p1) :
    ∃ p0 p1, RepairFeasible c q s p0 p1 ∧ AtMostThreeAtoms p0 ∧ AtMostThreeAtoms p1 ∧
      ∀ p0' p1', RepairFeasible c q s p0' p1' → Jobj β q s p0 p1 ≤ Jobj β q s p0' p1' := by
  classical
  let card : (ι → ℝ) → ℕ := fun p => (univ.filter fun i => p i ≠ 0).card
  let IsMinimizer : (ι → ℝ) → (ι → ℝ) → Prop := fun p0 p1 => RepairFeasible c q s p0 p1 ∧
    ∀ p0' p1', RepairFeasible c q s p0' p1' → Jobj β q s p0 p1 ≤ Jobj β q s p0' p1'
  have hex : ∃ n, ∃ p0 p1, IsMinimizer p0 p1 ∧ card p0 + card p1 = n := by
    obtain ⟨p0, p1, h⟩ := exists_minimizer (β := β) hne
    exact ⟨_, p0, p1, h, rfl⟩
  obtain ⟨p0, p1, ⟨hF, hmin⟩, hn⟩ := Nat.find_spec hex
  refine ⟨p0, p1, hF, atMostThree_of_card ?_, atMostThree_of_card ?_, hmin⟩
  · by_contra h3
    push Not at h3
    obtain ⟨p0', hF', hmin', hlt⟩ := reduce0 hs hβ0 hβ1 hq1 hF hmin h3
    have := Nat.find_min' hex ⟨p0', p1, ⟨hF', hmin'⟩, rfl⟩
    simp only [card] at hn this
    omega
  · by_contra h3
    push Not at h3
    have hF1 := (swap_feasible c q s p0 p1).2 hF
    have hmin1 : ∀ p0' p1', RepairFeasible c (1 - q) s p0' p1' →
        Jobj β (1 - q) s p1 p0 ≤ Jobj β (1 - q) s p0' p1' := by
      intro p0' p1' h
      rw [swap_Jobj β q s p0 p1, swap_Jobj β q s p1' p0']
      exact hmin p1' p0' ((swap_feasible c q s p1' p0').1 h)
    obtain ⟨p1', hF', hmin', hlt⟩ :=
      reduce0 hs hβ0 hβ1 (by linarith) hF1 hmin1 h3
    have hF'' : RepairFeasible c q s p0 p1' := (swap_feasible c q s p0 p1').1 hF'
    have hmin'' : ∀ p0'' p1'', RepairFeasible c q s p0'' p1'' →
        Jobj β q s p0 p1' ≤ Jobj β q s p0'' p1'' := by
      intro p0'' p1'' h
      rw [← swap_Jobj β q s p0 p1', ← swap_Jobj β q s p0'' p1'']
      exact hmin' p1'' p0'' ((swap_feasible c q s p0'' p1'').2 h)
    have := Nat.find_min' hex ⟨p0, p1', ⟨hF'', hmin''⟩, rfl⟩
    simp only [card] at hn this
    omega

/-- admissible pairs supported on `A` exist exactly when `min A ≤ c` -/
theorem repair_feasible_iff {c q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (A : Finset ℝ) :
    (∃ p0 p1 : A → ℝ, RepairFeasible c q (fun a : A => (a : ℝ)) p0 p1) ↔ ∃ a ∈ A, a ≤ c := by
  classical
  constructor
  · rintro ⟨p0, p1, ⟨hp0, hs0⟩, ⟨hp1, hs1⟩, hmean⟩
    by_contra hcon
    push Not at hcon
    set m := mix q p0 p1
    have hm0 : ∀ a, 0 ≤ m a := fun a => by
      simp only [m, mix]
      exact add_nonneg (mul_nonneg (by linarith) (hp0 a)) (mul_nonneg hq0 (hp1 a))
    have hm1 : ∑ a, m a = 1 := by
      simp only [m, mix, sum_add_distrib, ← mul_sum, hs0, hs1]; ring
    have hpos : ∃ a ∈ (univ : Finset A), 0 < m a := by
      by_contra hc; push Not at hc
      have : ∑ a, m a = 0 := Finset.sum_eq_zero fun a _ => le_antisymm (hc a (mem_univ _)) (hm0 a)
      linarith
    have : 0 < ∑ a, m a * ((a : ℝ) - c) := by
      obtain ⟨a, _, ha⟩ := hpos
      refine Finset.sum_pos' (fun b _ => mul_nonneg (hm0 b) (by linarith [hcon b b.2])) ⟨a, mem_univ _, ?_⟩
      exact mul_pos ha (by linarith [hcon a a.2])
    have e : ∑ a, m a * ((a : ℝ) - c) = ∑ a, m a * (a : ℝ) - c := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hm1, one_mul]
    linarith
  · rintro ⟨a, ha, hac⟩
    let d : A → ℝ := fun b => if b = ⟨a, ha⟩ then 1 else 0
    have hd : IsProb d := ⟨fun b => by simp only [d]; split_ifs <;> norm_num, by simp [d]⟩
    refine ⟨d, d, hd, hd, ?_⟩
    have e : ∀ b : A, mix q d d b * (b : ℝ) = if b = ⟨a, ha⟩ then a else 0 := by
      intro b; simp only [mix, d]; split_ifs with hb <;> simp [hb]
    simp only [e, sum_ite_eq', mem_univ, ite_true]
    exact hac

/-- **Proposition `prop:repair` (corrected statement): proved.** -/
theorem repair : RepairStatement := by
  intro c β q _ _ hβ0 hβ1 hq0 hq1 A hA hcA
  exact repair_general (fun a => hA a a.2) hβ0 hβ1 hq0 hq1 ((repair_feasible_iff hq0 hq1 A).2 hcA)

/-- **Proposition `prop:repair` as printed is false**: for `A = {1}` and `c = 1/2` no pair is
admissible, so no infimum is attained. -/
theorem not_repairAsPrinted : ¬ RepairAsPrinted := by
  intro H
  obtain ⟨p0, p1, hF, -⟩ := H (1 / 2) 0 0 (by norm_num) (by norm_num) le_rfl zero_le_one le_rfl
    zero_le_one {1} (by simp)
  obtain ⟨a, ha, hac⟩ := (repair_feasible_iff le_rfl zero_le_one {1}).1 ⟨p0, p1, hF⟩
  simp at ha
  rw [ha] at hac
  norm_num at hac

end

end Liu
