import Liu.Main
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Liu's positive-semidefiniteness hypothesis for general finite signed measures

The hypothesis of arXiv:2306.08824v1, Section V-A, concerns signed measures `μ` on `[0,1]`.
Here `μ = μ⁺ - μ⁻` with `μ⁺, μ⁻` arbitrary finite Borel measures on `[0,1]`
(`Set.Icc (0:ℝ) 1` with its Borel σ-algebra).  Every finite signed Borel measure on `[0,1]` is of
this form (Jordan decomposition, `psd_hypothesis_signed`).  Each `∫ g dμ` below depends only on
`μp - μm`, and the theorem holds for every pair, so the choice of decomposition does not matter.

* `∫ g dμ := ∫ g dμ⁺ - ∫ g dμ⁻` (`sint`).
* `∫∫ K(s,t) μ(ds) μ(dt)` is the iterated integral `∫ (∫ K(s,t) μ(dt)) μ(ds)`; by Fubini it is the
  integral of `K` against `μ⁺⊗μ⁺ - μ⁺⊗μ⁻ - μ⁻⊗μ⁺ + μ⁻⊗μ⁻` (`negFormM_eq_prod`).
* The kernel `K(s,t) = h(Π_{s,t}(0,0))` is continuous on the compact square `[0,1]²`
  (`h` is the binary entropy, continuous on `[0,1]` with `h(0) = h(1) = 0`, and
  `Π_{s,t}(0,0) ∈ [0,1]`), hence bounded, so the form is defined for every finite signed measure,
  with no integrability condition.  The logarithms of the decomposition below
  (`I log x`, `I log y`) are not singular either: `I(x,y) ≤ 2xy` and `x log x` is continuous.
* The constraints are those of Liu's proof of Lemma 11, i.e. the tangent space of (48)–(49):
  `∫ dμ = 0` (equal mass, i.e. `μ` is a difference of two probability measures up to scaling),
  `∫ s dμ = 0` (48), `∫ f(s̄) dμ = 0` (49), with `f(x) = x(1-x)`.

The proof is the moment proof of `Liu.Main` with sums replaced by integrals: in the coordinate
`x = 1 - s`, with `M_k = ∫ x^k dμ`, the constraints give `M_1 = M_2 = 0` and
`-∫∫h(I) = ∫∫ x y φ(x̄ȳ) + ∫∫ G(I)`, `∫∫ G(I) ≥ Σ_k M_{k+2}²/((k+2)(k+1))`,
`∫∫ x y φ(x̄ȳ) = Σ'_m M_{m+3} Σ'_n W_{m+2,n+2} M_{n+3}`, and `inf_form_nonneg` concludes.
Series are integrated termwise by dominated convergence with summable constant bounds.
-/

namespace Liu
open Real Finset MeasureTheory

noncomputable section

/-- the interval `[0,1]`, with the subspace topology and its Borel σ-algebra -/
abbrev I01 := Set.Icc (0 : ℝ) 1

/-- `∫ g dμ` for the signed measure `μ = μp - μm` -/
def sint (μp μm : Measure I01) (g : I01 → ℝ) : ℝ := (∫ s, g s ∂μp) - ∫ s, g s ∂μm

/-- `-∫∫ h(Π_{s,t}(0,0)) μ(ds) μ(dt)` for `μ = μp - μm` -/
def negFormM (μp μm : Measure I01) : ℝ :=
  -sint μp μm (fun s => sint μp μm (fun t => h (Pi00 s t)))

/-- `μ = μp - μm` lies in the subspace of (48)–(49): `∫ dμ = 0`, `∫ s dμ = 0`, `∫ f(s̄) dμ = 0`. -/
def IsTangentM (μp μm : Measure I01) : Prop :=
  sint μp μm (fun _ => 1) = 0 ∧ sint μp μm (fun s => s) = 0 ∧ sint μp μm (fun s => f (1 - s)) = 0

/-- **Liu's positive-semidefiniteness hypothesis** (Section V-A), for signed measures
`μ = μp - μm` with `μp, μm` arbitrary finite Borel measures on `[0,1]`. -/
def PSDHypothesisMeasure : Prop :=
  ∀ (μp μm : Measure I01) [IsFiniteMeasure μp] [IsFiniteMeasure μm],
    IsTangentM μp μm → 0 ≤ negFormM μp μm

/-! ### Continuity of the kernels -/

@[fun_prop] lemma continuous_h : Continuous h := by
  have e : h = fun t => -(t * log t) - (1 - t) * log (1 - t) := by funext t; unfold h; ring
  rw [e]
  exact Real.continuous_mul_log.neg.sub (Real.continuous_mul_log.comp (by fun_prop))

@[fun_prop] lemma continuous_G : Continuous G := by
  unfold G
  exact (Real.continuous_mul_log.comp (by fun_prop)).add continuous_id

@[fun_prop] lemma continuous_φ : Continuous φ := by
  unfold φ
  exact (Real.continuous_mul_log.comp (by fun_prop)).sub continuous_id

/-- `u log u`, continuous on `ℝ` -/
def mlog (u : ℝ) : ℝ := u * log u

@[fun_prop] lemma continuous_mlog : Continuous mlog := Real.continuous_mul_log

@[fun_prop] lemma continuous_f' {α : Type*} [TopologicalSpace α] {g : α → ℝ} (hg : Continuous g) :
    Continuous fun a => f (g a) := by unfold f; fun_prop

@[fun_prop] lemma continuous_Ixy' {α : Type*} [TopologicalSpace α] {g k : α → ℝ} (hg : Continuous g)
    (hk : Continuous k) : Continuous fun a => Ixy (g a) (k a) := by unfold Ixy; fun_prop

/-- the coordinate `x = s̄ = 1 - s` -/
def X (s : I01) : ℝ := 1 - (s : ℝ)

lemma X_nonneg (s : I01) : 0 ≤ X s := by unfold X; linarith [s.2.2]
lemma X_le_one (s : I01) : X s ≤ 1 := by unfold X; linarith [s.2.1]
lemma X_mem (s : I01) : 0 ≤ X s ∧ X s ≤ 1 := ⟨X_nonneg s, X_le_one s⟩

@[fun_prop] lemma continuous_X : Continuous X := by unfold X; fun_prop

lemma continuous_Acoef (k : ℕ) : Continuous fun s : I01 => Acoef (X s) k := by
  unfold Acoef
  refine Continuous.div_const (Continuous.div (by fun_prop) (by fun_prop) fun s => ?_) _
  have := X_le_one s
  exact pow_ne_zero _ (by linarith)

/-! ### Integrals against `μ = μp - μm` -/

lemma integrable_of_continuous {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ} (hg : Continuous g) :
    Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

variable {μp μm : Measure I01}

lemma sint_congr {g k : I01 → ℝ} (e : ∀ s, g s = k s) : sint μp μm g = sint μp μm k := by
  rw [show g = k from funext e]

lemma sint_const_mul (a : ℝ) (g : I01 → ℝ) :
    sint μp μm (fun s => a * g s) = a * sint μp μm g := by
  unfold sint; rw [integral_const_mul, integral_const_mul]; ring

lemma sint_mul_const (a : ℝ) (g : I01 → ℝ) :
    sint μp μm (fun s => g s * a) = sint μp μm g * a := by
  unfold sint; rw [integral_mul_const, integral_mul_const]; ring

lemma sint_neg (g : I01 → ℝ) : sint μp μm (fun s => -g s) = -sint μp μm g := by
  unfold sint; rw [integral_neg, integral_neg]; ring

/-- the total variation bound `V = μp([0,1]) + μm([0,1])` -/
def tv (μp μm : Measure I01) : ℝ := μp.real Set.univ + μm.real Set.univ

lemma tv_nonneg : 0 ≤ tv μp μm := by unfold tv; positivity

variable [IsFiniteMeasure μp] [IsFiniteMeasure μm]


lemma sint_add {g k : I01 → ℝ} (hg : Continuous g) (hk : Continuous k) :
    sint μp μm (fun s => g s + k s) = sint μp μm g + sint μp μm k := by
  unfold sint
  rw [integral_add (integrable_of_continuous hg) (integrable_of_continuous hk),
    integral_add (integrable_of_continuous hg) (integrable_of_continuous hk)]
  ring

lemma sint_sum {κ : Type*} (S : Finset κ) (g : κ → I01 → ℝ) (hg : ∀ i, Continuous (g i)) :
    sint μp μm (fun s => ∑ i ∈ S, g i s) = ∑ i ∈ S, sint μp μm (g i) := by
  unfold sint
  rw [integral_finsetSum S fun i _ => integrable_of_continuous (hg i),
    integral_finsetSum S fun i _ => integrable_of_continuous (hg i), ← sum_sub_distrib]

lemma abs_sint_le {g : I01 → ℝ} {C : ℝ} (hC : ∀ s, |g s| ≤ C) :
    |sint μp μm g| ≤ C * tv μp μm := by
  unfold sint tv
  have hp := norm_integral_le_of_norm_le_const (μ := μp) (f := g) (C := C)
    (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hC s)
  have hm := norm_integral_le_of_norm_le_const (μ := μm) (f := g) (C := C)
    (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hC s)
  rw [Real.norm_eq_abs] at hp hm
  calc |(∫ s, g s ∂μp) - ∫ s, g s ∂μm| ≤ |∫ s, g s ∂μp| + |∫ s, g s ∂μm| := abs_sub _ _
    _ ≤ C * μp.real Set.univ + C * μm.real Set.univ := add_le_add hp hm
    _ = C * (μp.real Set.univ + μm.real Set.univ) := by ring

/-- termwise integration of a series with summable constant bounds -/
lemma hasSum_sint {F : ℕ → I01 → ℝ} {g : I01 → ℝ} (hF : ∀ n, Continuous (F n)) {B : ℕ → ℝ}
    (hB : ∀ n s, |F n s| ≤ B n) (hBs : Summable B) (hl : ∀ s, HasSum (fun n => F n s) (g s)) :
    HasSum (fun n => sint μp μm (F n)) (sint μp μm g) := by
  have key : ∀ (μ : Measure I01) [IsFiniteMeasure μ],
      HasSum (fun n => ∫ s, F n s ∂μ) (∫ s, g s ∂μ) := by
    intro μ _
    refine hasSum_integral_of_dominated_convergence (fun n _ => B n)
      (fun n => (hF n).aestronglyMeasurable)
      (fun n => Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hB n s)
      (Filter.Eventually.of_forall fun _ => hBs) (integrable_const _)
      (Filter.Eventually.of_forall hl)
  exact (key μp).sub (key μm)

/-- `s ↦ ∫ K(s,t) μ(dt)` is continuous for continuous `K` -/
lemma continuous_sint {K : I01 → I01 → ℝ} (hK : Continuous (Function.uncurry K)) :
    Continuous fun s => sint μp μm (K s) := by
  have key : ∀ (μ : Measure I01) [IsFiniteMeasure μ], Continuous fun s => ∫ t, K s t ∂μ := by
    intro μ _
    have := continuous_parametric_integral_of_continuous (μ := μ) hK isCompact_univ
    simpa only [Measure.restrict_univ] using this
  exact (key μp).sub (key μm)

/-- the moments `M_k = ∫ x^k dμ`, `x = 1 - s` -/
def momM (μp μm : Measure I01) (k : ℕ) : ℝ := sint μp μm (fun s => X s ^ k)

lemma abs_momM_le (k : ℕ) : |momM μp μm k| ≤ tv μp μm := by
  have := abs_sint_le (μp := μp) (μm := μm) (g := fun s => X s ^ k) (C := 1) fun s => by
    rw [abs_of_nonneg (pow_nonneg (X_nonneg s) k)]; exact pow_le_one₀ (X_nonneg s) (X_le_one s)
  simpa [momM] using this

/-! ### Step 1: the split -/

lemma Ixy_eq (x y : ℝ) : Ixy x y = x * y + f x * f y := by unfold Ixy f; ring

/-- `∫ I(x, y) μ(dy) = x M_1 + f(x) ∫ f dμ` -/
lemma sint_Ixy (x : ℝ) :
    sint μp μm (fun t => Ixy x (X t)) =
      x * momM μp μm 1 + f x * sint μp μm (fun t => f (X t)) := by
  have e : momM μp μm 1 = sint μp μm (fun t => X t) := by simp [momM]
  rw [e, sint_congr (fun t => Ixy_eq x (X t)), sint_add (by fun_prop) (by fun_prop),
    sint_const_mul, sint_const_mul]

lemma kernel_identity' {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    -h (Ixy x y) = x * y * φ ((1 - x) * (1 - y)) + G (Ixy x y) +
      (x * mlog y + f x * ((1 - y) * mlog y) + (log x - 1) * Ixy x y + f x * f y) := by
  have := kernel_identity hx0 hx1 hy0 hy1
  rw [this]; unfold Ixy f mlog; ring

theorem negFormM_split (h1 : momM μp μm 1 = 0) (hf : sint μp μm (fun s => f (X s)) = 0) :
    negFormM μp μm =
      sint μp μm (fun s => sint μp μm (fun t => X s * X t * φ ((1 - X s) * (1 - X t)))) +
        sint μp μm (fun s => sint μp μm (fun t => G (Ixy (X s) (X t)))) := by
  have hcP : Continuous (Function.uncurry fun s t : I01 => X s * X t * φ ((1 - X s) * (1 - X t))) := by
    unfold Function.uncurry; fun_prop
  have hcG : Continuous (Function.uncurry fun s t : I01 => G (Ixy (X s) (X t))) := by
    unfold Function.uncurry; fun_prop
  have inner : ∀ s : I01, sint μp μm (fun t => -h (Pi00 s t)) =
      sint μp μm (fun t => X s * X t * φ ((1 - X s) * (1 - X t))) +
        sint μp μm (fun t => G (Ixy (X s) (X t))) +
          (X s * sint μp μm (fun t => mlog (X t)) +
            f (X s) * sint μp μm (fun t => (1 - X t) * mlog (X t))) := by
    intro s
    have hk : ∀ t : I01, -h (Pi00 s t) = X s * X t * φ ((1 - X s) * (1 - X t)) + G (Ixy (X s) (X t)) +
        (X s * mlog (X t) + f (X s) * ((1 - X t) * mlog (X t)) + (log (X s) - 1) * Ixy (X s) (X t) +
          f (X s) * f (X t)) := fun t => by
      rw [Pi00_eq]; exact kernel_identity' (X_nonneg s) (X_le_one s) (X_nonneg t) (X_le_one t)
    rw [sint_congr hk]
    rw [sint_add, sint_add, sint_add, sint_add, sint_add,
      sint_const_mul, sint_const_mul, sint_const_mul, sint_const_mul, sint_Ixy, h1, hf]
    · ring
    all_goals fun_prop
  have hP := continuous_sint (μp := μp) (μm := μm) hcP
  have hG := continuous_sint (μp := μp) (μm := μm) hcG
  have e1 : sint μp μm (fun s => X s) = momM μp μm 1 := by simp [momM]
  unfold negFormM
  rw [← sint_neg, sint_congr (fun s => (sint_neg (μp := μp) (μm := μm) _).symm),
    sint_congr inner, sint_add, sint_add, sint_add, sint_mul_const, sint_mul_const, e1, h1, hf]
  · ring
  all_goals first | exact hP | exact hG | exact hP.add hG | fun_prop

/-! ### Step 1, the Gram part -/

lemma gram_powM (K : ℕ) :
    momM μp μm K ^ 2 ≤ sint μp μm (fun s => sint μp μm (fun t => Ixy (X s) (X t) ^ K)) := by
  set a := fun l : ℕ => sint μp μm (fun t => X t ^ K * (1 - X t) ^ l)
  have e : ∀ x y : ℝ, Ixy x y ^ K = ∑ l ∈ range (K + 1),
      (K.choose l : ℝ) * (x ^ K * (1 - x) ^ l) * (y ^ K * (1 - y) ^ l) := by
    intro x y
    unfold Ixy
    rw [mul_pow, add_comm 1, add_pow, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [one_pow, mul_one, mul_pow]
    ring
  have inner : ∀ s : I01, sint μp μm (fun t => Ixy (X s) (X t) ^ K) =
      ∑ l ∈ range (K + 1), (K.choose l : ℝ) * (X s ^ K * (1 - X s) ^ l) * a l := by
    intro s
    rw [sint_congr (fun t => e (X s) (X t)), sint_sum _ _ (fun l => by fun_prop)]
    exact sum_congr rfl fun l _ => sint_const_mul _ _
  rw [sint_congr inner, sint_sum _ _ (fun l => by fun_prop)]
  have hval : ∀ l, sint μp μm (fun s => (K.choose l : ℝ) * (X s ^ K * (1 - X s) ^ l) * a l) =
      (K.choose l : ℝ) * a l ^ 2 := by
    intro l
    rw [sint_mul_const, sint_const_mul]; ring
  simp only [hval]
  have h0 : momM μp μm K ^ 2 = (K.choose 0 : ℝ) * a 0 ^ 2 := by simp [a, momM]
  rw [h0]
  exact single_le_sum (f := fun l => (K.choose l : ℝ) * a l ^ 2)
    (fun l _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (by simp)

lemma gterm_le_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (k : ℕ) : |gterm t k| ≤ gterm 1 k := by
  rw [abs_of_nonneg (gterm_nonneg h0 k)]
  unfold gterm
  exact div_le_div_of_nonneg_right (by rw [one_pow]; exact pow_le_one₀ h0 h1) (by positivity)

lemma Ixy_mem (s t : I01) : 0 ≤ Ixy (X s) (X t) ∧ Ixy (X s) (X t) ≤ 1 :=
  ⟨Ixy_nonneg (X_nonneg s) (X_le_one s) (X_nonneg t) (X_le_one t),
    Ixy_le_one (X_nonneg s) (X_le_one s) (X_nonneg t) (X_le_one t)⟩

lemma gram_geM :
    ∑' k, momM μp μm (k + 2) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 1)) ≤
      sint μp μm (fun s => sint μp μm (fun t => G (Ixy (X s) (X t)))) := by
  have hs1 := hasSum_G_one.summable
  have inner : ∀ s : I01, HasSum (fun k => sint μp μm (fun t => gterm (Ixy (X s) (X t)) k))
      (sint μp μm (fun t => G (Ixy (X s) (X t)))) := fun s =>
    hasSum_sint (fun k => by unfold gterm Ixy; fun_prop)
      (fun k t => gterm_le_one (Ixy_mem s t).1 (Ixy_mem s t).2 k) hs1
      (fun t => hasSum_G (Ixy_mem s t).1 (Ixy_mem s t).2)
  have HS : HasSum (fun k => sint μp μm (fun s => sint μp μm (fun t => gterm (Ixy (X s) (X t)) k)))
      (sint μp μm (fun s => sint μp μm (fun t => G (Ixy (X s) (X t))))) :=
    hasSum_sint (fun k => continuous_sint (by unfold Function.uncurry gterm Ixy; fun_prop))
      (B := fun k => gterm 1 k * tv μp μm)
      (fun k s => abs_sint_le fun t => gterm_le_one (Ixy_mem s t).1 (Ixy_mem s t).2 k)
      (hs1.mul_right _) inner
  have hR : Summable (fun k => momM μp μm (k + 2) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (hs1.mul_left (tv μp μm ^ 2))
    have hm2 : momM μp μm (k + 2) ^ 2 ≤ tv μp μm ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_momM_le _) 2
    simp only [gterm, one_pow]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hm2 (by positivity)
  refine hasSum_le (fun k => ?_) hR.hasSum HS
  have hd : (0 : ℝ) < ((k : ℝ) + 2) * ((k : ℝ) + 1) := by positivity
  have e : sint μp μm (fun s => sint μp μm (fun t => gterm (Ixy (X s) (X t)) k)) =
      sint μp μm (fun s => sint μp μm (fun t => Ixy (X s) (X t) ^ (k + 2))) *
        (1 / (((k : ℝ) + 2) * ((k : ℝ) + 1))) := by
    rw [← sint_mul_const]
    refine sint_congr fun s => ?_
    rw [← sint_mul_const]
    exact sint_congr fun t => by unfold gterm; ring
  rw [e, mul_one_div]
  exact div_le_div_of_nonneg_right (gram_powM (k + 2)) hd.le

/-! ### Step 2: the `φ`-part -/

lemma Acoef_nonneg {b : ℝ} (hb1 : b ≤ 1) (k : ℕ) : 0 ≤ Acoef b k := by
  unfold Acoef
  have : 0 ≤ 1 - b := by linarith
  have : 0 < 2 - b := by linarith
  positivity

lemma Acoef_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (k : ℕ) : Acoef b k ≤ gterm 1 k := by
  unfold Acoef gterm
  rw [one_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : (1 - b) ^ (k + 2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h2 : 1 ≤ (2 - b) ^ (k + 1) := one_le_pow₀ (by linarith)
  rw [div_le_one (by linarith)]
  linarith

lemma summable_abs_Wfull (m : ℕ) : Summable fun n => |Wfull m n| := by
  have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 7) (by norm_num)).mul_left
    (9 * κ ^ (m + 1) / (((m : ℝ) + 2) * ((m : ℝ) + 1)))
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hg
  unfold Wfull
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 2) * ((m : ℝ) + 1))]
  have := tc_abs_le (m + 1) n
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  linarith

theorem phi_partM (h1 : momM μp μm 1 = 0) (h2 : momM μp μm 2 = 0) :
    sint μp μm (fun s => sint μp μm (fun t => X s * X t * φ ((1 - X s) * (1 - X t)))) =
      ∑' m, momM μp μm (m + 3) * ∑' n, Wz m n * momM μp μm (n + 3) := by
  have hs1 := hasSum_G_one.summable
  -- inner expansion in `x_t`, for fixed `b = x_s`
  have inner : ∀ s : I01, HasSum (fun k => X s * Acoef (X s) k * momM μp μm (k + 3))
      (sint μp μm (fun t => X s * X t * φ ((1 - X s) * (1 - X t)))) := by
    intro s
    have H := hasSum_sint (μp := μp) (μm := μm)
      (F := fun k t => X s * Acoef (X s) k * X t ^ (k + 3))
      (g := fun t => X s * X t * (φ ((1 - X t) * (1 - X s)) - ((2 - X s) * log (2 - X s) - (1 - X s)) +
        X t * ((1 - X s) * log (2 - X s))))
      (fun k => by fun_prop) (B := fun k => gterm 1 k)
      (fun k t => by
        rw [abs_mul, abs_mul, abs_of_nonneg (X_nonneg s),
          abs_of_nonneg (Acoef_nonneg (X_le_one s) k), abs_of_nonneg (pow_nonneg (X_nonneg t) _)]
        have := Acoef_le (X_nonneg s) (X_le_one s) k
        have := pow_le_one₀ (X_nonneg t) (X_le_one t) (n := k + 3)
        have := X_le_one s
        have := X_nonneg s
        have := Acoef_nonneg (X_le_one s) k
        have := pow_nonneg (X_nonneg t) (k + 3)
        calc X s * Acoef (X s) k * X t ^ (k + 3) ≤ 1 * Acoef (X s) k * 1 := by gcongr
          _ ≤ gterm 1 k := by linarith)
      hs1
      (fun t => by
        have := (phi_expand (X_nonneg t) (X_le_one t) (X_nonneg s) (X_le_one s)).mul_left
          (X s * X t)
        convert this using 1
        funext k; ring)
    convert H using 1
    · funext k
      unfold momM
      rw [← sint_const_mul]
    · symm
      rw [sint_congr (g := fun t => X s * X t * (φ ((1 - X t) * (1 - X s)) -
          ((2 - X s) * log (2 - X s) - (1 - X s)) + X t * ((1 - X s) * log (2 - X s))))
        (k := fun t => X s * X t * φ ((1 - X s) * (1 - X t)) +
          (-(X s * ((2 - X s) * log (2 - X s) - (1 - X s)))) * X t ^ 1 +
          (X s * ((1 - X s) * log (2 - X s))) * X t ^ 2)
        (fun t => by rw [mul_comm (1 - X t)]; ring),
        sint_add, sint_add, sint_const_mul, sint_const_mul]
      · have e1 : sint μp μm (fun t => X t ^ 1) = 0 := h1
        have e2 : sint μp μm (fun t => X t ^ 2) = 0 := h2
        rw [e1, e2]; ring
      all_goals fun_prop
  -- the coefficient of `M_{m+3}`
  have hcoef : ∀ m, HasSum (fun n => Wz m n * momM μp μm (n + 3))
      (sint μp μm (fun s => X s * Acoef (X s) m)) := by
    intro m
    have H : HasSum (fun n => Wfull m n * momM μp μm (n + 1))
        (sint μp μm (fun s => X s * Acoef (X s) m)) := by
      have := hasSum_sint (μp := μp) (μm := μm) (F := fun n s => Wfull m n * X s ^ (n + 1))
        (g := fun s => X s * Acoef (X s) m) (fun n => by fun_prop) (B := fun n => |Wfull m n|)
        (fun n s => by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (X_nonneg s) _)]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (X_nonneg s) (X_le_one s)))
        (summable_abs_Wfull m)
        (fun s => by
          have := (hasSum_Wfull m (X_nonneg s) (X_le_one s)).mul_left (X s)
          convert this using 1
          · funext n; ring
          · rfl)
      convert this using 1
      funext n
      unfold momM
      rw [sint_const_mul]
    rw [← hasSum_nat_add_iff' 2] at H
    have hz : ∑ i ∈ range 2, Wfull m i * momM μp μm (i + 1) = 0 := by
      simp [sum_range_succ, h1, h2]
    rw [hz, sub_zero] at H
    exact H
  -- assemble
  have HS := hasSum_sint (μp := μp) (μm := μm) (F := fun k s => X s * Acoef (X s) k * momM μp μm (k + 3))
    (fun k => (continuous_X.mul (continuous_Acoef k)).mul continuous_const)
    (B := fun k => gterm 1 k * tv μp μm)
    (fun k s => by
      rw [abs_mul, abs_mul, abs_of_nonneg (X_nonneg s), abs_of_nonneg (Acoef_nonneg (X_le_one s) k)]
      have := Acoef_le (X_nonneg s) (X_le_one s) k
      have := abs_momM_le (μp := μp) (μm := μm) (k + 3)
      have := X_le_one s
      have := X_nonneg s
      have := Acoef_nonneg (X_le_one s) k
      have := gterm_nonneg zero_le_one k
      calc X s * Acoef (X s) k * |momM μp μm (k + 3)| ≤ 1 * gterm 1 k * tv μp μm := by gcongr
        _ = gterm 1 k * tv μp μm := by ring)
    (hs1.mul_right _) inner
  rw [← HS.tsum_eq]
  refine tsum_congr fun m => ?_
  rw [(hcoef m).tsum_eq, sint_mul_const, mul_comm]

/-! ### Assembly -/

lemma R_shiftM (M : ℕ → ℝ) (V : ℝ) (hM : ∀ k, |M k| ≤ V) (h2 : M 2 = 0) :
    ∑' k, M (k + 2) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 1)) = ∑' m, Dz m * M (m + 3) ^ 2 := by
  have hR : Summable (fun k => M (k + 2) ^ 2 / (((k : ℝ) + 2) * ((k : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (hasSum_G_one.summable.mul_left (V ^ 2))
    have hm2 : M (k + 2) ^ 2 ≤ V ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
    simp only [gterm, one_pow]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hm2 (by positivity)
  rw [hR.tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, zero_add, h2]
  norm_num
  refine tsum_congr fun m => ?_
  unfold Dz
  rw [show m + 1 + 2 = m + 3 by ring]
  field_simp
  ring

/-- Liu's constraints give `M_1 = M_2 = 0` in the coordinate `x = 1 - s` -/
lemma moments_of_tangent (hT : IsTangentM μp μm) : momM μp μm 1 = 0 ∧ momM μp μm 2 = 0 := by
  obtain ⟨h0, hs, hf⟩ := hT
  have hX : ∀ s : I01, X s = 1 - (s : ℝ) := fun _ => rfl
  have h1 : momM μp μm 1 = 0 := by
    unfold momM
    rw [sint_congr (k := fun s : I01 => 1 + (-1) * (s : ℝ)) (fun s => by rw [hX]; ring),
      sint_add continuous_const (by fun_prop), sint_const_mul, h0, hs]
    ring
  have hf' : sint μp μm (fun s => f (X s)) = 0 := hf
  have h2 : momM μp μm 2 = 0 := by
    unfold momM
    rw [sint_congr (k := fun s : I01 => X s ^ 1 + (-1) * f (X s)) (fun s => by unfold f; ring),
      sint_add (by fun_prop) (by unfold f; fun_prop), sint_const_mul, hf']
    have : sint μp μm (fun s => X s ^ 1) = 0 := h1
    rw [this]; ring
  exact ⟨h1, h2⟩

/-- `∫ f(x) dμ = M_1 - M_2` -/
lemma sint_fX : sint μp μm (fun s => f (X s)) = momM μp μm 1 - momM μp μm 2 := by
  unfold momM
  rw [sint_congr (k := fun s : I01 => X s ^ 1 + (-1) * X s ^ 2) (fun s => by unfold f; ring),
    sint_add (by fun_prop) (by fun_prop), sint_const_mul]
  ring

/-- **Liu's PSD hypothesis for finite signed measures** `μ = μp - μm` on `[0,1]`. -/
theorem negFormM_nonneg (hT : IsTangentM μp μm) : 0 ≤ negFormM μp μm := by
  obtain ⟨h1, h2⟩ := moments_of_tangent hT
  have hf' : sint μp μm (fun s => f (X s)) = 0 := by rw [sint_fX, h1, h2]; ring
  rw [negFormM_split h1 hf', phi_partM h1 h2]
  have hg := gram_geM (μp := μp) (μm := μm)
  rw [R_shiftM (momM μp μm) (tv μp μm) abs_momM_le h2] at hg
  have hinf := inf_form_nonneg (fun m => momM μp μm (m + 3)) (tv μp μm) (fun m => abs_momM_le _)
  linarith

/-- **Liu's positive-semidefiniteness hypothesis** (arXiv:2306.08824v1, Section V-A), for all
finite signed Borel measures on `[0,1]` written as `μp - μm`: proved. -/
theorem psd_hypothesis_measure : PSDHypothesisMeasure := fun _ _ _ _ hT => negFormM_nonneg hT


/-! ### Product-measure form of the double integral -/

/-- the kernel `h(Π_{s,t}(0,0))` on `[0,1]²` -/
def Kh (z : I01 × I01) : ℝ := h (Pi00 z.1 z.2)

lemma continuous_Kh : Continuous Kh := by unfold Kh Pi00; fun_prop

/-- the iterated integral in `negFormM` is the integral of `h(Π)` against the product signed
measure `(μp - μm) ⊗ (μp - μm) = μp⊗μp - μp⊗μm - μm⊗μp + μm⊗μm` -/
theorem negFormM_eq_prod :
    negFormM μp μm = -((∫ z, Kh z ∂μp.prod μp) - (∫ z, Kh z ∂μp.prod μm) -
      (∫ z, Kh z ∂μm.prod μp) + ∫ z, Kh z ∂μm.prod μm) := by
  have hi : ∀ (μ ν : Measure I01) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∫ z, Kh z ∂μ.prod ν = ∫ s, ∫ t, h (Pi00 s t) ∂ν ∂μ := fun μ ν _ _ =>
    integral_prod _ (integrable_of_continuous continuous_Kh)
  have hc : ∀ (ν : Measure I01) [IsFiniteMeasure ν], Continuous fun s : I01 => ∫ t, h (Pi00 s t) ∂ν := by
    intro ν _
    have := continuous_parametric_integral_of_continuous (μ := ν)
      (f := fun s t : I01 => h (Pi00 s t)) (by unfold Function.uncurry Pi00; fun_prop) isCompact_univ
    simpa only [Measure.restrict_univ] using this
  rw [hi, hi, hi, hi]
  unfold negFormM sint
  rw [integral_sub (integrable_of_continuous (hc μp)) (integrable_of_continuous (hc μm)),
    integral_sub (integrable_of_continuous (hc μp)) (integrable_of_continuous (hc μm))]
  ring

/-! ### Finite signed measures (Jordan decomposition) -/

/-- **Liu's positive-semidefiniteness hypothesis for every finite signed Borel measure `σ` on
`[0,1]`**, with `∫ g dσ := ∫ g dσ⁺ - ∫ g dσ⁻` for the Jordan decomposition `σ = σ⁺ - σ⁻`. -/
theorem psd_hypothesis_signed (σ : SignedMeasure I01) :
    IsTangentM σ.toJordanDecomposition.posPart σ.toJordanDecomposition.negPart →
      0 ≤ negFormM σ.toJordanDecomposition.posPart σ.toJordanDecomposition.negPart :=
  psd_hypothesis_measure _ _

/-- the Jordan parts recover `σ`, so `∫ 1 dσ = σ([0,1])` in the sense used above -/
lemma sint_one_signed (σ : SignedMeasure I01) :
    sint σ.toJordanDecomposition.posPart σ.toJordanDecomposition.negPart (fun _ => 1) =
      σ Set.univ := by
  conv_rhs => rw [← σ.toSignedMeasure_toJordanDecomposition]
  unfold sint
  simp [JordanDecomposition.toSignedMeasure]

/-! ### Finitely supported measures: the statement of `Liu.Defs` as a special case -/

/-- `Σ_i max(c_i, 0) δ_{s_i}` -/
def posAtoms {ι : Type*} [Fintype ι] (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (c : ι → ℝ) :
    Measure I01 :=
  ∑ i, (c i).toNNReal • Measure.dirac (⟨s i, hs i⟩ : I01)

instance {ι : Type*} [Fintype ι] (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (c : ι → ℝ) :
    IsFiniteMeasure (posAtoms s hs c) := by
  unfold posAtoms; infer_instance

lemma integral_posAtoms {ι : Type*} [Fintype ι] (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (c : ι → ℝ) {g : I01 → ℝ} (hg : Continuous g) :
    ∫ x, g x ∂posAtoms s hs c = ∑ i, max (c i) 0 * g ⟨s i, hs i⟩ := by
  unfold posAtoms
  rw [integral_finsetSum_measure fun i _ => integrable_of_continuous hg]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, Real.coe_toNNReal', smul_eq_mul]

lemma sint_atoms {ι : Type*} [Fintype ι] (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (c : ι → ℝ)
    {g : I01 → ℝ} (hg : Continuous g) :
    sint (posAtoms s hs c) (posAtoms s hs (-c)) g = ∑ i, c i * g ⟨s i, hs i⟩ := by
  unfold sint
  rw [integral_posAtoms s hs c hg, integral_posAtoms s hs (-c) hg, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.neg_apply]
  rcases le_total 0 (c i) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- `negFormM` of `Σ c_i δ_{s_i}` is the finite form `negForm s c` -/
lemma negFormM_atoms {ι : Type*} [Fintype ι] (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (c : ι → ℝ) : negFormM (posAtoms s hs c) (posAtoms s hs (-c)) = negForm s c := by
  have hin : ∀ x : I01, sint (posAtoms s hs c) (posAtoms s hs (-c)) (fun t => h (Pi00 x t)) =
      ∑ j, c j * h (Pi00 x (s j)) := fun x => sint_atoms s hs c (by unfold Pi00; fun_prop)
  have key : negFormM (posAtoms s hs c) (posAtoms s hs (-c)) = negForm s c := by
    unfold negFormM negForm
    rw [sint_atoms s hs c (g := fun x : I01 =>
      sint (posAtoms s hs c) (posAtoms s hs (-c)) (fun t => h (Pi00 x t)))
      (continuous_sint (by unfold Function.uncurry Pi00; fun_prop))]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [hin, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  exact key

/-- the finitely supported statement `PSDHypothesis` follows from the measure statement -/
theorem psdHypothesis_of_measure (H : PSDHypothesisMeasure) : PSDHypothesis := by
  intro ι _ s c hT
  obtain ⟨hs, h0, h1, h2⟩ := hT
  have hT' : IsTangentM (posAtoms s hs c) (posAtoms s hs (-c)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [sint_atoms s hs c continuous_const]; simpa using h0
    · rw [sint_atoms s hs c continuous_subtype_val]; exact h1
    · rw [sint_atoms s hs c (by fun_prop)]; exact h2
  rw [← negFormM_atoms s hs c]
  exact H _ _ hT'

/-- the finitely supported statement, rederived through general measures -/
theorem psd_hypothesis' : PSDHypothesis := psdHypothesis_of_measure psd_hypothesis_measure

end

end Liu
