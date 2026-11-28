import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Liu's positive-semidefiniteness hypothesis: the statement

J. Liu, *Improving the Lower Bound for the Union-closed Sets Conjecture via Conditionally IID
Coupling*, arXiv:2306.08824v1.

* Example 5: `Π_{s,t}(0,0) = s̄ t̄ + f(s̄) f(t̄)`.
* Section V: the instance `f(x) = x x̄` (Lemma 11's `f(x) = l x p(x)` with `l = 1`, `p(x) = 1 - x`).
* Section V-A (the hypothesis): the quadratic form `μ ↦ -∫∫ h(Π_{s,t}(0,0)) μ(ds) μ(dt)` is positive
  semidefinite on the codimension-2 subspace specified by (48)–(49), i.e. on signed measures `μ` with
  `∫ dμ = 0`, `∫ s dμ = 0`, `∫ f(s̄) dμ = 0`
  (the tangent space of `{probability measures with E S = c, E f(S̄) = d}`).

Here the measure is finitely supported: `μ = Σ_i c_i δ_{s_i}`.  `log` is the natural logarithm;
Mathlib's convention `log 0 = 0` makes `h` the continuous extension of the binary entropy to `[0,1]`.
-/

namespace Liu
open Real Finset

noncomputable section

/-- binary entropy in nats -/
def h (t : ℝ) : ℝ := -t * log t - (1 - t) * log (1 - t)

/-- Liu's `f` for `l = 1`, `p(x) = 1 - x` -/
def f (x : ℝ) : ℝ := x * (1 - x)

/-- Liu's Example 5: `Π_{s,t}(0,0) = s̄ t̄ + f(s̄) f(t̄)` -/
def Pi00 (s t : ℝ) : ℝ := (1 - s) * (1 - t) + f (1 - s) * f (1 - t)

/-- `-∫∫ h(Π_{s,t}(0,0)) μ(ds) μ(dt)` for `μ = Σ_i c_i δ_{s_i}` -/
def negForm {ι : Type*} [Fintype ι] (s c : ι → ℝ) : ℝ :=
  -∑ i, ∑ j, c i * c j * h (Pi00 (s i) (s j))

/-- `μ = Σ_i c_i δ_{s_i}` lives on `[0,1]` and lies in the subspace of (48)–(49):
`∫ dμ = 0`, `∫ s dμ = 0`, `∫ f(s̄) dμ = 0`. -/
def IsTangent {ι : Type*} [Fintype ι] (s c : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧ ∑ i, c i = 0 ∧ ∑ i, c i * s i = 0 ∧ ∑ i, c i * f (1 - s i) = 0

/-- **Liu's positive-semidefiniteness hypothesis** (Section V-A), for finitely supported measures. -/
def PSDHypothesis : Prop :=
  ∀ (ι : Type) [Fintype ι] (s c : ι → ℝ), IsTangent s c → 0 ≤ negForm s c

/-- Lemma 11's functional `P ↦ ∫∫ h(Π_{s,t}(0,0)) P(ds) P(dt)` for `P = Σ_i p_i δ_{s_i}` -/
def Phi {ι : Type*} [Fintype ι] (s p : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * p j * h (Pi00 (s i) (s j))

/-- `p` is a probability vector -/
def IsProb {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

end

end Liu
