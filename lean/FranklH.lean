/-
Entropy step of the Gilmer / Chase–Lovett argument, for arbitrary laws on `2^α`.

A two-variable binary-entropy inequality `TwoVar K : K (x h(y) + y h(x)) ≤ h(x y)` on `[0,1]²`
gives hypothesis `E α c` of `FranklG` whenever `1 ≤ 2 K (1 - c)`, using the independent coupling.

Plan of the file.

* `psi u v = η u + η v - η (u + v)` is the entropy created by splitting a mass `u + v` in two.
  It is an infimum of linear functions: `psi u v ≤ u log ((a + b) / a) + v log ((a + b) / b)`
  for every `(a, b)`, with equality at `(a, b) = (u, v)` (`psi_le_linear`, `psi_eq_linear`).
  This is the log-sum inequality in the form used here.
* Removing one element `a` from a random set splits the entropy as
  `ent P = ent (proj a P) + condEnt a P` (`ent_eq_proj_add_condEnt`), where `condEnt a P` is a
  sum of `psi` terms over the sets that avoid `a`.
* Sums against the laws `proj a P` and `unionLaw π` are computed by test functions
  (`sum_proj_mul`, `FranklG.sum_unionLaw_mul`); this gives `proj_unionLaw` and the splitting
  `sum_unionLaw_split`, with no computation of fibres.
* `condEnt_unionLaw_ge` is the one-coordinate inequality and `main_ind` the induction.
-/
import FranklG

open Finset

namespace FranklH

open FranklG

/-! ### The function `ψ` -/

/-- `ψ(u, v) = η(u) + η(v) - η(u + v)`: the entropy gained by splitting mass `u + v` into
`u` and `v`. -/
noncomputable def psi (u v : ℝ) : ℝ := eta u + eta v - eta (u + v)

/-- `ψ` written as a linear form in `(u, v)` whose coefficients depend on `(u, v)`. -/
theorem psi_eq_linear (u v : ℝ) :
    psi u v = u * (Real.log (u + v) - Real.log u) + v * (Real.log (u + v) - Real.log v) := by
  unfold psi eta
  ring

/-- `ψ` is nonnegative on the quadrant. -/
theorem psi_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ psi u v := by
  have key : ∀ {w t : ℝ}, 0 ≤ w → w ≤ t → 0 ≤ w * (Real.log t - Real.log w) := by
    intro w t hw hwt
    rcases hw.eq_or_lt with rfl | hw'
    · simp
    · exact mul_nonneg hw (sub_nonneg.2 (Real.log_le_log hw' hwt))
  rw [psi_eq_linear]
  exact add_nonneg (key hu (by linarith)) (key hv (by linarith))

/-- **Log-sum inequality, variational form.**  The linear form attached to `(a, b)` dominates
`ψ` at every point `(u, v)` that is absolutely continuous with respect to `(a, b)`.  Together
with `psi_eq_linear` this says that `ψ` is concave and positively homogeneous. -/
theorem psi_le_linear {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hua : a = 0 → u = 0) (hvb : b = 0 → v = 0) :
    psi u v ≤ u * (Real.log (a + b) - Real.log a) + v * (Real.log (a + b) - Real.log b) := by
  rcases (add_nonneg hu hv).eq_or_lt with h | huv
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, psi, eta]
  have hab : 0 < a + b := by
    rcases (add_nonneg ha hb).eq_or_lt with h | h
    · have hu0 := hua (by linarith)
      have hv0 := hvb (by linarith)
      linarith
    · exact h
  -- compare `(u, v)` with `(a s, b s)`, which has the same total mass
  obtain ⟨s, hs⟩ : ∃ s, s = (u + v) / (a + b) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ div_pos huv hab
  have hlogs : Real.log s = Real.log (u + v) - Real.log (a + b) := by
    rw [hs, Real.log_div huv.ne' hab.ne']
  have key : ∀ {w d : ℝ}, 0 ≤ w → 0 ≤ d → (d = 0 → w = 0) →
      eta w + w * (Real.log d + Real.log (u + v) - Real.log (a + b)) ≤ d * s - w := by
    intro w d hw hd hwd
    have h := eta_add_mul_log_le hw (mul_nonneg hd hs0.le) (fun hw' =>
      mul_pos (lt_of_le_of_ne hd fun h0 => hw'.ne' (hwd h0.symm)) hs0)
    rcases hw.eq_or_lt with rfl | hw'
    · simpa [eta] using h
    · have hd' : d ≠ 0 := fun h0 => hw'.ne' (hwd h0)
      rw [Real.log_mul hd' hs0.ne', hlogs] at h
      linarith
  have h1 := key hu ha hua
  have h2 := key hv hb hvb
  have hsum : a * s + b * s = u + v := by
    rw [hs]
    field_simp
  have hsplit : eta (u + v) = -((u + v) * Real.log (u + v)) := rfl
  rw [psi, hsplit]
  linarith

/-- `w log (w / t) = w log w - w log t`, also at `w = 0`. -/
theorem mul_log_div {w t : ℝ} (hw : 0 ≤ w) (ht : 0 < t) :
    w * Real.log (w / t) = w * Real.log w - w * Real.log t := by
  rcases hw.eq_or_lt with rfl | hw'
  · simp
  · rw [Real.log_div hw'.ne' ht.ne']
    ring

/-- Homogeneity: `ψ(u, v) = (u + v) h(u / (u + v))`. -/
theorem psi_eq_bin {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : 0 < u + v) :
    psi u v = (u + v) * bin (u / (u + v)) := by
  have e : 1 - u / (u + v) = v / (u + v) := by
    rw [one_sub_div h.ne', add_sub_cancel_left]
  have k1 : (u + v) * (u / (u + v) * Real.log (u / (u + v)))
      = u * Real.log u - u * Real.log (u + v) := by
    rw [← mul_log_div hu h]
    field_simp
  have k2 : (u + v) * (v / (u + v) * Real.log (v / (u + v)))
      = v * Real.log v - v * Real.log (u + v) := by
    rw [← mul_log_div hv h]
    field_simp
  unfold psi bin eta
  rw [e]
  linear_combination k1 + k2

/-! ### The two-variable inequality -/

/-- The two-variable entropy inequality with constant `K`:
`K (x h(y) + y h(x)) ≤ h(x y)` on the unit square. -/
def TwoVar (K : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → K * (x * bin y + y * bin x) ≤ bin (x * y)

/-- `TwoVar K` in homogeneous coordinates.  For independent bits that are `0` with masses
`p0`, `q0` and `1` with masses `p1`, `q1`, the bit "both are `0`" has masses
`p0 q0` and `p0 q1 + p1 q0 + p1 q1`. -/
theorem pair_ineq {K : ℝ} (h2 : TwoVar K) {p0 p1 q0 q1 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1) :
    K * (p0 * psi q0 q1 + q0 * psi p0 p1) ≤ psi (p0 * q0) (p0 * q1 + p1 * q0 + p1 * q1) := by
  rcases (add_nonneg hp0 hp1).eq_or_lt with hp | hp
  · have e0 : p0 = 0 := by linarith
    have e1 : p1 = 0 := by linarith
    simp [e0, e1, psi, eta]
  rcases (add_nonneg hq0 hq1).eq_or_lt with hq | hq
  · have e0 : q0 = 0 := by linarith
    have e1 : q1 = 0 := by linarith
    simp [e0, e1, psi, eta]
  have hpq : 0 < p0 * q0 + (p0 * q1 + p1 * q0 + p1 * q1) := by
    have := mul_pos hp hq
    linarith
  obtain ⟨x, hx⟩ : ∃ x, x = p0 / (p0 + p1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = q0 / (q0 + q1) := ⟨_, rfl⟩
  have ex : (p0 + p1) * x = p0 := by
    rw [hx]
    field_simp
  have ey : (q0 + q1) * y = q0 := by
    rw [hy]
    field_simp
  have exy : p0 * q0 / (p0 * q0 + (p0 * q1 + p1 * q0 + p1 * q1)) = x * y := by
    rw [hx, hy, div_mul_div_comm]
    congr 1
    ring
  have hx0 : 0 ≤ x := hx ▸ div_nonneg hp0 hp.le
  have hx1 : x ≤ 1 := hx ▸ (div_le_one hp).2 (by linarith)
  have hy0 : 0 ≤ y := hy ▸ div_nonneg hq0 hq.le
  have hy1 : y ≤ 1 := hy ▸ (div_le_one hq).2 (by linarith)
  have hmul := mul_le_mul_of_nonneg_left (h2 x y hx0 hx1 hy0 hy1) (mul_pos hp hq).le
  rw [psi_eq_bin hq0 hq1 hq, psi_eq_bin hp0 hp1 hp,
    psi_eq_bin (mul_nonneg hp0 hq0) (by positivity) hpq, exy, ← hx, ← hy]
  calc K * (p0 * ((q0 + q1) * bin y) + q0 * ((p0 + p1) * bin x))
      = (p0 + p1) * (q0 + q1) * (K * (x * bin y + y * bin x)) := by
        linear_combination (-(K * (q0 + q1) * bin y)) * ex - (K * (p0 + p1) * bin x) * ey
    _ ≤ (p0 + p1) * (q0 + q1) * bin (x * y) := hmul
    _ = (p0 * q0 + (p0 * q1 + p1 * q0 + p1 * q1)) * bin (x * y) := by ring

/-! ### Removing one element from a random set -/

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Probability that the random set does not contain `x`. -/
noncomputable def com (P : Finset α → ℝ) (x : α) : ℝ := ∑ S with x ∉ S, P S

/-- Law of `A \ {a}` when `A` has law `P`. -/
noncomputable def proj (a : α) (P : Finset α → ℝ) : Finset α → ℝ :=
  fun A => if a ∈ A then 0 else P A + P (insert a A)

/-- Independent coupling of `P` and `Q`. -/
noncomputable def tens (P Q : Finset α → ℝ) : Finset α × Finset α → ℝ :=
  fun ab => P ab.1 * Q ab.2

/-- `P` vanishes outside the subsets of `s`. -/
def Supp (s : Finset α) (P : Finset α → ℝ) : Prop := ∀ A, ¬ A ⊆ s → P A = 0

/-- Entropy of the bit `a ∈ A` given `A \ {a}`, when `A` has law `P`. -/
noncomputable def condEnt (a : α) (P : Finset α → ℝ) : ℝ :=
  ∑ S with a ∉ S, psi (P S) (P (insert a S))

/-- A sum over all subsets, grouped as pairs `{S, S ∪ {a}}` with `a ∉ S`. -/
theorem sum_split (a : α) (f : Finset α → ℝ) :
    ∑ S, f S = ∑ S with a ∉ S, (f S + f (insert a S)) := by
  have hbij : ∑ S with a ∈ S, f S = ∑ S with a ∉ S, f (insert a S) :=
    sum_nbij' (fun S => S.erase a) (fun S => insert a S)
      (by simp) (by simp) (fun S hS => insert_erase (by simpa using hS))
      (fun S hS => erase_insert (by simpa using hS))
      (fun S hS => by rw [insert_erase (by simpa using hS)])
  rw [sum_add_distrib, ← hbij, add_comm, sum_filter_add_sum_filter_not]

/-- A sum over all pairs of subsets, grouped according to the traces off `a`. -/
theorem sum_prod_split (a : α) (G : Finset α × Finset α → ℝ) :
    ∑ ab, G ab = ∑ A with a ∉ A, ∑ B with a ∉ B,
      (G (A, B) + G (A, insert a B) + G (insert a A, B) + G (insert a A, insert a B)) := by
  rw [Fintype.sum_prod_type, sum_split a]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_split a (fun B => G (A, B)), sum_split a (fun B => G (insert a A, B)),
    ← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  ring

/-- Missing and containing `x` are complementary events. -/
theorem com_add_marg (P : Finset α → ℝ) (x : α) : com P x + marg α P x = ∑ S, P S := by
  rw [com, marg, add_comm, sum_filter_add_sum_filter_not]

/-- `condEnt` is nonnegative for nonnegative `P`. -/
theorem condEnt_nonneg {P : Finset α → ℝ} (hP : ∀ S, 0 ≤ P S) (a : α) : 0 ≤ condEnt a P :=
  sum_nonneg fun S _ => psi_nonneg (hP S) (hP _)

/-- **Chain rule** for the coordinate `a`: `H(A) = H(A \ {a}) + H(1_{a ∈ A} | A \ {a})`. -/
theorem ent_eq_proj_add_condEnt (a : α) (P : Finset α → ℝ) :
    ent α P = ent α (proj a P) + condEnt a P := by
  have h : ent α (proj a P) = ∑ S with a ∉ S, eta (P S + P (insert a S)) := by
    rw [ent, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : a ∈ S <;> simp [proj, hS, eta]
  rw [h, ent, sum_split a, condEnt, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [psi]
  ring

/-- Integration against `proj a P`: `∑_T (proj a P T) g(T) = ∑_S P(S) g(S \ {a})` for every test
function `g`. -/
theorem sum_proj_mul (a : α) (P g : Finset α → ℝ) :
    ∑ T, proj a P T * g T = ∑ S, P S * g (S.erase a) := by
  calc ∑ T, proj a P T * g T
      = ∑ T, if a ∉ T then (P T + P (insert a T)) * g T else 0 :=
        sum_congr rfl fun T _ => by by_cases hT : a ∈ T <;> simp [proj, hT]
    _ = ∑ T with a ∉ T, (P T + P (insert a T)) * g T := (sum_filter _ _).symm
    _ = ∑ S with a ∉ S, (P S * g (S.erase a) + P (insert a S) * g ((insert a S).erase a)) :=
        sum_congr rfl fun S hS => by
          have h : a ∉ S := by simpa using hS
          rw [erase_insert h, erase_eq_of_notMem h]
          ring
    _ = ∑ S, P S * g (S.erase a) := (sum_split a fun S => P S * g (S.erase a)).symm

omit [Fintype α] in
/-- `proj a P` is nonnegative when `P` is. -/
theorem proj_nonneg {a : α} {P : Finset α → ℝ} (hP : ∀ S, 0 ≤ P S) (S : Finset α) :
    0 ≤ proj a P S := by
  unfold proj
  split_ifs
  · exact le_rfl
  · exact add_nonneg (hP _) (hP _)

/-- `proj a P` is a probability law when `P` is. -/
theorem isDist_proj (a : α) {P : Finset α → ℝ} (hP : IsDist α P) : IsDist α (proj a P) :=
  ⟨proj_nonneg hP.1, by simpa [hP.2] using sum_proj_mul a P fun _ => 1⟩

omit [Fintype α] in
/-- Removing `a` from a random subset of `s ∪ {a}` gives a random subset of `s`. -/
theorem supp_proj {a : α} {s : Finset α} {P : Finset α → ℝ} (hs : Supp (insert a s) P) :
    Supp s (proj a P) := by
  intro A hA
  unfold proj
  split_ifs with ha
  · rfl
  · have h1 : ¬ A ⊆ insert a s := fun h => hA ((subset_insert_iff_of_notMem ha).1 h)
    have h2 : ¬ insert a A ⊆ insert a s := fun h => h1 ((subset_insert a A).trans h)
    rw [hs A h1, hs _ h2, add_zero]

/-- Removing `a` does not change the probability of missing another element `x`. -/
theorem com_proj {a x : α} (hxa : x ≠ a) (P : Finset α → ℝ) : com (proj a P) x = com P x := by
  have h := sum_proj_mul a P fun S => if x ∈ S then 0 else 1
  simpa [com, sum_filter, mem_erase, hxa] using h

/-- Integration against the independent coupling of two projected laws. -/
theorem sum_tens_proj (a : α) (P Q : Finset α → ℝ) (G : Finset α × Finset α → ℝ) :
    ∑ ab, tens (proj a P) (proj a Q) ab * G ab
      = ∑ ab, tens P Q ab * G (ab.1.erase a, ab.2.erase a) := by
  simp only [tens, Fintype.sum_prod_type, mul_assoc, ← mul_sum]
  refine (sum_proj_mul a P fun A => ∑ B, proj a Q B * G (A, B)).trans ?_
  refine sum_congr rfl fun A _ => ?_
  congr 1
  exact sum_proj_mul a Q fun B => G (A.erase a, B)

/-- Removing `a` commutes with the union of independent sets, because
`(A ∪ B) \ {a} = (A \ {a}) ∪ (B \ {a})`. -/
theorem proj_unionLaw (a : α) (P Q : Finset α → ℝ) :
    proj a (unionLaw α (tens P Q)) = unionLaw α (tens (proj a P) (proj a Q)) := by
  funext T₀
  calc proj a (unionLaw α (tens P Q)) T₀
      = ∑ T, proj a (unionLaw α (tens P Q)) T * (if T = T₀ then 1 else 0) := by simp
    _ = ∑ S, unionLaw α (tens P Q) S * (if S.erase a = T₀ then 1 else 0) :=
        sum_proj_mul a _ fun T => if T = T₀ then 1 else 0
    _ = ∑ ab, tens P Q ab * (if (ab.1 ∪ ab.2).erase a = T₀ then 1 else 0) :=
        sum_unionLaw_mul α _ fun S => if S.erase a = T₀ then 1 else 0
    _ = ∑ ab, tens P Q ab * (if ab.1.erase a ∪ ab.2.erase a = T₀ then 1 else 0) := by
        simp only [erase_union_distrib]
    _ = ∑ ab, tens (proj a P) (proj a Q) ab * (if ab.1 ∪ ab.2 = T₀ then 1 else 0) :=
        (sum_tens_proj a P Q fun ab => if ab.1 ∪ ab.2 = T₀ then 1 else 0).symm
    _ = ∑ T, unionLaw α (tens (proj a P) (proj a Q)) T * (if T = T₀ then 1 else 0) :=
        (sum_unionLaw_mul α _ fun T => if T = T₀ then 1 else 0).symm
    _ = unionLaw α (tens (proj a P) (proj a Q)) T₀ := by simp

/-- The union of two independent random sets has a probability law. -/
theorem isDist_unionLaw_tens {P Q : Finset α → ℝ} (hP : IsDist α P) (hQ : IsDist α Q) :
    IsDist α (unionLaw α (tens P Q)) := by
  refine ⟨fun T => sum_nonneg fun ab _ => mul_nonneg (hP.1 _) (hQ.1 _), ?_⟩
  have h := sum_unionLaw_mul α (tens P Q) fun _ => 1
  simp only [mul_one] at h
  rw [h, Fintype.sum_prod_type]
  simp only [tens, ← mul_sum, hP.2, hQ.2, mul_one]

/-- A law carried by the subsets of `∅` is a point mass and has entropy `0`. -/
theorem ent_eq_zero_of_supp_empty {P : Finset α → ℝ} (hP : IsDist α P) (hs : Supp ∅ P) :
    ent α P = 0 := by
  have h0 : ∀ S, S ≠ ∅ → P S = 0 := fun S hS => hs S fun h => hS (subset_empty.1 h)
  have h1 : P ∅ = 1 := by
    rw [← hP.2]
    exact (sum_eq_single ∅ (fun S _ hS => h0 S hS) fun h => absurd (mem_univ _) h).symm
  refine sum_eq_zero fun S _ => ?_
  by_cases hS : S = ∅
  · simp [hS, h1, eta]
  · simp [h0 S hS, eta]

/-! ### The one-coordinate inequality -/

/-- For test functions `lo`, `hi` on the sets avoiding `a`, the pairing of the union law with
`lo` on `T` and `hi` on `T ∪ {a}` is computed on pairs `(A, B)` of sets avoiding `a`: the pair
`(A, B)` itself is paired with `lo (A ∪ B)`, and the three other pairs with the same traces are
paired with `hi (A ∪ B)`. -/
theorem sum_unionLaw_split (a : α) (P Q lo hi : Finset α → ℝ) :
    ∑ T with a ∉ T,
        (unionLaw α (tens P Q) T * lo T + unionLaw α (tens P Q) (insert a T) * hi T)
      = ∑ A with a ∉ A, ∑ B with a ∉ B,
          (P A * Q B * lo (A ∪ B)
            + (P A * Q (insert a B) + P (insert a A) * Q B + P (insert a A) * Q (insert a B))
              * hi (A ∪ B)) := by
  have hT : ∑ T with a ∉ T,
        (unionLaw α (tens P Q) T * lo T + unionLaw α (tens P Q) (insert a T) * hi T)
      = ∑ T, unionLaw α (tens P Q) T * (if a ∈ T then hi (T.erase a) else lo T) := by
    rw [sum_split a]
    refine sum_congr rfl fun T hT => ?_
    have h : a ∉ T := by simpa using hT
    simp [h]
  rw [hT, sum_unionLaw_mul, sum_prod_split a]
  refine sum_congr rfl fun A hA => sum_congr rfl fun B hB => ?_
  have hA' : a ∉ A := by simpa using hA
  have hB' : a ∉ B := by simpa using hB
  have hAB : a ∉ A ∪ B := by simp [hA', hB']
  simp only [tens, union_insert, insert_union, insert_idem, mem_insert_self, ↓reduceIte,
    erase_insert hAB, hAB]
  ring

/-- **One-coordinate inequality.**  For independent `A ∼ P`, `B ∼ Q` that both miss `a` with
probability at least `p`, the conditional entropy of the bit `a ∈ A ∪ B` is at least
`K p` times the sum of the conditional entropies of the bits `a ∈ A` and `a ∈ B`.

The bit of the union is first made finer by conditioning on both traces `(A \ {a}, B \ {a})`
instead of `(A ∪ B) \ {a}` (`psi_le_linear`), then `pair_ineq` is applied to each pair. -/
theorem condEnt_unionLaw_ge {K p : ℝ} (hK : 0 ≤ K) (h2 : TwoVar K) (a : α)
    {P Q : Finset α → ℝ} (hP : ∀ S, 0 ≤ P S) (hQ : ∀ S, 0 ≤ Q S)
    (hpP : p ≤ com P a) (hpQ : p ≤ com Q a) :
    K * p * (condEnt a P + condEnt a Q) ≤ condEnt a (unionLaw α (tens P Q)) := by
  have hπ : ∀ ab, 0 ≤ tens P Q ab := fun ab => mul_nonneg (hP _) (hQ _)
  have hU : ∀ T, 0 ≤ unionLaw α (tens P Q) T := fun T => sum_nonneg fun ab _ => hπ ab
  have hzero : ∀ A B T, A ∪ B = T → unionLaw α (tens P Q) T = 0 → P A * Q B = 0 :=
    fun A B T hT h => (sum_eq_zero_iff_of_nonneg fun ab _ => hπ ab).1 h (A, B)
      (mem_filter.2 ⟨mem_univ _, hT⟩)
  calc K * p * (condEnt a P + condEnt a Q)
      ≤ K * (com P a * condEnt a Q + com Q a * condEnt a P) := by
        have h1 := mul_le_mul_of_nonneg_right hpP (condEnt_nonneg hQ a)
        have h2 := mul_le_mul_of_nonneg_right hpQ (condEnt_nonneg hP a)
        have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK
        linarith
    _ = ∑ A with a ∉ A, ∑ B with a ∉ B,
          K * (P A * psi (Q B) (Q (insert a B)) + Q B * psi (P A) (P (insert a A))) := by
        have inner : ∀ A : Finset α, ∑ B with a ∉ B,
            K * (P A * psi (Q B) (Q (insert a B)) + Q B * psi (P A) (P (insert a A)))
            = K * (P A * condEnt a Q + com Q a * psi (P A) (P (insert a A))) := by
          intro A
          rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul]
          rfl
        rw [sum_congr rfl fun A _ => inner A, ← mul_sum, sum_add_distrib, ← sum_mul, ← mul_sum]
        rfl
    _ ≤ ∑ A with a ∉ A, ∑ B with a ∉ B, psi (P A * Q B)
          (P A * Q (insert a B) + P (insert a A) * Q B + P (insert a A) * Q (insert a B)) :=
        sum_le_sum fun A _ => sum_le_sum fun B _ => pair_ineq h2 (hP _) (hP _) (hQ _) (hQ _)
    _ ≤ ∑ A with a ∉ A, ∑ B with a ∉ B,
          (P A * Q B * (Real.log (unionLaw α (tens P Q) (A ∪ B)
              + unionLaw α (tens P Q) (insert a (A ∪ B)))
              - Real.log (unionLaw α (tens P Q) (A ∪ B)))
            + (P A * Q (insert a B) + P (insert a A) * Q B + P (insert a A) * Q (insert a B))
              * (Real.log (unionLaw α (tens P Q) (A ∪ B)
                + unionLaw α (tens P Q) (insert a (A ∪ B)))
                - Real.log (unionLaw α (tens P Q) (insert a (A ∪ B))))) := by
        refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
        refine psi_le_linear (mul_nonneg (hP _) (hQ _))
          (add_nonneg (add_nonneg (mul_nonneg (hP _) (hQ _)) (mul_nonneg (hP _) (hQ _)))
            (mul_nonneg (hP _) (hQ _)))
          (hU _) (hU _) (hzero A B _ rfl) fun h0 => ?_
        rw [hzero A (insert a B) _ (union_insert _ _ _) h0,
          hzero (insert a A) B _ (insert_union _ _ _) h0,
          hzero (insert a A) (insert a B) _ (by simp) h0]
        simp
    _ = condEnt a (unionLaw α (tens P Q)) := by
        rw [← sum_unionLaw_split a P Q
          (fun T => Real.log (unionLaw α (tens P Q) T + unionLaw α (tens P Q) (insert a T))
            - Real.log (unionLaw α (tens P Q) T))
          (fun T => Real.log (unionLaw α (tens P Q) T + unionLaw α (tens P Q) (insert a T))
            - Real.log (unionLaw α (tens P Q) (insert a T)))]
        exact sum_congr rfl fun T _ => (psi_eq_linear _ _).symm

/-! ### The entropy inequality and its consequences -/

/-- **Main inequality** (Chase–Lovett Claim 4.1 for arbitrary laws): if `P` and `Q` are laws on
the subsets of `s` and every element of `s` is missed with probability at least `p` by both,
then `H(A ∪ B) ≥ K p (H(A) + H(B))` for independent `A ∼ P`, `B ∼ Q`.

Induction on `s`: the chain rule splits each of the three entropies at the new element `a`;
the projected parts are handled by the induction hypothesis (`proj_unionLaw`) and the
conditional parts by `condEnt_unionLaw_ge`. -/
theorem main_ind {K p : ℝ} (hK : 0 ≤ K) (h2 : TwoVar K) (s : Finset α) :
    ∀ P Q : Finset α → ℝ, IsDist α P → IsDist α Q → Supp s P → Supp s Q →
      (∀ x ∈ s, p ≤ com P x) → (∀ x ∈ s, p ≤ com Q x) →
      K * p * (ent α P + ent α Q) ≤ ent α (unionLaw α (tens P Q)) := by
  induction s using Finset.induction_on with
  | empty =>
    intro P Q hP hQ sP sQ _ _
    rw [ent_eq_zero_of_supp_empty hP sP, ent_eq_zero_of_supp_empty hQ sQ, add_zero, mul_zero]
    exact ent_nonneg α (isDist_unionLaw_tens hP hQ)
  | insert a s ha ih =>
    intro P Q hP hQ sP sQ cP cQ
    have hne : ∀ x ∈ s, x ≠ a := fun x hx hxa => ha (hxa ▸ hx)
    have hrest := ih (proj a P) (proj a Q) (isDist_proj a hP) (isDist_proj a hQ)
      (supp_proj sP) (supp_proj sQ)
      (fun x hx => (com_proj (hne x hx) P).symm ▸ cP x (mem_insert_of_mem hx))
      (fun x hx => (com_proj (hne x hx) Q).symm ▸ cQ x (mem_insert_of_mem hx))
    have hbit := condEnt_unionLaw_ge hK h2 a hP.1 hQ.1 (cP a (mem_insert_self a s))
      (cQ a (mem_insert_self a s))
    rw [← proj_unionLaw] at hrest
    rw [ent_eq_proj_add_condEnt a P, ent_eq_proj_add_condEnt a Q,
      ent_eq_proj_add_condEnt a (unionLaw α (tens P Q))]
    linarith

/-- The two-variable inequality with constant `K` gives hypothesis `E c` whenever
`1 ≤ 2 K (1 - c)`: the independent self-coupling of `P` has union entropy at least
`2 K p H(P)`, where `p > 1 - c` bounds the probabilities of missing an element. -/
theorem E_of_twoVar {K c : ℝ} (hK : 0 ≤ K) (h2 : TwoVar K) (hc : 1 ≤ 2 * K * (1 - c)) :
    E α c := by
  intro P hP hent hm
  refine ⟨tens P P, fun ab => mul_nonneg (hP.1 _) (hP.1 _), fun A => ?_, fun B => ?_, ?_⟩
  · simp only [tens, ← mul_sum, hP.2, mul_one]
  · simp only [tens, ← sum_mul, hP.2, one_mul]
  · obtain ⟨p, hp, hcom⟩ : ∃ p, 1 - c < p ∧ ∀ x, p ≤ com P x := by
      rcases isEmpty_or_nonempty α with hα | hα
      · exact ⟨1 - c + 1, by linarith, fun x => isEmptyElim x⟩
      · obtain ⟨x₀, -, hx₀⟩ := exists_max_image univ (marg α P) univ_nonempty
        refine ⟨1 - marg α P x₀, by linarith [hm x₀], fun x => ?_⟩
        have h1 := com_add_marg P x
        have h2 := hx₀ x (mem_univ x)
        linarith [hP.2]
    have hmain := main_ind (p := p) hK h2 univ P P hP hP
      (fun A hA => absurd (subset_univ A) hA) (fun A hA => absurd (subset_univ A) hA)
      (fun x _ => hcom x) (fun x _ => hcom x)
    have hK' : 0 < K := by
      rcases hK.eq_or_lt with rfl | h
      · norm_num at hc
      · exact h
    have h3 := mul_pos (mul_pos hK' hent) (sub_pos.2 hp)
    have h4 := mul_nonneg hent.le (sub_nonneg.2 hc)
    linarith

/-- Monotone-weighted union-closed statement with constant `c`, from a two-variable entropy
inequality with constant `K`, when `1 ≤ 2 K (1 - c)` and `c ≤ 1`. -/
theorem weighted_of_twoVar {K c : ℝ} (hK : 0 ≤ K) (h2 : TwoVar K) (hc : 1 ≤ 2 * K * (1 - c))
    (hc1 : c ≤ 1) : W α c :=
  transfer α c hc1 (E_of_twoVar hK h2 hc)

end FranklH
