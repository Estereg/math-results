/-
Explicit counterexample transfer (PROOF.md, Consequence 1) and the conclusion of Lemma 3 as a
standalone statement with explicit parameters.

Main results:
* `FranklA.counterexample_transfer` : if a union-closed family `F` with a monotone weight
  `ω : members → ℕ`, positive on a nonempty member, violates the monotone-weighted form (every
  element carries strictly less than half of the total weight), then the explicit family
  `FranklA.transferFamily0 F ω` is union-closed, has a nonempty member, and every element of its
  ground type lies in strictly fewer than half of its members: a counterexample to Frankl's
  conjecture.  No hypothesis on Frankl's conjecture is used.
* `FranklA.not_frankl_of_violation` : the same, as `¬ Frankl`.
* `FranklA.counterexample_transfer_real` : for a real monotone weight, the same with the rounded
  weight `⌊N ω⌋` (`N` large, from `FranklA.real_of_nat`) in place of `ω`.
* `FranklA.lemma3_explicit`, `FranklA.lemma3_approx` : the conclusion of Lemma 3 of PROOF.md for
  positive monotone natural-number weights, with explicit `q` and `k`.  The proof is the finitary
  contraction of `FranklB.lean`, not the equidistribution argument of the written Lemma 3.

The parameters are explicit.  With `s = ∑ ω` (over the support of `ω`), `L = 2 s`:
* `q = qOf L = 2 ^ (7 L + 1)`;
* `a = aOf F ω L`, the rounded exponent `⌊log₂ ((ω B / ω_min) ^ q)⌋`, plus `1` at the top member
  when that value is even (so `a(top)` is odd, hence a unit modulo `q`);
* `D = a(⋃ F)`, `m = mOf F ω L = 2 · (|F| · 2 ^ D) ^ q · 2 ^ (q D)`, `k = kOf F ω L = m q`;
* the family is the cube extension of the `(k+1)`-fold product family `{A₀ ⊔ ⋯ ⊔ A_k}` by the
  exponent `G(A₀,…,A_k) = ⌊(a A₀ + ⋯ + a A_k) / q⌋`.
-/
import FranklF
import FranklDual

open Finset

namespace FranklA

section Bernoulli

theorem one_add_mul_le_pow' (x : ℚ) (hx : 0 ≤ x) (n : ℕ) : 1 + n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : (0 : ℚ) ≤ n * x * x := by positivity
    calc 1 + ((n + 1 : ℕ) : ℚ) * x ≤ (1 + n * x) * (1 + x) := by push_cast; nlinarith
      _ ≤ (1 + x) ^ n * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + x) ^ (n + 1) := (pow_succ _ _).symm

theorem one_sub_pow_mul_le (x : ℚ) (m : ℕ) :
    (1 - x) ^ m * (1 + m * x) ≤ 1 ∨ 1 < x := by
  by_cases hx1 : x ≤ 1
  · left
    induction m with
    | zero => simp
    | succ m ih =>
      have h0 : 0 ≤ (1 - x) ^ m := pow_nonneg (by linarith) m
      have h1 : (0 : ℚ) ≤ ((m : ℚ) + 1) * x ^ 2 := by positivity
      have key : (1 - x) * (1 + ((m + 1 : ℕ) : ℚ) * x) ≤ 1 + m * x := by
        push_cast; nlinarith
      calc (1 - x) ^ (m + 1) * (1 + ((m + 1 : ℕ) : ℚ) * x)
          = (1 - x) ^ m * ((1 - x) * (1 + ((m + 1 : ℕ) : ℚ) * x)) := by rw [pow_succ]; ring
        _ ≤ (1 - x) ^ m * (1 + m * x) := mul_le_mul_of_nonneg_left key h0
        _ ≤ 1 := ih
  · right; linarith

end Bernoulli

variable {α : Type} [DecidableEq α]

section Parameters

/-- The smallest weight of a member (`0` for the empty family). -/
def wminOf (F : Finset (Finset α)) (ω : Finset α → ℕ) : ℕ :=
  if h : F.Nonempty then F.inf' h ω else 0

/-- The period `q = 2 ^ (7 L + 1)`. It satisfies `8 ≤ (1 + 1/L) ^ q`. -/
def qOf (L : ℕ) : ℕ := 2 ^ (7 * L + 1)

/-- The exponent `a`: `⌊log₂ ((ω B / ω_min) ^ q)⌋`, made odd at the top member `⋃ F`. -/
def aOf (F : Finset (Finset α)) (ω : Finset α → ℕ) (L : ℕ) : Finset α → ℕ :=
  aExp ω (wminOf F ω) (qOf L) (F.biUnion id)

/-- The number `m` of blocks of `q` coordinates: `2 · (|F| · 2 ^ D) ^ q · 2 ^ (q D)`, `D = a(⋃ F)`. -/
def mOf (F : Finset (Finset α)) (ω : Finset α → ℕ) (L : ℕ) : ℕ :=
  2 * (F.card * 2 ^ aOf F ω L (F.biUnion id)) ^ qOf L * 2 ^ (qOf L * aOf F ω L (F.biUnion id))

/-- The number of extra coordinates, `k = m q`; the product family has `k + 1` coordinates. -/
def kOf (F : Finset (Finset α)) (ω : Finset α → ℕ) (L : ℕ) : ℕ := mOf F ω L * qOf L

theorem qOf_pos (L : ℕ) : 0 < qOf L := by unfold qOf; positivity

theorem eight_le_qOf {L : ℕ} (hL : 1 ≤ L) : (8 : ℚ) ≤ (1 + 1 / (L : ℚ)) ^ qOf L := by
  have hL0 : (0 : ℚ) < L := by exact_mod_cast hL
  have hlt : 7 * L + 1 < 2 ^ (7 * L + 1) := Nat.lt_two_pow_self
  have h7 : (7 : ℚ) * L ≤ qOf L := by
    have : 7 * L ≤ qOf L := by unfold qOf; omega
    exact_mod_cast this
  have hb := one_add_mul_le_pow' (1 / (L : ℚ)) (by positivity) (qOf L)
  have h : (7 : ℚ) ≤ (qOf L : ℚ) * (1 / (L : ℚ)) := by
    rw [mul_one_div, le_div_iff₀ hL0]
    linarith
  linarith

variable {F : Finset (Finset α)} {ω : Finset α → ℕ}

omit [DecidableEq α] in
theorem wminOf_le (hFne : F.Nonempty) {B : Finset α} (hB : B ∈ F) : wminOf F ω ≤ ω B := by
  simp only [wminOf, hFne, ↓reduceDIte]
  exact inf'_le ω hB

omit [DecidableEq α] in
theorem exists_eq_wminOf (hFne : F.Nonempty) : ∃ B ∈ F, ω B = wminOf F ω := by
  obtain ⟨B, hB, h⟩ := exists_mem_eq_inf' hFne ω
  exact ⟨B, hB, by simp only [wminOf, hFne, ↓reduceDIte, h]⟩

/-- A member of minimal weight other than the top member (needs two members). -/
theorem exists_wmin_ne_top (hUC : UnionClosed F) (hne : ∃ A ∈ F, A.Nonempty)
    (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) (h2 : 2 ≤ F.card) :
    ∃ B₀ ∈ F, B₀ ≠ F.biUnion id ∧ ω B₀ = wminOf F ω := by
  have hFne : F.Nonempty := let ⟨A, hA, _⟩ := hne; ⟨A, hA⟩
  have htop : F.biUnion id ∈ F := biUnion_mem hUC hne
  obtain ⟨B₁, hB₁, hB₁w⟩ := exists_eq_wminOf (ω := ω) hFne
  by_cases h : B₁ = F.biUnion id
  · obtain ⟨B, hB, hBne⟩ : ∃ B ∈ F, B ≠ F.biUnion id := by
      by_contra hc
      push Not at hc
      have hs : F ⊆ {F.biUnion id} := fun B hB => mem_singleton.2 (hc B hB)
      have := card_le_card hs
      rw [card_singleton] at this
      omega
    refine ⟨B, hB, hBne, le_antisymm ?_ (wminOf_le hFne hB)⟩
    rw [← hB₁w, h]
    exact hmono B hB _ htop (subset_biUnion_of_mem id hB)
  · exact ⟨B₁, hB₁, h, hB₁w⟩

theorem aOf_mono (hUC : UnionClosed F) (hne : ∃ A ∈ F, A.Nonempty)
    (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) (L : ℕ) :
    ∀ B ∈ F, ∀ B' ∈ F, B ⊆ B' → aOf F ω L B ≤ aOf F ω L B' := by
  intro B hB B' hB' h
  have htop : F.biUnion id ∈ F := biUnion_mem hUC hne
  exact aExp_mono (hmono B hB B' hB' h)
    (fun hBt => Finset.Subset.antisymm (subset_biUnion_of_mem id hB') (hBt ▸ h))

theorem aOf_zero (hUC : UnionClosed F) (hne : ∃ A ∈ F, A.Nonempty)
    (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) (hpos : ∀ A ∈ F, 0 < ω A)
    (h2 : 2 ≤ F.card) (L : ℕ) : ∃ B₀ ∈ F, aOf F ω L B₀ = 0 := by
  obtain ⟨B₀, hB₀, hne', hw⟩ := exists_wmin_ne_top hUC hne hmono h2
  exact ⟨B₀, hB₀, aExp_eq_zero (hw ▸ hpos B₀ hB₀) hw hne'⟩

/-- **The explicit pair bound.** With `q = qOf L`, `k = kOf F ω L` and `a = aOf F ω L`, the
marginals `T k (a B)` are proportional to the weights `ω B` up to a factor `1 + 1/L`. -/
theorem explicit_pair (hUC : UnionClosed F) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B)
    (hpos : ∀ A ∈ F, 0 < ω A) (hne : ∃ A ∈ F, A.Nonempty) (h2 : 2 ≤ F.card) {L : ℕ}
    (hL : 1 ≤ L) :
    ∀ B ∈ F, ∀ B' ∈ F,
      (T F (aOf F ω L) (qOf L) (kOf F ω L) (aOf F ω L B) : ℚ) * ω B' ≤
        (1 + 1 / (L : ℚ)) *
          ((T F (aOf F ω L) (qOf L) (kOf F ω L) (aOf F ω L B') : ℚ) * ω B) := by
  classical
  have hFne : F.Nonempty := let ⟨A, hA, _⟩ := hne; ⟨A, hA⟩
  have htop : F.biUnion id ∈ F := biUnion_mem hUC hne
  have hsub : ∀ B ∈ F, B ⊆ F.biUnion id := fun B hB => subset_biUnion_of_mem id hB
  obtain ⟨B₀, hB₀, hB₀top, hB₀w⟩ := exists_wmin_ne_top hUC hne hmono h2
  have hwpos : 0 < wminOf F ω := hB₀w ▸ hpos B₀ hB₀
  have hw : ∀ B ∈ F, wminOf F ω ≤ ω B := fun B hB => wminOf_le hFne hB
  have hq : 0 < qOf L := qOf_pos L
  have h8 := eight_le_qOf hL
  have hadef : aOf F ω L = aExp ω (wminOf F ω) (qOf L) (F.biUnion id) := rfl
  have haD : ∀ B ∈ F, aOf F ω L B ≤ aOf F ω L (F.biUnion id) := fun B hB =>
    aOf_mono hUC hne hmono L B hB _ htop (hsub B hB)
  have hD : ∀ B ∈ F, aOf F ω L B ≤ aOf F ω L (F.biUnion id) * qOf L := fun B hB =>
    (haD B hB).trans (Nat.le_mul_of_pos_right _ hq)
  have ha₀ : aOf F ω L B₀ = 0 := by rw [hadef]; exact aExp_eq_zero hwpos hB₀w hB₀top
  have hcop : Nat.Coprime (aOf F ω L (F.biUnion id)) (qOf L) := by
    rw [hadef, qOf]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 aExp_top_odd)
  have hR1 : ∀ B ∈ F, 2 ^ aOf F ω L B * wminOf F ω ^ qOf L ≤ 2 * ω B ^ qOf L := fun B hB => by
    rw [hadef]; exact aExp_R1 hwpos (hw B hB)
  have hR2 : ∀ B ∈ F, ω B ^ qOf L ≤ 2 ^ (aOf F ω L B + 1) * wminOf F ω ^ qOf L := fun B hB => by
    rw [hadef]; exact aExp_R2 hwpos (hw B hB)
  -- the explicit number of blocks
  set D := aOf F ω L (F.biUnion id) with hDdef
  set q := qOf L with hqdef
  obtain ⟨hδpos, hδ1⟩ := delta_bounds (S := F) hFne D
  obtain ⟨lo, hi, hb, hlo, hlohi, -, hwidth⟩ :=
    exists_bound_pow hq hFne hD hB₀ ha₀ htop hcop (mOf F ω L)
  set Y : ℚ := (F.card : ℚ) * 2 ^ D with hY
  have hYpos : 0 < Y := by
    have : (0 : ℚ) < F.card := by exact_mod_cast card_pos.2 hFne
    positivity
  set x : ℚ := (1 / Y) ^ q / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hmx : (mOf F ω L : ℚ) * x = 2 ^ (q * D) := by
    have e : (mOf F ω L : ℚ) = 2 * Y ^ q * 2 ^ (q * D) := by
      simp only [mOf, hY, ← hDdef, ← hqdef]; push_cast; ring
    rw [e, hx, one_div_pow]
    field_simp
  have hθ : (1 - x) ^ mOf F ω L ≤ 1 / 2 ^ (q * D) := by
    have hx1 : x ≤ 1 := by
      have : (1 / Y) ^ q ≤ 1 := pow_le_one₀ hδpos.le hδ1
      rw [hx]; linarith
    rcases one_sub_pow_mul_le x (mOf F ω L) with h | h
    · rw [hmx] at h
      have hp : (0 : ℚ) < 2 ^ (q * D) := by positivity
      have h0 : 0 ≤ (1 - x) ^ mOf F ω L := pow_nonneg (by linarith) _
      rw [le_div_iff₀ hp]
      nlinarith
    · linarith
  have hhi : hi ≤ lo + 1 / 2 ^ (q * D) := by
    have : hi - lo ≤ (1 - x) ^ mOf F ω L := by rw [hx]; exact hwidth
    linarith
  have hε : (0 : ℚ) ≤ 1 / 2 ^ (q * D) := by positivity
  intro B hB B' hB'
  have h := pair_bound hq hFne hb hlo hlohi hε hhi (one_add_inv_pow_le_two _) hR1 hR2 haD hB hB'
  have hL0 : (0 : ℚ) ≤ 1 / (L : ℚ) := by positivity
  exact pair_bound_root hq (by positivity) (by positivity) (by linarith) h8 h

end Parameters

section Construction

variable (F : Finset (Finset α)) (a : Finset α → ℕ) (q k : ℕ)

/-- The `(k+1)`-fold product family `{A₀ × {0} ∪ ⋯ ∪ A_k × {k} : Aᵢ ∈ F}`. -/
def productFamily : Finset (Finset (Σ _ : Fin (k + 1), α)) :=
  (Fintype.piFinset (fun _ : Fin (k + 1) => F)).image tupleSet

/-- The exponent `G(A₀,…,A_k) = ⌊(a A₀ + ⋯ + a A_k) / q⌋` on the product family. -/
def floorExp (T : Finset (Σ _ : Fin (k + 1), α)) : ℕ := (∑ i, a (toTuple T i)) / q

/-- The cube extension of the product family by `floorExp`. -/
def transferAux : Finset (Finset ((Σ _ : Fin (k + 1), α) ⊕ ℕ)) :=
  cubeExt (productFamily F k) (floorExp a q k)

variable {F a q k}

theorem unionClosed_productFamily (hUC : UnionClosed F) : UnionClosed (productFamily F k) := by
  intro T hT T' hT'
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hT
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hT'
  rw [tupleSet_union]
  refine mem_image.2 ⟨_, ?_, rfl⟩
  rw [Fintype.mem_piFinset] at hA hB ⊢
  exact fun i => hUC _ (hA i) _ (hB i)

theorem unionClosed_transferAux (hUC : UnionClosed F)
    (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → a A ≤ a B) : UnionClosed (transferAux F a q k) := by
  refine unionClosed_cubeExt (unionClosed_productFamily hUC) ?_
  intro T hT T' hT' hsub
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hT
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hT'
  rw [Fintype.mem_piFinset] at hA hB
  simp only [floorExp, toTuple_tupleSet]
  exact Nat.div_le_div_right
    (sum_le_sum fun i _ => hmono _ (hA i) _ (hB i) (tupleSet_subset.1 hsub i))

theorem nonempty_transferAux (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ T ∈ transferAux F a q k, T.Nonempty := by
  obtain ⟨A₁, hA₁, x, hx⟩ := hne
  refine ⟨(tupleSet (fun _ : Fin (k + 1) => A₁)).disjSum ∅, ?_, ⟨Sum.inl ⟨0, x⟩, ?_⟩⟩
  · rw [transferAux, mem_cubeExt]
    refine ⟨_, mem_image.2 ⟨fun _ => A₁, ?_, rfl⟩, ∅, empty_subset _, rfl⟩
    rw [Fintype.mem_piFinset]
    exact fun _ => hA₁
  · simpa [mem_tupleSet] using hx

variable (F a q k) in
theorem card_transferAux :
    (transferAux F a q k).card = ∑ B ∈ F, T F a q k (a B) := by
  rw [transferAux, card_cubeExt, productFamily,
    sum_image (fun A _ B _ h => tupleSet_injective h)]
  simp only [floorExp, toTuple_tupleSet]
  exact sum_tuples_all F a q k

theorem sum_filter_coord_swap (c : Fin (k + 1)) (x : α) :
    ∑ A ∈ (Fintype.piFinset (fun _ : Fin (k + 1) => F)).filter (fun A => x ∈ A c),
        2 ^ ((∑ i, a (A i)) / q) =
      ∑ A ∈ (Fintype.piFinset (fun _ : Fin (k + 1) => F)).filter (fun A => x ∈ A 0),
        2 ^ ((∑ i, a (A i)) / q) := by
  refine sum_nbij' (fun A => A ∘ Equiv.swap 0 c) (fun A => A ∘ Equiv.swap 0 c) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_filter, Fintype.mem_piFinset] at hA ⊢
    exact ⟨fun i => hA.1 _, by simpa using hA.2⟩
  · intro A hA
    rw [mem_filter, Fintype.mem_piFinset] at hA ⊢
    exact ⟨fun i => hA.1 _, by simpa using hA.2⟩
  · intro A _
    funext i
    simp
  · intro A _
    funext i
    simp
  · intro A _
    have : ∑ i, a ((A ∘ Equiv.swap 0 c) i) = ∑ i, a (A i) :=
      Equiv.sum_comp (Equiv.swap 0 c) (fun i => a (A i))
    rw [this]

variable (F a q k) in
/-- The frequency of an old point `(c, x)` is the `T`-weight of the members containing `x`. -/
theorem card_filter_old (c : Fin (k + 1)) (x : α) :
    ((transferAux F a q k).filter
        (fun T => (Sum.inl ⟨c, x⟩ : (Σ _ : Fin (k + 1), α) ⊕ ℕ) ∈ T)).card =
      ∑ B ∈ F.filter (fun B => x ∈ B), T F a q k (a B) := by
  rw [transferAux, card_filter_cubeExt]
  have e1 : ∀ T' ∈ productFamily F k, (((range (floorExp a q k T')).powerset).filter
      (fun S => (Sum.inl ⟨c, x⟩ : (Σ _ : Fin (k + 1), α) ⊕ ℕ) ∈ T'.disjSum S)).card =
      if (⟨c, x⟩ : Σ _ : Fin (k + 1), α) ∈ T' then 2 ^ floorExp a q k T' else 0 := by
    intro T' _
    by_cases h : (⟨c, x⟩ : Σ _ : Fin (k + 1), α) ∈ T' <;> simp [h, card_powerset]
  rw [sum_congr rfl e1, ← sum_filter, productFamily, filter_image,
    sum_image (fun A _ B _ h => tupleSet_injective h)]
  simp only [floorExp, toTuple_tupleSet, mem_tupleSet]
  rw [sum_filter_coord_swap]
  convert sum_tuples_filter F a q k (fun B => x ∈ B) using 2

variable (F a q k) in
/-- A new point lies in strictly fewer than half of the members. -/
theorem two_mul_card_filter_new (hzero : ∃ B₀ ∈ F, a B₀ = 0) (i : ℕ) :
    2 * ((transferAux F a q k).filter
        (fun T => (Sum.inr i : (Σ _ : Fin (k + 1), α) ⊕ ℕ) ∈ T)).card <
      (transferAux F a q k).card := by
  obtain ⟨B₀, hB₀, ha₀⟩ := hzero
  rw [transferAux, card_filter_cubeExt, card_cubeExt, mul_sum]
  apply sum_lt_sum
  · intro T' _
    simpa using two_mul_card_filter_mem_le (floorExp a q k T') i
  · refine ⟨tupleSet (fun _ => B₀), mem_image.2 ⟨fun _ => B₀, ?_, rfl⟩, ?_⟩
    · rw [Fintype.mem_piFinset]
      exact fun _ => hB₀
    · have h0 : floorExp a q k (tupleSet (fun _ : Fin (k + 1) => B₀)) = 0 := by
        simp [floorExp, toTuple_tupleSet, ha₀]
      simp [h0]

end Construction

section Transfer

/-- The explicit family for a weight that is positive on all of `F`, with `L = 2 ∑ ω`. -/
def transferFamily (F : Finset (Finset α)) (ω : Finset α → ℕ) :
    Finset (Finset ((Σ _ : Fin (kOf F ω (2 * ∑ A ∈ F, ω A) + 1), α) ⊕ ℕ)) :=
  transferAux F (aOf F ω (2 * ∑ A ∈ F, ω A)) (qOf (2 * ∑ A ∈ F, ω A))
    (kOf F ω (2 * ∑ A ∈ F, ω A))

/-- **Counterexample transfer, positive weights.** -/
theorem transfer_pos (F : Finset (Finset α)) (hUC : UnionClosed F) (ω : Finset α → ℕ)
    (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) (hpos : ∀ A ∈ F, 0 < ω A)
    (hne : ∃ A ∈ F, A.Nonempty)
    (hviol : ∀ x : α, 2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A < ∑ A ∈ F, ω A) :
    UnionClosed (transferFamily F ω) ∧ (∃ T ∈ transferFamily F ω, T.Nonempty) ∧
      ∀ y, 2 * ((transferFamily F ω).filter (fun T => y ∈ T)).card <
        (transferFamily F ω).card := by
  classical
  have hFne : F.Nonempty := let ⟨A, hA, _⟩ := hne; ⟨A, hA⟩
  have h2 : 2 ≤ F.card := by
    by_contra hlt
    obtain ⟨A, hA, x, hx⟩ := hne
    have hall : ∀ B ∈ F, B = A := fun B hB => card_le_one.1 (by omega) B hB A hA
    have hfil : F.filter (fun A => x ∈ A) = F := filter_true_of_mem fun B hB => hall B hB ▸ hx
    have := hviol x
    rw [hfil] at this
    omega
  set s := ∑ A ∈ F, ω A with hsdef
  have hs1 : 1 ≤ s := (hpos _ (hFne.choose_spec)).trans_le
    (single_le_sum (fun _ _ => Nat.zero_le _) hFne.choose_spec)
  have hL : 1 ≤ 2 * s := by omega
  refine ⟨unionClosed_transferAux hUC (aOf_mono hUC hne hmono _), nonempty_transferAux hne, ?_⟩
  rintro (⟨c, x⟩ | i)
  · rw [transferFamily, card_filter_old, card_transferAux]
    by_contra hcon
    push Not at hcon
    have hpair := explicit_pair hUC hmono hpos hne h2 hL
    have hxQ : ∑ B ∈ F, (T F (aOf F ω (2 * s)) (qOf (2 * s)) (kOf F ω (2 * s))
        (aOf F ω (2 * s) B) : ℚ) ≤ 2 * ∑ B ∈ F.filter (fun B => x ∈ B),
          (T F (aOf F ω (2 * s)) (qOf (2 * s)) (kOf F ω (2 * s)) (aOf F ω (2 * s) B) : ℚ) := by
      exact_mod_cast hcon
    have hρ : (0 : ℚ) ≤ 1 + 1 / ((2 * s : ℕ) : ℚ) := by positivity
    have htr := weights_transfer F (F.filter (fun B => x ∈ B)) hFne (fun B => (ω B : ℚ))
      (fun B => (T F (aOf F ω (2 * s)) (qOf (2 * s)) (kOf F ω (2 * s))
        (aOf F ω (2 * s) B) : ℚ)) (fun B _ => by positivity)
      (fun B _ => by exact_mod_cast T_pos hFne _ _) (filter_subset _ _) hρ hpair hxQ
    have hsQ : ∑ B ∈ F, (ω B : ℚ) = (s : ℚ) := by rw [hsdef]; push_cast; rfl
    have hcQ : 2 * ∑ B ∈ F.filter (fun B => x ∈ B), (ω B : ℚ) ≤ (s : ℚ) - 1 := by
      have h' : ((2 * ∑ B ∈ F.filter (fun B => x ∈ B), ω B + 1 : ℕ) : ℚ) ≤ (s : ℚ) := by
        exact_mod_cast hviol x
      push_cast at h'
      linarith
    have hsQ1 : (1 : ℚ) ≤ s := by exact_mod_cast hs1
    rw [hsQ] at htr
    have e : (1 + 1 / ((2 * s : ℕ) : ℚ)) = 1 + 1 / (2 * (s : ℚ)) := by push_cast; rfl
    rw [e] at htr
    have hfin : (s : ℚ) ≤ (1 + 1 / (2 * (s : ℚ))) ^ 2 * ((s : ℚ) - 1) :=
      htr.trans (mul_le_mul_of_nonneg_left hcQ (by positivity))
    exact absurd hfin (not_le.2 (rho_sq_lt _ hsQ1))
  · exact two_mul_card_filter_new F _ _ _ (aOf_zero hUC hne hmono hpos h2 _) i

/-- The explicit family for an arbitrary monotone weight: `transferFamily` of the support. -/
def transferFamily0 (F : Finset (Finset α)) (ω : Finset α → ℕ) :=
  transferFamily (F.filter (fun A => 0 < ω A)) ω

/-- **Counterexample transfer (PROOF.md, Consequence 1).** A violation of the monotone-weighted
form by `(F, ω)` gives the explicit family `transferFamily0 F ω`, which violates Frankl's
conjecture: it is union-closed, has a nonempty member, and every element of its ground type lies
in strictly fewer than half of its members. -/
theorem counterexample_transfer (F : Finset (Finset α)) (hUC : UnionClosed F)
    (ω : Finset α → ℕ) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B)
    (hpos : ∃ A ∈ F, A.Nonempty ∧ 0 < ω A)
    (hviol : ∀ x : α, 2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A < ∑ A ∈ F, ω A) :
    UnionClosed (transferFamily0 F ω) ∧ (∃ T ∈ transferFamily0 F ω, T.Nonempty) ∧
      ∀ y, 2 * ((transferFamily0 F ω).filter (fun T => y ∈ T)).card <
        (transferFamily0 F ω).card := by
  classical
  have hUC' : UnionClosed (F.filter (fun A => 0 < ω A)) := by
    intro A hA B hB
    rw [mem_filter] at hA hB ⊢
    have hAB := hUC A hA.1 B hB.1
    exact ⟨hAB, hA.2.trans_le (hmono A hA.1 _ hAB subset_union_left)⟩
  obtain ⟨A₁, hA₁, hA₁ne, hA₁pos⟩ := hpos
  have e1 : ∑ A ∈ F.filter (fun A => 0 < ω A), ω A = ∑ A ∈ F, ω A := by
    rw [sum_filter]
    refine sum_congr rfl fun A _ => ?_
    split_ifs with h
    · rfl
    · omega
  have e2 : ∀ x : α, ∑ A ∈ (F.filter (fun A => 0 < ω A)).filter (fun A => x ∈ A), ω A =
      ∑ A ∈ F.filter (fun A => x ∈ A), ω A := by
    intro x
    rw [filter_comm, sum_filter]
    refine sum_congr rfl fun A _ => ?_
    split_ifs with h
    · rfl
    · omega
  exact transfer_pos (F.filter (fun A => 0 < ω A)) hUC' ω
    (fun A hA B hB h => hmono A (mem_filter.1 hA).1 B (mem_filter.1 hB).1 h)
    (fun A hA => (mem_filter.1 hA).2) ⟨A₁, mem_filter.2 ⟨hA₁, hA₁pos⟩, hA₁ne⟩
    (fun x => by rw [e1, e2]; exact hviol x)

/-- A violation of the monotone-weighted form refutes Frankl's conjecture. -/
theorem not_frankl_of_violation (F : Finset (Finset α)) (hUC : UnionClosed F)
    (ω : Finset α → ℕ) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B)
    (hpos : ∃ A ∈ F, A.Nonempty ∧ 0 < ω A)
    (hviol : ∀ x : α, 2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A < ∑ A ∈ F, ω A) :
    ¬ Frankl := by
  intro hF
  obtain ⟨h1, h2, h3⟩ := counterexample_transfer F hUC ω hmono hpos hviol
  obtain ⟨y, hy⟩ := hF _ _ h1 h2
  exact absurd hy (not_le.2 (h3 y))


/-- **Counterexample transfer, real weights.** A violation by a real monotone weight gives a
violation by the natural-number weight `⌊N ω⌋` for large `N` (`FranklA.real_of_nat`), and then
the explicit family `transferFamily0` of that weight. -/
theorem counterexample_transfer_real (F : Finset (Finset α)) (hUC : UnionClosed F)
    (ω : Finset α → ℝ) (hω : ∀ A ∈ F, 0 ≤ ω A) (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B)
    (hpos : ∃ A ∈ F, A.Nonempty ∧ 0 < ω A)
    (hviol : ∀ x : α, 2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω A < ∑ A ∈ F, ω A) :
    ∃ ω' : Finset α → ℕ, (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω' A ≤ ω' B) ∧
      (∃ A ∈ F, A.Nonempty ∧ 0 < ω' A) ∧
      (∀ x : α, 2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω' A < ∑ A ∈ F, ω' A) ∧
      UnionClosed (transferFamily0 F ω') ∧ (∃ T ∈ transferFamily0 F ω', T.Nonempty) ∧
        ∀ y, 2 * ((transferFamily0 F ω').filter (fun T => y ∈ T)).card <
          (transferFamily0 F ω').card := by
  by_contra hno
  push Not at hno
  have hN : ∀ ω' : Finset α → ℕ, (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω' A ≤ ω' B) →
      (∃ A ∈ F, A.Nonempty ∧ 0 < ω' A) →
        ∃ x : α, 1 * ∑ A ∈ F, (ω' A : ℝ) ≤ 2 * ∑ A ∈ F.filter (fun A => x ∈ A), (ω' A : ℝ) := by
    intro ω' hm hp
    by_contra hc
    push Not at hc
    have hv : ∀ x : α, 2 * ∑ A ∈ F.filter (fun A => x ∈ A), ω' A < ∑ A ∈ F, ω' A := by
      intro x
      have := hc x
      rw [one_mul] at this
      exact_mod_cast this
    obtain ⟨h1, h2, h3⟩ := counterexample_transfer F hUC ω' hm hp hv
    obtain ⟨y, hy⟩ := hno ω' hm hp hv h1 h2
    exact absurd (h3 y) (not_lt.2 hy)
  obtain ⟨x, hx⟩ := real_of_nat 1 2 F hN ω hω hmono hpos
  have := hviol x
  linarith

end Transfer

section Lemma3

/-- The weight induced on `F` by the exponent `g` on `(k+1)`-tuples (Lemma 2 of PROOF.md):
`ω_g(B) = ∑_{(A₁,…,A_k) ∈ F^k} 2 ^ g(B, A₁, …, A_k)`. -/
def inducedWeight (F : Finset (Finset α)) (k : ℕ) (g : (Fin (k + 1) → Finset α) → ℕ)
    (B : Finset α) : ℕ :=
  ∑ s ∈ Fintype.piFinset (fun _ : Fin k => F), 2 ^ g (Fin.cons B s)

omit [DecidableEq α] in
theorem inducedWeight_floor (F : Finset (Finset α)) (a : Finset α → ℕ) (q k : ℕ)
    (B : Finset α) :
    inducedWeight F k (fun A => (∑ i, a (A i)) / q) B = T F a q k (a B) := by
  rw [inducedWeight, ← sum_tuples F a q k (a B)]
  refine sum_congr rfl fun s _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- **Lemma 3 of PROOF.md, conclusion, explicit form** (natural-number weights). For a
union-closed family with at least two members and a positive monotone `ω : members → ℕ`, and
`L ≥ 1`, the exponent `g(A₀,…,A_k) = ⌊(a A₀ + ⋯ + a A_k) / q⌋` with `q = qOf L`,
`k = kOf F ω L`, `a = aOf F ω L` is monotone, symmetric, vanishes somewhere, and its induced
weight is proportional to `ω` up to a factor `1 + 1/L`. -/
theorem lemma3_explicit (F : Finset (Finset α)) (hUC : UnionClosed F) (ω : Finset α → ℕ)
    (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) (hpos : ∀ A ∈ F, 0 < ω A)
    (hne : ∃ A ∈ F, A.Nonempty) (h2 : 2 ≤ F.card) {L : ℕ} (hL : 1 ≤ L) :
    let q := qOf L
    let k := kOf F ω L
    let g : (Fin (k + 1) → Finset α) → ℕ := fun A => (∑ i, aOf F ω L (A i)) / q
    (∀ A ∈ Fintype.piFinset (fun _ : Fin (k + 1) => F),
      ∀ B ∈ Fintype.piFinset (fun _ : Fin (k + 1) => F), (∀ i, A i ⊆ B i) → g A ≤ g B) ∧
    (∀ (σ : Equiv.Perm (Fin (k + 1))) (A : Fin (k + 1) → Finset α), g (A ∘ σ) = g A) ∧
    (∃ A ∈ Fintype.piFinset (fun _ : Fin (k + 1) => F), g A = 0) ∧
    ∀ B ∈ F, ∀ B' ∈ F,
      (inducedWeight F k g B : ℚ) * ω B' ≤ (1 + 1 / (L : ℚ)) * ((inducedWeight F k g B' : ℚ) * ω B) := by
  intro q k g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA B hB h
    rw [Fintype.mem_piFinset] at hA hB
    exact Nat.div_le_div_right
      (sum_le_sum fun i _ => aOf_mono hUC hne hmono L _ (hA i) _ (hB i) (h i))
  · intro σ A
    show (∑ i, aOf F ω L (A (σ i))) / q = (∑ i, aOf F ω L (A i)) / q
    rw [Equiv.sum_comp σ (fun i => aOf F ω L (A i))]
  · obtain ⟨B₀, hB₀, ha₀⟩ := aOf_zero hUC hne hmono hpos h2 L
    refine ⟨fun _ => B₀, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      exact fun _ => hB₀
    · simp [g, ha₀]
  · intro B hB B' hB'
    simp only [g, inducedWeight_floor]
    exact explicit_pair hUC hmono hpos hne h2 hL B hB B' hB'

/-- **Lemma 3 of PROOF.md, conclusion with a normalising constant.** In the setting of
`lemma3_explicit` there is `C > 0` with `|ω_g(B)/C − ω(B)| ≤ ω(B)/L` for every member `B`. -/
theorem lemma3_approx (F : Finset (Finset α)) (hUC : UnionClosed F) (ω : Finset α → ℕ)
    (hmono : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → ω A ≤ ω B) (hpos : ∀ A ∈ F, 0 < ω A)
    (hne : ∃ A ∈ F, A.Nonempty) (h2 : 2 ≤ F.card) {L : ℕ} (hL : 1 ≤ L) :
    ∃ C : ℚ, 0 < C ∧ ∀ B ∈ F,
      |(inducedWeight F (kOf F ω L) (fun A => (∑ i, aOf F ω L (A i)) / qOf L) B : ℚ) / C -
        ω B| ≤ (1 / (L : ℚ)) * ω B := by
  obtain ⟨-, -, -, hpair⟩ := lemma3_explicit F hUC ω hmono hpos hne h2 hL
  set W : Finset α → ℚ := fun B =>
    (inducedWeight F (kOf F ω L) (fun A => (∑ i, aOf F ω L (A i)) / qOf L) B : ℚ) with hW
  have hFne : F.Nonempty := let ⟨A, hA, _⟩ := hne; ⟨A, hA⟩
  obtain ⟨B₁, hB₁⟩ := hFne
  have hWpos : ∀ B ∈ F, 0 < W B := fun B hB => by
    rw [hW]; simp only [inducedWeight_floor]
    exact_mod_cast T_pos ⟨B₁, hB₁⟩ _ _
  have hω1 : (0 : ℚ) < ω B₁ := by exact_mod_cast hpos B₁ hB₁
  have hW1 := hWpos B₁ hB₁
  refine ⟨W B₁ / ω B₁, by positivity, fun B hB => ?_⟩
  have hωB : (0 : ℚ) < ω B := by exact_mod_cast hpos B hB
  have hWB := hWpos B hB
  have hL0 : (0 : ℚ) < L := by exact_mod_cast hL
  have up := hpair B hB B₁ hB₁
  have lo := hpair B₁ hB₁ B hB
  have e : W B / (W B₁ / ω B₁) = W B * ω B₁ / W B₁ := by field_simp
  change |W B / (W B₁ / ω B₁) - ω B| ≤ 1 / (L : ℚ) * ω B
  rw [e, abs_le]
  have hε : (0 : ℚ) ≤ 1 / (L : ℚ) := by positivity
  constructor
  · -- lower bound: W B ω B₁ / W B₁ ≥ ω B / (1 + 1/L) ≥ (1 - 1/L) ω B
    rw [le_sub_iff_add_le, le_div_iff₀ hW1]
    have h1 : (1 - 1 / (L : ℚ)) * (1 + 1 / (L : ℚ)) ≤ 1 := by nlinarith
    have hWBω : 0 ≤ W B * ω B₁ := by positivity
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hW1]
    nlinarith

end Lemma3

end FranklA
