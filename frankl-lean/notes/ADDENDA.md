# Addenda (2026-11-25): constants, FC-families, searches

**Partial research; the union-closed sets conjecture itself remains open.** Everything here concerns the
monotone-weighted form (weighted FUNC, "MWF") and its hereditary dual ("HW") from [PROOF.md](PROOF.md).
**Formalization (updated 2026-11-28, see [../VERIFICATION.md](../VERIFICATION.md)).** Theorem C is
`FranklG.transfer`. Corollary C1 is `FranklK.union_closed_weighted`, with its dual form in
`FranklC1.hereditary_golden`; for arbitrary ground types they are `FranklC1.union_closed_weighted_any`
and `FranklC1.hereditary_golden_any`. Theorem B is `FranklOpt.theorem_B` and `theorem_B_optimal`. The
Lemma of §3 is `FranklA.weighted_of_certified`, stated for certified configurations. A Lean
formalization of Poonen's characterization of FC-families is `FranklPoonen.poonen`. It was preceded by
the Isabelle/HOL formalization of both certificate directions by Marić, Vučković and Živković
(arXiv:1902.08765, 2019; note added 2026-11-28). So the conclusion of §3 for families
containing an FC-family is `FranklPoonen.weighted_of_fcFamily`. The form of Poonen's condition in
Bruhn–Schaudt, Theorem 16 (test families with 𝒦 = ℒ ⊎ 𝒦), agrees with the criterion of §3 only when
∅ ∈ ℒ (`FranklPoonen.poonen_theorem`, `FranklPoonen.poonen_eq_form_needs_empty`). Poonen's paper was
not consulted. Corollary C2 is conditional and is not formalized. §4 is computational and not
formalized. In §5, the parenthetical equivalence is `FranklA.matching_iff_dominates` and the last
sentence is `FranklA.cyc5Up_no_matching` (an explicit up-set on ℤ/5); the observation itself is unproved. Sections 1–3 were
re-derived and attacked by an
independent Claude Fable 5.2 referee agent (no error found; its corrections to scope and wording are
incorporated). The numbers in Section 4 are computational, not formal. The first row of the table is an exact
computation, checked by integer max-flow; the other rows are evidence only.

W(c): for every finite union-closed family F and every monotone weight ω: F → ℝ≥0 that is positive on a
nonempty member, some element x satisfies Σ_{A∋x} ω(A) ≥ c·Σ_A ω(A). (W(1/2) is weighted FUNC.)

## 1. Entropy bounds transfer to monotone weights

**Theorem C.** Let 0 < c ≤ 1. Suppose that for every probability distribution P on 2^[n] with H(P) > 0 whose
marginals are all at most some u < c there is a coupling (A, B) with both marginals P and H(A ∪ B) > H(A).
Then W(c) holds.

*Proof.* Let V = {ω > 0}. By monotonicity V is an up-set of F, hence union-closed, and it has a nonempty
member. Put Z = Σ_V ω and P = ω/Z on V; the marginal of x under P is its weight share. Assume every share is
< c. P is not a point mass (a point mass sits on one nonempty set, whose elements have share 1), so H(P) > 0.
Take the coupling from the hypothesis and let Q be the law of A ∪ B, a distribution on V. Since A ∪ B ⊇ A and
both are in V, ω(A ∪ B) ≥ ω(A) surely, so E_Q[log ω] ≥ E_P[log ω]. By the Gibbs identity on the finite set V,
H(Q) + E_Q[log ω] = log Z − KL(Q‖P) ≤ log Z = H(P) + E_P[log ω]. Hence H(Q) ≤ H(P), a contradiction. ∎

Only two facts about the coupling are used: both marginals equal P, and the entropy inequality is strict.

**Corollary C1 (unconditional).** W((3−√5)/2) holds. Chain: Theorem C and Theorem 2 of W. Sawin,
*An improved lower bound for the union-closed set conjecture*, arXiv:2211.11504, which is stated for independent
samples A, B from an arbitrary distribution with marginals ≤ u and gives H(A∪B) ≥ H(A)·H(2u−u²)/H(u) for
u ≤ (3−√5)/2, a factor > 1 when u < (3−√5)/2. By LP duality: there is a probability vector w on the ground
set with Σ_{A∈V} w(A) ≥ ((3−√5)/2)·|V| for every up-set V of F.

**Corollary C2 (conditional, unchecked).** Yu (arXiv:2212.00658), Cambie (arXiv:2212.12500), Liu
(arXiv:2306.08824), Jiang (arXiv:2609.08291) and Costa–Sadhu (arXiv:2610.02295) prove unweighted constants up
to 0.38288525. Theorem C transfers such a constant c to monotone weights, giving W(c), provided the
underlying entropy inequality is proved in the form E(c): for an arbitrary law P with marginals < c, some
self-coupling of P strictly increases entropy. We have not checked, paper by paper, that the published
proofs give E(c). The abstracts leave this open. Jiang's abstract also describes a global coupling built by
balancing inverse union multiplicities, which depends on the family and not only on the law. Yu states its
general bounds in optimization form. Costa–Sadhu work within Liu's framework. So W(0.38288525) would need
all of the following:

1. each inequality used is proved in E(c) form, for arbitrary laws;
2. the numerically verified hypotheses on which part of Liu's improvement rests (Liu's abstract: "Under
   numerically verified hypotheses") hold, as far as Costa–Sadhu rely on them;
3. the computer-assisted proofs of the two 2026 preprints are correct. We re-ran Jiang's verification program
   but did not audit its interval arithmetic.

None of this is formalized.

*Notes added 2026-11-28 (literature audit, [`../review-lit/REVIEW.md`](../review-lit/REVIEW.md)).*
An unrefereed Zenodo preprint of A. Sadhu and T. Ursin (doi:10.5281/zenodo.23322346, 12 Oct 2026) claims
the unweighted constant 0.382977; it was not checked. One open lead, not a result: Yu
(arXiv:2212.00658, p. 5) relaxes the uniform law to arbitrary laws with marginals at most t and defines
Γₙ(t) as an infimum over such laws of a supremum over couplings of H(Zⁿ)/H(Xⁿ). That resembles E(c). If
Yu's bound 0.38234 is proved for Γₙ(t) in this generality, Theorem C would give W(0.38234). This has not
been checked.

Prior art: a bounded search found no statement of weighted FUNC with an entropy constant. The audit of
2026-11-28 found none either. Related: C. Harrafa (HAL hal-05727548, 2026) proves weighted FUNC with
constant 1/2 for strictly positive monotone weights under an additional "hereditary correlation
condition" (abstract read only).

## 2. Optimal constants

Let c* be the infimum, over union-closed families with a nonempty member, of the maximum element frequency.
**Theorem B (hand proof).** If c* is attained by a family H₀, then W(c*) holds; hence, under that hypothesis,
weighted FUNC and FUNC have the same optimal constant (W(c) ⇒ FUNC(c) is trivial: take ω ≡ 1).

*Proof.* c* > 0 because H₀ has a nonempty member. ∅ ∈ H₀: otherwise H₀ ∪ {∅} is union-closed with every
frequency multiplied by |H₀|/(|H₀|+1), contradicting the definition of c*. Let b = |H₀| and let g: F → ℕ be
monotone with minimum 0. The extension has members A ∪ (S_1,…,S_{g(A)}) with S_j ∈ H₀ on disjoint copies of the
ground set of H₀ and ∅ in the unused coordinates; it is union-closed (the coordinates beyond g(A) and g(A′)
but within g(A ∪ A′) are ∅, which is where ∅ ∈ H₀ is used) and has Σ_A b^{g(A)} members. An old element has
frequency equal to its share under the weight b^g. A new element (y, j) has frequency exactly
f_{H₀}(y)·(share of {A : g(A) ≥ j}) ≤ c*(1 − δ) < c*, where δ > 0 is the share of the level g = 0. By the
definition of c* some element has frequency ≥ c*, so it is an old one: W(c*) holds for the weights b^g. Lemma 2
(symmetric power) is unchanged, and Lemma 3 holds with a = ⌊q·log_b(ω/ω_min)⌋ and b^{2/q} ≤ 1 + ε/3: its
equidistribution step uses only that q is prime and a is not constant mod q, not the base. For a real monotone
weight whose shares are all < c*, fix the approximation first (old shares stay < c*), then δ > 0 for that fixed
g. ∎
The extension with fibre H₀ is T. Fritz's "fibre bundle" construction from Polymath11 (FUNC1
#comment-154199, 5 Feb 2016; described in FUNC2, 8 Feb 2016) with fibre H₀^{g(A)} over A (credit added
2026-11-28). As in Lemma 1 of PROOF.md, the normalisation min g = 0 is what makes the new elements rare.
The non-attained case is open (one would need families within ε of c* with ε beating a dilution factor that
decays with the size of the family).

## 3. FC-families transfer

A *certified configuration* is (X, 𝔅, c): 𝔅 ⊆ 2^X, c: X → ℝ≥0, c(X) > 0, such that every union-closed
𝒢 ⊆ 2^X closed under union with the members of 𝔅 satisfies Σ_{A∈𝒢}(2c(A) − c(X)) ≥ 0 (Poonen's criterion).

**Lemma.** If a union-closed family F contains every set of 𝔅 as a member and ω ≥ 0 is monotone on F, then
Σ_{x∈X} c_x(2d_x − T) ≥ 0, where d_x = Σ_{A∋x} ω(A) and T = Σ_A ω(A). So weighted FUNC holds for every family
containing an FC-family.

*Proof.* Partition F by the part R = A∖X outside X. The trace class 𝒢_R = {A ∩ X : A∖X = R} is union-closed
and closed under union with members of 𝔅, and ω_R(S) = ω(S ∪ R) is monotone on it. Each level set
{S ∈ 𝒢_R : ω_R(S) ≥ θ} is an up-set of 𝒢_R, hence again union-closed and closed under union with 𝔅, so the
criterion applies to it. Integrate over θ and sum over R. ∎

## 4. Searches for a weighted counterexample (none found)

A union-closed family with a monotone weight in which every element has share < 1/2 would disprove Frankl's
conjecture. Searched, with no violation:

| Region | Method | Extent |
|---|---|---|
| all families on ≤ 6 points | exact rational HW certificates checked by integer max-flow (`../checks/exact_hw.py`), isomorphism classes, size-1/2 reduction at n = 6 | exhaustive |
| n = 7 | CP-SAT, integer weights ≤ 12; MILP with real weights (floating point) | exhaustive for those weights |
| n = 8 | CP-SAT with FC-family exclusions (solver verdict, no DRAT proof checked; relies on the n ≤ 7 results for the twin-free reduction; support-6 certificates checked by two solvers, not by enumeration) | integer weights ≤ 4 only |
| vertex-transitive families, n ≤ 24 | exact min-cut, uniform w | 1.63M families in exhaustive runs, 2.75M in partial/sampled runs (counts include repeats; families above a size cap were skipped) |
| families with 2–3 point orbits, n ≤ 25, at most 598 members | exact min-cut certificate at a rational orbit weighting | 1.58M in exhaustive runs (larger closures skipped), 6.8M in partial runs |

## 5. Vertex-transitive families

The transitive case of Frankl's conjecture is open (Aaronson–Ellis–Leader, arXiv:2010.08795, prove it for the
family generated by the cyclic translates of any fixed set, as the abstract says; their Theorem 2 covers all
unions of translates of one nonempty set R in a finite abelian group). Observed in about 0.6 million tests of transitive families (random draws, with repeats), with no
failure: there is a bijection φ of the family with S ∪ φ(S) equal to the ground set (equivalently, a uniformly
random member stochastically dominates the complement of a uniformly random member). Unproved. The equivalence in parentheses is Hall's theorem (`FranklA.matching_iff_dominates`, for any
family). One reading of the analogous claim restricted to up-sets (the original note did not define it; this reading is the formalizer's) is false: an up-set V of a transitive family need not
have a bijection φ: V → V with S ∪ φ(S) = U. Example: on ℤ/5, the family generated by the translates of
{0,1}, and its up-set of the members containing {0,1}; four of its seven members miss 3 and three contain
it (`FranklA.cyc5Up_no_matching`). This is A. Edgington's example (FUNC3 #comment-154685, 20 Feb 2016:
the 7 members containing {2,3}, in which 0 lies in only 3), rotated; he used it to show that "uniform
weighted FUNC" is false (credit added 2026-11-28). This reading is weak: a matching on an up-set already requires every point to lie in at least half of its members, and the example fails only that count (review-4, M2).
