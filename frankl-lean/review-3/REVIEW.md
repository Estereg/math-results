# Review 3: F2 formalizations (Poonen, real kernel, C1 on any ground type)

Date: 2026-11-28. Hostile referee pass over `lean/FranklPoonen.lean`, `lean/FranklKernelR.lean`,
`lean/FranklC1Any.lean`, `lean/AuditF2.lean` and the "F2 formalizations" section of
`frankl-lean/VERIFICATION.md`. I edited nothing outside `frankl-lean/review-3/`. Files here:

* `REVIEW.md`: this report.
* `check_eq_form.py`: an independent script check of the "=" form claim (§2.2).
* `Review3.lean`: scratch Lean. It restates Bruhn–Schaudt Theorem 16 in my own definitions and
  derives it from the agent's theorem. It also refutes the literal ∅-free Theorem 16 without
  using `poonen`.
* `build.log`, `auditF2.out`: raw outputs.

## 1. Verdict table

| Declaration | Claimed result | Statement faithful? | Notes |
|---|---|---|---|
| `FranklPoonen.FCFamily` (def) | FC-family (B–S §5, "Frankl-complete") | **yes** | "every UC 𝒜 ⊇ 𝔅, on any ground type, has an abundant x ∈ X". This is the "abundant in [k]" reading of B–S (i) (F3). |
| `FranklA.Certified` (def) | paper Def. 7.1 | **yes** | Word for word: c ≥ 0 on X, c(X) > 0, 𝔅 ⊆ 2^X, every UC 𝒢 ⊆ 2^X closed under ∪ with 𝔅 has Σ(2c(G) − c(X)) ≥ 0. |
| `poonen` | Poonen: FC-family ⇔ certificate | **yes** | In the generality of Def. 7.1: any X ⊇ ⋃𝔅, any 𝔅, real c. |
| `poonen_rat` | same, rational c | **yes** | |
| `poonen_theorem` | B–S Theorem 16 | **yes, with ∅ ∈ ℒ added and "ℒ UC" dropped** | Universe X = ⋃ℒ, Σc = 1, 𝒦 = ℒ ⊎ 𝒦, ½\|𝒦\| ≤ Σ cᵢ\|𝒦ᵢ\|. The hypothesis ∅ ∈ ℒ is necessary (next row). |
| `poonen_eq_form_needs_empty` | literal "=" form false without ∅ | **yes, independently confirmed** | By hand, by script and by a `decide`-checked explicit family (§2.2). |
| `not_fcFamily_triangle` | {[3]} is not FC | **yes** | Re-derived without `poonen` (`Review3.not_fc_direct`). |
| `weighted_of_fcFamily` | paper §7: weighted FUNC for UC F ⊇ an FC-family | **yes** (slightly stronger) | No positivity hypothesis on ω. x ∈ X, and x ∈ U(F) automatically once \|ω\| > 0. |
| `FranklA.IsKernelR` (def) | paper Def. 2.1(iv), real | **yes** | K ≥ 0 on F×F, K ≠ 0 ⇒ A ⊆ B, rows = 1, columns ≤ 2w(B). |
| `kernel_iff_hereditaryR` | Prop. HK, real w | **yes** | Any family F (not necessarily UC), hypothesis w ≥ 0 on U(F): exactly as in the paper. |
| `KFR`, `frankl_iff_kfr`, `hwr_iff_kfr`, `kf_iff_kfr` | Theorem A (a) ⇔ (e), real w, K | **yes** | KFR asks w ≥ 0 everywhere, which is harmless. `Frankl` (FranklA.lean:32) was re-read and is the standard statement. |
| `union_closed_weighted_any` | Cor. C1, weighted | **yes** | Any universe `Type u`, only `DecidableEq`, x ∈ ⋃F, ω monotone, ≥ 0, positive on a nonempty member. |
| `hereditary_golden_any` | Cor. C1, dual form | **yes** | A probability vector on ⋃F (w ≥ 0 everywhere, Σ over ⋃F = 1). Values off ⋃F do not enter. |
| Build / axioms / forbidden scan | VERIFICATION claims | **confirmed** | §3. |

**Overall: accept.** No statement is wrong, vacuous or weaker than claimed. All findings concern
documentation (§4).

## 2. Fidelity

### 2.1 Source for Poonen's theorem

* Poonen 1992: **not reached**. `math.mit.edu/~poonen/papers/union.pdf` returns 404, and the
  paper is absent from the index there. I did not try other hosts. Neither the agent nor I checked
  the original wording.
* Bruhn–Schaudt, arXiv:1309.3297v2: reached. I ran `pdftotext` on the PDF.
  * Theorem 16, verbatim (p. 15–16): "Let ℒ be a union-closed family with universe [k]. The
    following statements are equivalent: (i) Every union-closed family 𝒜 containing ℒ satisfies
    the union-closed sets conjecture. In particular, 𝒜 has an abundant element in [k]. (ii) There
    are reals c₁,…,c_k ≥ 0 with Σcᵢ = 1 such that for every union-closed family 𝒦 ⊆ 2^[k] with
    𝒦 = ℒ ⊎ 𝒦 it holds that Σ cᵢ|𝒦ᵢ| ≥ ½|𝒦|."
  * ⊎ is defined in §4 as 𝒜 ⊎ ℬ := {S ∪ T : S ∈ 𝒜, T ∈ ℬ}.
  * §2 states the ∅ convention only as an option: "if necessary, we may always assume a
    union-closed family to include the empty set as a member". It is not a standing assumption.
  * "Abundant" means |𝒜ₓ| ≥ ½|𝒜|.

`PoonenWeights` matches (ii) symbol by symbol: `uplus` is ⊎, the universe is ℒ.biUnion id = U(ℒ),
and the quantifiers are in the same order: ∃c, then ∀𝒦. `FCFamily (ℒ.biUnion id) ℒ` matches the
operative clause of (i). `Review3.bs16` restates Theorem 16 independently and derives it from
`poonen_theorem`:

* universe `range k` over ℕ;
* ℒ embedded into an arbitrary `γ : Type` by an embedding `ℕ ↪ γ`;
* the inequality |𝒜|/2 ≤ |𝒜ᵢ| over ℝ;
* (ii) written with `(ℒ ×ˢ 𝒦).image (·.1 ∪ ·.2)` and |𝒦|/2.

The derivation compiles, with the axioms [propext, Classical.choice, Quot.sound].

### 2.2 The "=" form needs ∅ ∈ ℒ: confirmed

**By hand.** Let ℒ = {[3]}.

* ℒ ⊎ 𝒦 = {[3] ∪ K : K ∈ 𝒦}, which is {[3]} when 𝒦 ≠ ∅. So 𝒦 = ℒ ⊎ 𝒦 forces 𝒦 ∈ {∅, {[3]}}.
* Both cases satisfy (ii) for every probability vector c: 0 ≥ 0 and 1 ≥ ½. So (ii) holds with
  c ≡ 1/3.
* (i) fails. The closure form admits 𝒢ᵢ = {∅, {i}, [3]}, and Σ_{G∈𝒢ᵢ}(2c(G) − c(X)) = 2cᵢ − c(X).
  The sum over i = 0, 1, 2 is −c(X) < 0, so no certificate exists.
* Explicitly, B–S's own family A₃ (survey §4) is UC, contains [3], and has no abundant element of
  [3]. So the survey contains its own counterexample to the literal Theorem 16.

**Script** (`python3 -I check_eq_form.py`, all 14 checks PASS):

* The only UC 𝒦 ⊆ 2^[3] with 𝒦 = ℒ ⊎ 𝒦 are ∅ and {[3]}.
* With ℒ₀ = {∅, [3]}, the family {∅, {0}, [3]} is admissible, and c ≡ 1/3 gives 4/3 < 3/2.
* Farkas: the total coefficient of each c_x over the three 𝒢ᵢ is −1.
* B–S A₃ has |A₃| = 27, is UC, and each i ∈ [3] lies in 13 members, with 26 < 27.
* The Lean `poonenFamily` with one tag per 𝒢ᵢ (m = 1) has 19 members, is UC, and each x lies in
  9 members, with 18 < 19.
* For every UC ℒ on [3] (14 762 pairs (ℒ, 𝒦)) and on [4] (24 596 640 pairs) with ∅ ∈ ℒ,
  "𝒦 = ℒ ⊎ 𝒦" ⇔ "𝒦 closed under ∪ with ℒ". This is the lemma `hcl` in `poonen_theorem`.
* Without ∅ the two forms differ on 1 665 pairs on [3] and on 1 116 071 pairs on [4].

**Lean, independent of `poonen`.** `Review3.bs16_literal_false` proves four things: {[3]} is UC,
its universe is `range 3`, it satisfies B–S (ii), and it fails B–S (i). The failure of (i) comes
from an explicit 19-member family `P19` checked by `decide` (union-closed, |P19| = 19,
each of 0, 1, 2 in 9 members). Only (ii) reuses the agent's `poonen_eq_form_needs_empty.1`, and
the hand argument above covers that part.

### 2.3 Definitions, hypotheses, generality, vacuity

* **`FCFamily`.**
  * It quantifies over every `γ : Type`, every `DecidableEq γ`, every injective `e : α → γ` and
    every UC `F` with e(𝔅) ⊆ F.
  * It is not vacuous. `not_fcFamily_triangle` refutes it, and `fcFamily_of_certified` proves it
    for certified (X, 𝔅). Every {X} with 1 ≤ |X| ≤ 2 has a certificate
    (`FranklLocal.certified_small`), so `FCFamily X {X}` holds for such X.
  * The edge cases agree on both sides. With 𝔅 = ∅ or 𝔅 = {∅}, F = {∅} is allowed, so
    `FCFamily` is false. 𝒢 = {∅} is admissible, so no certificate exists either.
* **`Certified` / `admissible`.** `admissible X 𝔅` is the same filter as the ∀𝒢 domain of
  `Certified`. The normalization c(X) > 0 is equivalent to Σc = 1 by scaling, which is done in
  `poonen_theorem`.
* **Hypotheses.**
  * `B ⊆ X` for B ∈ 𝔅 is needed, and it is also a conjunct of `Certified`.
  * `∅ ∈ ℒ` is needed for the "=" form (§2.2).
  * ℒ union-closed is not needed. Dropping it generalizes the theorem.
  * `poonen` allows X ⊋ ⋃𝔅, exactly like Def. 7.1. This is a true generalization, and it gives
    the B–S universe when X = ⋃ℒ.
* **Universe generality.**
  * `poonen`, `FCFamily` and the kernel results use `Type`. Finite families relabel into ℕ, so
    no mathematical content is lost (F4).
  * `FranklC1Any` is universe-polymorphic (`Type u`), as claimed.
* **Kernel.**
  * `kernel_iff_hereditaryR` takes any family F and w ≥ 0 on U(F), exactly as Prop. HK.
  * `hereditary_of_kernelR` does not even need w ≥ 0.
  * Off F × F, K is unconstrained, which is irrelevant.
  * `KFR` requires `∀ x, 0 ≤ w x` and Σ over ⋃F = 1. This is a probability vector on U(F),
    extended to all of β.

## 3. Build and audit (reproduced)

* `lake build FranklKernelR FranklC1Any FranklPoonen` (with the flock / systemd-run prefix):
  `Build completed successfully (2429 jobs)`, exit 0 (`build.log`). The new modules were
  replayed from cache. To rule out a stale cache, I recompiled each one from source with
  `lake env lean <file>`:

  | File | Exit | Time |
  |---|---|---|
  | `FranklPoonen.lean` | 0 | 9 s |
  | `FranklKernelR.lean` | 0 | 25 s |
  | `FranklC1Any.lean` | 0 | 17 s |

* `lake env lean AuditF2.lean`: exit 0. Its output (`auditF2.out`, 93 lines after dropping the
  `module system` warnings) is **byte-identical** to the `#print`/`#check`/axioms blocks in
  VERIFICATION.md. Every axiom line:
  ```
  'FranklPoonen.poonen' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FranklPoonen.poonen_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FranklPoonen.poonen_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FranklPoonen.not_fcFamily_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FranklPoonen.poonen_eq_form_needs_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FranklPoonen.weighted_of_fcFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FranklPoonen.certified_map' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FranklA.hereditary_of_kernelR' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FranklA.kernel_of_hereditaryR' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FranklA.kernel_iff_hereditaryR' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FranklA.hwr_iff_kfr' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FranklA.frankl_iff_kfr' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FranklA.kf_iff_kfr' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FranklC1.union_closed_weighted_any' depends on axioms: [propext, Classical.choice, Quot.sound]
  'FranklC1.hereditary_golden_any' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
* `python3 -I scripts/lean_forbidden.py lean`: no output, exit 0.
* `Review3.lean`: compiles. `bs16`, `bs16_literal_false` and `not_fc_direct` use only
  [propext, Classical.choice, Quot.sound].

## 4. Findings

| # | Severity | Finding | Fix |
|---|---|---|---|
| F1 | Low (doc) | `papers/frankl/weighted-union-closed.tex` is stale. §7 (l. 472) and "Not formalised" (l. 558) say Poonen's theorem is not formalised. The Lean table lists Prop. HK as "rational w" (l. 531) and Cor. C1 as "`Fintype` ground type" (l. 540–541). The paper is conservative but now wrong about the state of the formalization. | Update §7, the "Not formalised" list and the Lean table. When citing the "=" form (l. 440, 472), add "for ℒ ∋ ∅". |
| F2 | Low (doc) | VERIFICATION.md l. 466 says the three modules are "not yet in `defaultTargets`". `lean/lakefile.toml` lists all three (and FranklLP … FranklOpt) in `defaultTargets`, so CI's `lake build` builds them. | Replace the parenthesis with "each a `[[lean_lib]]` in `defaultTargets`". |
| F3 | Info | B–S (i) literally reads "satisfies the union-closed sets conjecture. In particular, 𝒜 has an abundant element in [k]". `FCFamily` formalizes the second, stronger sentence. That is the only reading under which Theorem 16 is Poonen's result: the first sentence alone would make (i) hold for every ℒ if FC is true. Poonen 1992 itself was not checked by anyone. | Add one sentence to VERIFICATION G1 naming the reading chosen and that the 1992 text remains unchecked. |
| F4 | Nit | `poonen` and `FCFamily` live in `Type` (universe 0), for α and for the test ground types γ. This is harmless mathematically, but unlike `FranklC1Any` they are not universe-polymorphic. | None required. Optionally mention it in VERIFICATION. |
| F5 | Nit | VERIFICATION l. 480–481: "No nontriviality hypothesis is needed, because F = {∅} already fails when X = ∅" is muddled. The real reason: if 𝔅 has a nonempty member, then F ≠ {∅} automatically. Otherwise F = {∅} is a legal test family, `FCFamily` is false, and so is `Certified` (𝒢 = {∅}). Both sides agree. | Reword. |

I found no correctness, fidelity or vacuity issues in the Lean statements.

## 5. Proof sanity (spot checks)

* **`decide`** appears only in `not_fcFamily_triangle`, on 3-member families of subsets of {0,1,2}
  (membership, subset and union-closedness facts). These are tiny. There is no `decide` on large
  objects, and no `native_decide` or `set_option maxHeartbeats` in the three files.
* **`classical`** appears only as a tactic inside proofs (`certified_of_fcFamily`,
  `kernelSet_nonempty`, both C1Any theorems). No definition is made decidable classically in a way
  that changes its meaning. `pushWeight` is `noncomputable` only because of ℝ.
* **Hard direction of `poonen`.** I checked the construction against the script.
  * Ville's alternative is applied over ℚ to the finite set `admissible X 𝔅`, and the
    denominators are cleared.
  * The tags are `I = Σ 𝒢, range (m·n_𝒢)` with m = 2·2^|X| + 1.
  * The imbalance decomposes as imb(closure) + Σⱼ imb(𝒢ⱼ) + imb(2^X), with the first and last
    terms ≤ 2^|X| each. The tag sets ∅, I∖{j} and I are pairwise distinct when |I| ≥ 2, which is
    proved.
  * The resulting family is UC (the nine-case `poonenFamily_unionClosed`) and contains 𝔅. No
    shortcut definition trivializes it.
  * The m = 1 instance (19 sets) behaves as claimed in Python and in Lean (`P19`).
* **`kernel_of_hereditaryR`.**
  * The rational upward rounding keeps the hereditary inequality, since w ≤ w' only increases
    the left side.
  * The column slack is ≤ |B|·δ ≤ ε/2.
  * The slack sets are closed subsets of a compact box, nested, and each nonempty, so their
    intersection is nonempty (`IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed`).
  * The limit kernel satisfies the column bound by `le_of_forall_pos_le_add`. The argument is
    sound.
* **`FranklC1Any`.**
  * Both theorems transport to `Option (Fin |U|)` through `encode`, which is injective on U, and
    then call the existing Fintype theorems.
  * The case where the image element is `none` (outside e(U)) is excluded by the positivity of
    the total weight and √5 < 3.
  * The pullback w ∘ e sums to 1 over U because e(U) = ⋃F′.

## 6. Explicit answers: does each theorem faithfully state the claimed result?

* `poonen`: **yes**.
* `poonen_rat`: **yes**.
* `poonen_theorem`: **yes**. It is B–S Theorem 16 under the necessary extra hypothesis ∅ ∈ ℒ,
  without the unneeded hypothesis that ℒ is UC. It formalizes the "abundant in [k]" reading of
  (i).
* `poonen_eq_form_needs_empty`: **yes**. The claim is true, and I confirmed it independently by
  hand, by script and in Lean without `poonen`.
* `weighted_of_fcFamily`: **yes**. It is the paper's §7 claim, slightly strengthened.
* `kernel_iff_hereditaryR`: **yes**. It is Prop. HK with real w and K.
* `frankl_iff_kfr`: **yes**. It is Theorem A (a) ⇔ (e) with a real kernel.
* `union_closed_weighted_any`: **yes**. It is Cor. C1 (weighted) for any ground type and
  universe.
* `hereditary_golden_any`: **yes**. It is Cor. C1 (dual form) for any ground type and universe.
