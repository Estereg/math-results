# Kernel replay and prior-art search

Date: 2026-11-26. Scope: `FranklK.union_closed_weighted`, `FranklK.union_closed_freq` and the modules
`FranklG`, `FranklH`, `EntIneq`, `FranklJ`, `Sharp1`, `FranklK`.
No `.lean` file was modified. Nothing was built or written inside the package except this file.
Scratch files lived in a session scratch directory outside the package (`$S` below).

> **Note added 2026-11-28 (literature audit, [`review-lit/REVIEW.md`](review-lit/REVIEW.md)).** Two
> statements below are out of date, and one credit is incomplete.
> * Conclusion item 4 ("no Lean, Isabelle or Coq formalization of the family-level `(3 − √5)/2`
>   theorem") is superseded. The open-math-agents registry (github.com/lefttosolve2/open-math-agents,
>   directory `proofs/`) merged a Lean proof of formal-conjectures' `Constant6a.c6a_lower_bound_first`,
>   `(3 − √5)/2 ≤ C6a`, on 2026-11-27 (PR #2846, 05:23 UTC), and of larger constants up to
>   `0.38273 ≤ C6a` (PR #2871, 17:05 UTC). nuki019/union-closed-03830 (created 2026-11-26) claims
>   Lean proofs of larger constants. All of these are unweighted, and none was checked here. In the
>   sources searched, no formalization of the *weighted* bound other than this package's was found.
> * Poonen's FC-family theorem had been formalized in Isabelle/HOL before this package's
>   `FranklPoonen`: Marić, Vučković and Živković, arXiv:1902.08765 (2019), Theorems 1 and 2.
> * The question FUNC ⇒ weighted FUNC (relevant to Result 1) was first asked by W. T. Gowers on
>   26 January 2016 (#comment-153830 on "Frankl's union-closed conjecture — a possible Polymath
>   project?"), after a failed proof by T. Bloom (#comment-153807, 25 January 2016). Fritz's comment
>   of 18 March 2016, quoted below, restates it.

## Summary

* **Replay: passed.** The six modules replay through the Lean kernel (`leanchecker`, exit 0), and the
  two theorems with their whole dependency cone (28 917 declarations, Mathlib included) are accepted by
  the external Rust checker `nanoda_bin` with only `propext`, `Classical.choice`, `Quot.sound` permitted.
  Both checkers reject a deliberately false theorem (negative control).
* **Mathlib checkout: unmodified** relative to the pin (`git status` empty, `HEAD` equals the manifest
  revision), for Mathlib and all eight other dependencies.
* **Prior art.** The *statement form* is not new: the monotone-weighted conjecture with constant 1/2 is
  Polymath11's "weighted FUNC" (Gowers, FUNC3/FUNC4, February 2016). The statement with constant
  `(3 − √5)/2` was **not found stated** in this bounded search. It **follows in a few lines** from the
  published entropy theorem for arbitrary distributions (Sawin, Theorem 2) plus Gibbs' inequality, so
  it is best described as an easy corollary of known results, likely folklore-level. No novelty should
  be claimed beyond "we did not find it written down".
* **Not done:** `lean4checker` built from source (no tag for v4.35.0), a replay of all of Mathlib,
  `lean4lean` (binary incompatible with the `.olean` files), a full read of every Polymath11 comment,
  several sources listed in the last section.

## Part 1: kernel replay

### State checked

`lake build --no-build` reports `All targets up-to-date (2317 jobs)`, so the `.olean` files correspond
to the current sources. Checksums (sha256) at the time of the replay:

```
6b221a3549c07cba6f79ad5dec40de7cfb376267d62bd99cb7731f11708e6e47  FranklG.lean
1469f9adc9a229859a0a178151a0af1edc0314d4341e07bffa95c1af95e25260  FranklH.lean
aa6c928e78f8e98a509757de382efb73b3398b3548b38ad649286625794ec533  EntIneq.lean
f3b8d03a19f65a4763d895f9b4d99e7a4ae3c4f8c3c9b5c3e3bbbd00a6cee811  FranklJ.lean
f4678903230db3ba941f4e5d05df80ec69d306a1b86a359d3081c91d15ec039e  Sharp1.lean
7cff992553a82970d93d3628f77ebb8a4e3f80f68c9264c13cf2f891b8991279  FranklK.lean

ea6b1cbf2e6892f46d917c54d0bc88b74a577cfba2fea763c20e29c606210f4d  .lake/build/lib/lean/FranklG.olean
db6fb7345b5cbe9eaa98cf54e0b5516f8ff967de375e955565958b50072e42c7  .lake/build/lib/lean/FranklH.olean
fc6616a8a55adfb9a1250952db7fcc7e637a2571f66475323e446ee41e3accae  .lake/build/lib/lean/EntIneq.olean
f3230ad8408478db076165ec85f6925a5a00b95db170f98267d4816b40bc8a9a  .lake/build/lib/lean/FranklJ.olean
cad8974d25d3554319d2d02e957c0def206740b3bcc8aefff103aa6eb6b325b9  .lake/build/lib/lean/Sharp1.olean
a9c327091c6ad8213b1642bdf0a411b97933e55e2d0a37bc176ed6840c47e2a5  .lake/build/lib/lean/FranklK.olean
```

These source checksums differ from the ones in `REFEREE.md`, as the README says they should (the
cleanup after the referee report).

### Which checker

`lean4checker` could not be used as a separate build: `git ls-remote --tags` on
`github.com/leanprover/lean4checker` shows tags up to `v4.29.0-rc8` and no `v4.3x` tag or branch. I did
not try to port an older tag to 4.35.0. The same tool ships inside the toolchain as `leanchecker`
(`~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/leanchecker`), and I used that.

The toolchain `bin` directory also holds `leanexport` (lean4export 3.1.0, reports Lean githash
`eb6cafb7290e`, the toolchain's commit), `nanoda_bin` 0.4.19, `lean4lean`, `con-leche`, `con-ron` and
`leanchecker-paranoid`. I used the binaries as found. I did not build any of them from source and
cannot vouch for their provenance.

### Replay 1: `leanchecker` (Lean's own kernel, re-run on the stored declarations)

```
$ cd lean-a
$ lake env leanchecker FranklG FranklH EntIneq FranklJ Sharp1 FranklK
$ echo $?
0
```

No output, exit status 0, 55 s wall. This re-typechecks every declaration of the six modules in the
kernel, taking the imported modules (Mathlib, core) as given. It is independent of the elaborator and
of tactics, but it uses the same kernel implementation as `lean`.

Negative control. A scratch file adds `theorem bogus_false : False := True.intro` with
`debug.skipKernelTC` (so it compiles), then:

```
$ LEAN_PATH="$S/neg:$(lean --print-libdir)" leanchecker Bogus
leanchecker found a problem in Bogus
uncaught exception: while replaying declaration 'bogus_false':
(kernel) declaration type mismatch, 'bogus_false' has type
  True
but it is expected to have type
  False
exit 1
```

So a silent exit 0 is a real pass.

### Replay 2: export + `nanoda_bin` (independent kernel written in Rust)

```
$ lake env leanexport FranklK -- FranklK.union_closed_weighted FranklK.union_closed_freq > $S/export/frankl.ndjson
exit 0     (161 508 376 bytes, 3 009 218 lines, sha256 f1bdf856…cacbff1)
$ nanoda_bin $S/export/nanoda.json
```

Configuration: `permitted_axioms = [propext, Classical.choice, Quot.sound]`,
`unpermitted_axiom_hard_error = true`, `nat_extension = true`, `string_extension = true`, and the two
theorems pretty-printed. Output (complete, exit 0, 11 s):

```
theorem FranklK.union_closed_weighted (α : Type 0) :
  forall [inst… : Fintype α] [inst… : DecidableEq α] (F : Finset (Finset α)),
  (forall (A : Finset α),
    Membership.mem F A → (forall (B : Finset α),
    Membership.mem F B → Membership.mem F (Union.union A B))) →
  (forall («ω» : Finset α → Real),
  (forall (A : Finset α), Membership.mem F A → LE.le (OfNat.ofNat 0) («ω» A)) → (forall (A : Finset α),
    Membership.mem F A → (forall (B : Finset α),
    Membership.mem F B → LE.le A B → LE.le («ω» A) («ω» B))) →
  Exists
      (fun (A : Finset α) => And (Membership.mem F A) (And (Finset.Nonempty A) (LT.lt (OfNat.ofNat 0) («ω» A)))) →
  Exists
    (fun (x : α) =>
    LE.le
      (HMul.hMul (HDiv.hDiv (HSub.hSub (OfNat.ofNat 3) (Real.sqrt (OfNat.ofNat 5))) (OfNat.ofNat 2))
        (Finset.sum F (fun (A : Finset α) => «ω» A)))
      (Finset.sum (Finset.filter (fun (A : Finset α) => Membership.mem A x) F) (fun (A : Finset α) => «ω» A)))) :=
  _

theorem FranklK.union_closed_freq (α : Type 0) :
  forall [inst… : Fintype α] [inst… : DecidableEq α] (F : Finset (Finset α)),
  (forall (A : Finset α),
    Membership.mem F A → (forall (B : Finset α),
    Membership.mem F B → Membership.mem F (Union.union A B))) →
  Exists (fun (A : Finset α) => And (Membership.mem F A) (Finset.Nonempty A)) → Exists
    (fun (x : α) =>
    LE.le
      (HMul.hMul (HDiv.hDiv (HSub.hSub (OfNat.ofNat 3) (Real.sqrt (OfNat.ofNat 5))) (OfNat.ofNat 2))
        (Nat.cast (Finset.card F)))
      (Nat.cast (Finset.card (Finset.filter (fun (A : Finset α) => Membership.mem A x) F)))) :=
  _

axiom propext {a b : Prop} : Iff a b → Eq a b
axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)
axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α

Checked 28917 declarations with no errors
```

(The instance binder names are abbreviated here; the output has hygiene suffixes.)

What this adds over replay 1:

* a second kernel implementation;
* the whole dependency cone of the two theorems is re-checked, including every Mathlib and core
  declaration they use, as stored in the cached `.olean` files. This covers the "integrity of the cached
  Mathlib `.olean` files" caveat of the README for the part of Mathlib these theorems depend on;
* the export contains exactly three axioms, and the checker would have aborted on any other;
* the statements printed by the external checker are the ones in the README.

Negative control: the export of the false `bogus_use` is rejected (`nanoda_bin` exit 101, panic
`assertion failed: self.def_eq(u, v)`).

### Further attempts

* `con-ron frankl.ndjson` (another checker found in the toolchain directory, `--verified` mode):
  `con-ron: accepted 27406 declarations (--verified)`, exit 0; it rejects the negative control
  (`rejected: type mismatch in theorem [at theorem bogus_false …]`, exit 1). I do not know this tool
  and give its result little weight. Its declaration count differs from nanoda's; I did not
  investigate why.
* `lake env lean4lean FranklK`: **failed**,
  `failed to read file '…/FranklK.olean', incompatible header`. The binary identifies itself as
  `4.35.0-nightly-2026-09-06`, so it was built for a different Lean build than the release toolchain.
  No lean4lean result.
* `leanchecker-paranoid` and `con-leche`: not run.

### Limits of the replay

* `leanchecker` was run on six modules, not on Mathlib. Mathlib declarations outside the dependency
  cone of the two theorems were not re-checked by anything (they are also irrelevant to the theorems).
* `leanexport` is trusted to export the stored declarations faithfully, and the checker binaries are
  trusted as found.
* FranklA–F and FranklI were not replayed (out of scope).

### Mathlib integrity

```
$ git -C .lake/packages/mathlib rev-parse HEAD
56a005855ea17e0b0958f73ec801ae140b0a1679          (= "rev" in lake-manifest.json, inputRev v4.35.0)
$ git -C .lake/packages/mathlib describe --tags
v4.35.0
$ git -C .lake/packages/mathlib status --porcelain
(empty)
```

The same two checks pass for all nine packages in `lake-manifest.json` (aesop, batteries, Cli,
importGraph, LeanSearchClient, mathlib, plausible, proofwidgets, Qq): `HEAD` equals the manifest
revision and `status --porcelain` is empty.

`git status` covers tracked sources only. The build products under `.lake/packages/mathlib/.lake/build`
(8 643 `.olean` files) are ignored by git, so this check says nothing about them. For those, the
relevant evidence is replay 2.

## Part 2: prior art for the monotone-weighted statement

Statement searched for: for every union-closed family `F` and every weight `ω ≥ 0` on `F` with
`A ⊆ B ⇒ ω(A) ≤ ω(B)`, some `x` has `Σ_{A∋x} ω(A) ≥ c · Σ_A ω(A)`, with `c = (3 − √5)/2` or another
explicit entropy-method constant.

### Conclusion

1. **The statement form with `c = 1/2` is a known open conjecture: "weighted FUNC" of Polymath11.**
   Found stated, February 2016.
2. **The statement with `c = (3 − √5)/2`: not found in this bounded search.**
3. **It follows in a few lines from a published theorem.** Sawin's Theorem 2 holds for independent
   samples from an *arbitrary* distribution on `2^[n]`. Take `P ∝ ω` on `F`. If every marginal is below
   `(3 − √5)/2`, Theorem 2 gives `H(A ∪ B) > H(A)` (when `H(A) > 0`; the case of a point mass is trivial). On the other hand `A ∪ B` is supported on `F`, and
   monotonicity gives `P(A ∪ B) ≥ P(A)`, so by Gibbs' inequality
   `H(A ∪ B) ≤ E[−log P(A ∪ B)] ≤ E[−log P(A)] = H(A)`. Contradiction. In the uniform case this is
   "the uniform distribution maximises entropy"; the only new step is the cross-entropy comparison,
   which is the `transfer` lemma of `FranklG.lean`. I found no source that makes this remark, but a
   specialist would be unsurprised by it. Calibrated label: *easy corollary of Sawin's Theorem 2 (or of
   the equivalent lemmas in Gilmer, Alweiss–Huang–Sellke, Chase–Lovett); likely folklore; not found
   written down*.
4. **Formalization.** ~~I found no Lean, Isabelle or Coq formalization of the family-level
   `(3 − √5)/2` theorem, weighted or unweighted.~~ *Superseded 2026-11-28 (see the note at the top):
   open-math-agents PR #2846 (merged 2026-11-27) is a Lean proof of the unweighted theorem, and
   nuki019/union-closed-03830 claims Lean proofs of larger unweighted constants. For the weighted
   theorem, none other was found in the sources searched.* Two partial Lean projects exist (below).
   Absence in a bounded search is weak evidence.

### Sources, and what each states

**Gowers, FUNC1 (29 Jan 2016)**,
<https://gowers.wordpress.com/2016/01/29/func1-strengthenings-variants-potential-counterexamples/>.
Two weighted strengthenings. The first, with `w(A∪B) ≥ max{w(A), w(B)}` for all `A, B ⊆ X`, is struck
out: "When w is 01-valued, the statement reduces to saying that for every up-set there is an element in
at least half the sets, which is trivial". T. Fritz's comment of 29 Jan 2016 explains: the max
condition "is simply monotonicity of w. So when w is the normalized counting measure of a set system,
this assumption requires the set system to be upper closed!" That is monotonicity on the whole power
set, a different hypothesis from monotonicity on a union-closed support. The second uses
`w(A∪B) ≥ min{w(A), w(B)}`.

**Gowers, FUNC3 comments (18 Feb 2016)**,
<https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/>.
Gowers, on his geometric-mean condition `w(A∪B) ≥ w(A)^{1/2} w(B)^{1/2}`: "The condition is simply that
w is supported on a union-closed family and that it is monotone on that family. But it is still mildly
interesting that choosing w to be 1 everywhere is not always optimal." The same thread has the
decomposition of a monotone weight into indicators of upper sets of the family, and an example showing
the abundant element must depend on the weight.

**Gowers, FUNC4, section "Weighted FUNC" (22 Feb 2016)**,
<https://gowers.wordpress.com/2016/02/22/func4-further-variants/>.
The condition "implies, and is implied by, the simpler condition that the family 𝒜 of sets with
non-zero weight is union closed, and w(A) ≤ w(B) whenever A, B ∈ 𝒜 with A ⊂ B. However, this still
leaves us with a strengthening of FUNC. Moreover, it is a genuine strengthening, since there are
union-closed families where it is not optimal to give all the sets the same weight." Conjectured
conclusion: some `x` carries at least half the weight ("If we can achieve a maximum greater than 2,
then weighted FUNC is false"); "so far no counterexample has emerged". This is exactly the hypothesis
of `union_closed_weighted`, with `1/2` in place of `(3 − √5)/2`.

**T. Fritz, comment on FUNC4, 18 March 2016** (same URL): "While I still don't know whether weighted
FUNC follows from FUNC, there now is a proof that weighted FUNC with every weight a power of 2 follows
from Poonen's strong FUNC". So in March 2016 the implication FUNC ⇒ weighted FUNC was open in that
discussion. This bears on Result 1 of this package (`frankl_iff_mwf`), not on Result 2; I did not
search for later work on that implication. *(2026-11-28: Gowers had asked the same question on
26 January 2016, comment #153830 on the post that proposed Polymath11; see the note at the top.)*

**Y. Wang, "The weighted union-set conjecture is false", arXiv:2609.25101 (Sept 2026)**,
<https://arxiv.org/abs/2609.25101>. Disproves the *min* version: weights with `w(∅) = 0` and
`w(A∪B) ≥ min{w(A), w(B)}` such that "every coordinate belongs to an arbitrarily small fraction of the
total weight". The paper (read via a fetch agent, HTML version) does not discuss monotone weights or
the max condition and states no positive weighted bound. No conflict with the theorem here: the
constructed weights are mixtures of indicators of nested union-closed families and are not monotone on
their support. It cites J. Kahn's problem set
(<https://sites.math.rutgers.edu/~jkahn/p5.pdf>, problem 3), which I read: it asks to refute the `1/2`
statement under `f(A∪B) ≥ min{f(A), f(B)}` and `f([n]) ≥ f(∅)`. Again the min condition.

**W. Sawin, arXiv:2211.11504**, <https://arxiv.org/abs/2211.11504>. "Theorem 2. Let u ∈ [0,1]. Let A
and B denote independent samples from a distribution over subsets of [n]. Assume that, for all i ∈ [n],
Pr[i ∈ A] ≤ u. Then H(A ∪ B) ≥ H(A) · H(2u − u²)/H(u) if u ≤ (3 − √5)/2 …". Arbitrary distribution.
Theorem 1 (the union-closed bound) is deduced "taking A and B independent samples from the uniform
distribution on F". The words "weight" and "monotone" do not occur in the paper.

**Z. Chase, S. Lovett, arXiv:2211.11689**, <https://arxiv.org/abs/2211.11689>. Theorem 1.3: in a
`(1 − ε)`-approximate union-closed set system "there is an element which is contained in a ψ − δ
fraction of sets", `ψ = (3 − √5)/2`. Stated for the uniform measure on `F`; "weight" does not occur.
Theorem 1.3 as stated does not give the weighted statement: a monotone weight is not a uniform measure
on an approximately union-closed family (replacing sets by multiplicities breaks union-closedness as a
set system). Their entropy step (Claim 4.1: "Let A, B be two independent random variables taking values in
{0,1}^n …") is, like Sawin's Theorem 2, not restricted to uniform distributions, and the argument in
item 3 applies to it equally. I found nobody saying so.

**J. Gilmer, arXiv:2211.09055; R. Alweiss, B. Huang, M. Sellke, arXiv:2211.11731; L. Pebody,
arXiv:2211.13139; D. Ellis, arXiv:2211.12401; L. Yu, arXiv:2212.00658; S. Cambie, arXiv:2212.12500;
J. Liu, arXiv:2306.08824; S. Das, S. Wu, arXiv:2412.03862.** Downloaded and searched for "weight" and
"monoton". No weighted union-closed statement in any of them (the hits are "monotonicity" of analytic
functions and "convex combination weight" in Liu). All state family-level results for the uniform
measure. I searched these texts, I did not read them in full.

**M. Zargar, "The union-closed sets conjecture for non-uniform distributions", arXiv:2305.19338**,
<https://arxiv.org/abs/2305.19338>. Theorem 1.2: for `k_i ≥ 5`, `1 ≤ m_i ≤ √k_i` and every union-closed
`F ≠ {∅}`, some `i` satisfies `Σ_{A∈F, i∈A} Π_{j∈A} (k_j/m_j) ≥ ½ Σ_{A∈F} Π_{j∈A} (k_j/m_j)`. These
product weights are monotone under inclusion (each factor is at least `√5`). So this is the closest
published result: constant `1/2`, but only for product weights with large ratios. It neither contains
nor is contained in the general monotone statement with `(3 − √5)/2`.

**G. Gendler, "Partial results for union-closed conjectures on the weighted cube",
arXiv:2504.13347**, <https://arxiv.org/abs/2504.13347>. Product Bernoulli measures on the cube;
generalises Karpas' large-density case and Knill's logarithmic bound. Product weights only; abstract
and introduction read.

**Y. Jiang, arXiv:2609.08291; W. Samotij, "Entropy methods in combinatorics", arXiv:2607.24414;
arXiv:2412.18622 ("Entropy approach for a generalization of Frankl's conjecture").** Keyword search
only. No monotone-weighted union-closed statement found ("weight" refers to coupling weights or to
weighted graph homomorphisms).

**Formalizations.**
* `github.com/moffatstudio/union-closed-constant` (A. Moffat, Sept 2026, preprint): Lean 4.23 /
  Mathlib formalization of two "ceiling" theorems about the single-letter entropy method. Its README
  says "Proposition 2.2 (Gilmer's reduction from union-closed families to the certificate) is a
  *hypothesis* in the Lean development, not a theorem". So it does not formalize the family-level bound.
* `github.com/TheJustinSunPrize/awards`, issue #2913 and PR #2926 (Sept 2026): a Lean 4 submission
  titled "Variational entropy floor". By the issue text it proves the identity `(3 − √5)/2 = φ⁻²` and
  the numerical bound `(3 − √5)/2 ≥ 0.3819`; the PR was closed as partial. Read via a fetch agent; the
  Lean file itself was not opened.
* Isabelle AFP, combinatorics topic page: one entry with "union-closed" in the title, "Transitive
  Union-Closed Families" (Koutsoukou-Argyraki, Paulson, 2025). Not Gilmer's bound. The AFP search page
  did not load.
* arXiv:2504.13454 ("averaging problem of ideal families … with formal proof by Lean 4") and
  arXiv:2610.02833 came up in the search as Lean work on related problems; not opened.

### Not checked

* The Polymath11 threads were downloaded in full (FUNC1–FUNC4) and searched by keyword ("monoton",
  "weighted FUNC", "Fritz"); I read the hits and their context, not every comment. The Polymath wiki
  pages were not fetched.
* Bruhn–Schaudt's survey (2015) was not fetched. It predates the entropy method, so it cannot contain
  the `(3 − √5)/2` statement, but it may discuss weighted variants.
* A search snippet for `eternalist.moe/math/frankl/` mentioned "a nonuniformly weighted version"; the
  page returned 404 and I could not read it. Unverified lead.
* Lean Zulip was not searched directly (it is not well indexed by web search). No Coq-specific search.
* MathOverflow, and papers citing Sawin or Chase–Lovett, were not searched systematically. A remark
  of the form "the argument works for any distribution `P` with `P(A∪B) ≥ P(A)`" could easily sit in
  such a place.
* Several sources are 2026 preprints that I know only from the fetched text; I did not verify their
  correctness.
