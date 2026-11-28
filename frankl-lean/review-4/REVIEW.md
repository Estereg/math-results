# Review 4: hostile referee report on the F8 formalizations

Date: 2026-11-28. Scope: `lean/FranklTransfer.lean`, `lean/FranklRemarks.lean`, `lean/FranklSmall.lean`,
`lean/FranklEquidist.lean`, `lean/AuditF8.lean`, checked against `frankl-lean/VERIFICATION.md` (section
"F8"), `notes/PROOF.md` (Consequences 1 and 3, Lemma 3), `notes/ADDENDA.md` (§4, §5) and
`paper/weighted-union-closed.tex` (Proposition 5 and the remarks). I edited nothing outside this
directory and committed nothing.

**Verdict.** All 18 main theorems are faithful. Each says what the documents claim, none is vacuous,
none is weaker than claimed, and none carries a hidden assumption. Build, audit, kernel replay and the
forbidden-token scan all pass. I found no mathematical error. I found two minor documentation
inaccuracies, one weak claim in ADDENDA §5 whose caveat was lost, one undocumented narrowing of scope in
Lemma 3, and three nits.

## 1. Build and audit (rerun by me)

The commands are in `run_checks.sh`. Each one ran from `lean/` with
`flock /tmp/mr-lake.lock systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0`.

| Command | Result | Log |
|---|---|---|
| `lake build FranklTransfer FranklRemarks FranklSmall FranklEquidist` | `Build completed successfully (3402 jobs)`, exit 0. Only deprecation and unused-variable linter warnings, no `sorry`. | `build.log` |
| `lake env lean AuditF8.lean` | exit 0. 32 `#print axioms` lines, all `[propext, Classical.choice, Quot.sound]`. The output matches the listing in VERIFICATION.md line for line (`diff` empty). | `auditF8.out` |
| `lake env leanchecker M`, one module per call | exit 0, no output, for each of the 4 modules | `leanchecker-*.out` |
| `python3 -I scripts/lean_forbidden.py lean` (repo root) | no output, exit 0 | `forbidden.out` |
| `lake env lean ../frankl-lean/review-4/Review4.lean` (my scratch file, §3) | exit 0, standard axioms | `review4.out` |

I did not rerun the full default `lake build` that VERIFICATION.md reports as 3548 jobs.

## 2. Verdict table

| Theorem | Faithful? | Notes |
|---|---|---|
| `counterexample_transfer` | **Yes** | See §2.1 |
| `counterexample_transfer_real` | **Yes** | `N` is existential, as documented |
| `fc_upset_of_hereditary` | **Yes** | |
| `fc_upset_of_weighted` | **Yes** | |
| `fc_upset_of_kernel` | **Yes** | |
| `monotone_of_mean` | **Yes** | Monotone on the support (see N1) |
| `monotone_of_geometric` | **Yes** | |
| `weighted_of_mean` | **Yes** | |
| `weighted_of_mean_frankl` | **Yes** | |
| `lemma3_explicit` | **Yes** | ℕ weights, ε = 1/L, union-closed `F` (see M3) |
| `lemma3_approx` | **Yes** | same scope |
| `norm_dft_lt_one` | **Yes** | |
| `convPow_tendsto` | **Yes** | |
| `hwr_of_card_le_five` | **Yes** | Brute force agrees (§4) |
| `blockPower_imbalance_zero` | **Yes** | Stronger than claimed: `w` need not be nonnegative |
| `blockPower_hw` | **Yes** | |
| `matching_iff_dominates` | **Yes** | Brute force agrees (§4) |
| `cyc5Up_no_matching` | **Yes**, for the stated reading | The reading is weak (M2) |

### 2.1 `counterexample_transfer`

* **Hypotheses are exactly "a weighted counterexample".** `F` is union-closed and `ω : Finset α → ℕ`
  is monotone on `F` and positive on a nonempty member. The violation is
  `∀ x : α, 2·Σ_{A∈F, x∈A} ω A < Σ_{A∈F} ω A`. This is the negation of the `MWF` instance for
  `(F, ω)`, and `ω ≥ 0` is automatic in ℕ. The violation ranges over every `x : α`, not just
  `x ∈ ⋃F`. That costs nothing: for `x ∉ ⋃F` the left side is 0, and the right side is positive by the
  positivity hypothesis. Machine-checked in `Review4.lean`: `hyps_refute_mwf` shows the hypotheses
  imply `¬ MWF`, and `not_mwf_imp_not_frankl` gets from `¬ MWF` to those hypotheses and then, through
  the transfer, to `¬ Frankl`.
* **The conclusion really is a counterexample to Frankl.** It says three things about
  `G = transferFamily0 F ω`:
  * `UnionClosed G`;
  * `∃ T ∈ G, T.Nonempty`;
  * `∀ y`, `2·|G_y| < |G|`, where `y` ranges over the whole ground type
    `(Σ _ : Fin (k+1), α) ⊕ ℕ`, which is stronger than ranging over `⋃G`.

  `Review4.concl_iff_not_clause` proves this conjunction is equivalent to the negation of the clause
  of `FranklA.Frankl` for `G`. `Frankl` itself (`FranklA.lean:32`) is the standard statement: for all
  `β : Type` and all finite `F`, union-closed and nontrivial, there is `x` with `|F| ≤ 2|F_x|`. The
  ground type lives in `Type`, so it is a legal instance.
* **Unconditional.** The theorem has no `Frankl` hypothesis. Its axioms are the standard three.
* **Explicit parameters.** `qOf (2s) = 2^(7·2s+1) = 2^(14s+1)`, with `mOf` and `kOf` as stated. The
  documents use `F` for the support of `ω`. That is correct: `transferFamily0` applies the
  construction to `F.filter (0 < ω ·)`, and `⋃` of the support is `⋃F`.
* **Components tested independently** (§4, `cube`): on tiny `(F, a, q, k)`, I built the cube
  extension of the product family literally. It is union-closed, its size is `Σ_B T(a B)`, an old
  point has frequency `Σ_{B∋x} T(a B)` at every coordinate, and every new point is strictly below
  half. These are `card_transferAux`, `card_filter_old` and `two_mul_card_filter_new`.

### 2.2 Other theorems: points checked

* **`fc_upset_*`.** Each matches the PROOF.md clause "each implies FC for that family and for each of
  its nonempty up-sets". The HW hypothesis is a probability vector on `⋃F`, over any ordered field.
  The kernel version uses `IsKernel`, with rational `w` and `K`. The MWF version uses real weights,
  as in PROOF.md, and its hypothesis is stated with `∃ x : β`. That form is weaker than "`∃ x ∈ U`",
  so the theorem is if anything stronger. The conclusion includes that `V` is union-closed and
  nontrivial. The point `x` lies in `⋃F = ⋃V`. Adding "nonempty" is required: without it `V = ∅`
  makes the clause false.
* **`monotone_of_mean` and `weighted_of_mean`.** The hypotheses use the condition only on the support
  (`0 < μA`, `0 < μB`). The theorem concludes monotonicity on the support, and the paper says exactly
  that. `weighted_of_mean` applies `MWFR` to the support and moves the sums back to `F`, since
  `μ = 0` off the support. It also needs `min ≤ M`, so that the support is union-closed, and the
  documents state that hypothesis.
* **`lemma3_*`.** These are the written conclusion for ε = 1/L. That covers every ε > 0, since some
  `1/L ≤ ε`. The theorem has `k+1` coordinates, while the written lemma has `k`. `g` is monotone on
  `F^{k+1}`, symmetric, and vanishes at some `F`-tuple, with values in ℕ. Hypothesis `hne` is
  redundant given `2 ≤ |F|`. The induced weight matches the written `ω_g`. `lemma3_approx` gives
  `C > 0` with relative error `1/L`.
* **`norm_dft_lt_one` and `convPow_tendsto`.** `ZMod.dft` uses `e^{-2πi jt/q}`, while the text uses
  `e^{+2πi…}`; the norms are equal. Both theorems assume `q` prime and that `ν` charges two distinct
  residues, as written. `convPow_eq_sum_tuples` confirms that `convPow` is the law of `S_m`.
* **`hwr_of_card_le_five`.** The conclusion is `HWR` for the given `F`, under `|⋃F| ≤ 5`. I re-derived
  the paper's proof of Proposition 5 by hand and found it correct (nit N3).
* **`matching_iff_dominates`.** `𝒰` is any finset that is upward closed inside `2^U`. Members not
  contained in `U` play no role, so this is exactly "up-set of `2^U`". The equivalence is Hall's
  theorem, as claimed.
* **`cyc5`.** In Lean it is defined as the nonempty sets in which every point has a cyclic neighbour.
  My script confirms that this equals the union-closure of the translates of `{0,1}`. It has 16
  members, is union-closed and rotation-invariant. `cyc5Up` has 7 members, 4 of which miss 3. None of
  the 5040 bijections works, and `cyc5` itself has a matching.

## 3. Lean scratch checks (`Review4.lean`)

* `concl_iff_not_clause`: the conclusion of the transfer is equivalent to the negation of Frankl's
  clause for that family.
* `hyps_refute_mwf` and `not_mwf_imp_not_frankl`: the transfer's hypotheses are exactly a refutation
  of `MWF`, proved in both directions.
* Satisfiable hypotheses and composability:
  * `hwr_of_card_le_five` applies to `cyc5`, and `fc_upset_of_hereditary` then applies to `cyc5Up`;
  * `lemma3_approx` applies to the concrete family `{∅, univ}` on `Fin 1` with `ω = 1, 3` and `L = 10`;
  * `blockPower` of the 3 singletons of `Fin 3` has 8 members (`decide`).

## 4. Independent brute-force tests (`brute_small.py`, log `brute_small.out`, 13 s)

The script uses its own bitmask code and none of the repository's.

| Test | Result |
|---|---|
| `five` | All 10,070 union-closed families on 5 points whose nonempty members have size ≥ 3, with and without ∅. For **every** minimal nonempty `M`, the uniform weight on `M` is nonnegative on every up-set. The paper's case analysis holds: at most 3 negative members, each with `c = −1`, and none when `|M| ≥ 4`. Negative control: the same check rejects a point mass at a point of `M` in 489 families. |
| `five_lp` | All 4,958 labelled nontrivial union-closed families on 4 points, plus 3,000 random ones on 5 points, have an exact HW certificate. |
| `block` | 200 random block power sets: `2^r` members, every point in exactly half, imbalance exactly 0 for arbitrary signed `w` summing to 1, and HW with the uniform weight on one block. |
| `cyc5` | As in §2.2. Of the 244 nonempty up-sets of `cyc5`, 5 have no matching, and all 5 fail because some point lies in fewer than half of the up-set's members (see M2). |
| `match` | 550 random families on 3 and 4 points: the matching exists exactly when the domination condition holds over all up-sets of `2^U` (20 and 168 up-sets). |
| `cube` | As in §2.1. |

One side observation, not a defect. Over 20,000 random 5-point families with members of size 2
allowed, the uniform weight on a minimal member never failed either. So the hypothesis "no member of
size 1 or 2" in the Lean proof is a proof device, not a sharp boundary.

## 5. Findings

Severity scale: **major** means a wrong theorem or a false claim about what is proved; **minor** means
a documentation inaccuracy a reader could act on; **nit** means wording.

**M1 (minor, documentation). The "only `decide`" claim is false for the repository.**
VERIFICATION.md (F8 commands) says: "The only `decide` calls are in `FranklSmall` (the `cyc5`
example)." In fact `lean/FranklPoonen.lean:547–559` and `lean/AuditV.lean` also use `decide`. The
claim is true only for the four new modules. Fix: "Among the new modules, the only `decide` calls
are in `FranklSmall`."

**M2 (minor, fidelity of a reading). ADDENDA §5 now states as its own claim a reading that the
original note did not define, and that reading is weak.**
The original sentence was "The analogous matching restricted to up-sets is false.", with no
definition. The F8 change rewrote ADDENDA §5 to say that an up-set need not have a bijection
`φ : V → V` with `S ∪ φ(S) = U`, and then proved it. VERIFICATION.md item 5 is honest about this: it
says this is "one reading" and that the note does not define the statement. ADDENDA itself, and the
paper's table row "Matchings", drop that caveat.

The reading is also weak. A bijection `φ : V → V` with `S ∪ φ(S) = U` forces every point into at
least half of the members of `V`, because `φ` maps the members missing `x` injectively into the
members containing `x`. `cyc5Up` fails exactly this frequency test: 3 is in only 3 of 7 members. My
enumeration shows that all 5 matching failures among the up-sets of `cyc5` are frequency failures. So
the formal result is correct, but it does not show the matching failing for a reason beyond
frequency.

Fix: in ADDENDA §5, say "Read as …, this is false", and add that the obstruction in the example is
already the frequency count. Alternatively, keep the original wording and point to VERIFICATION
row 22. The Lean theorem needs no change.

**M3 (minor, scope not stated). Lemma 3 is formalized for union-closed families, not finite posets.**
The written Lemma 3 is about "a finite poset with a greatest element". `lemma3_explicit` and
`lemma3_approx` take a union-closed `F : Finset (Finset α)`. The proof uses union-closedness only to
get the top member `⋃F ∈ F`. VERIFICATION.md item 4 and the paper's table say "for natural-number
weights" and do not mention this narrowing. It does not matter for Theorem A, which only needs
union-closed families. Fix: add "for union-closed families of sets (the written lemma allows any
finite poset with a greatest element)".

**N1 (nit). PROOF.md Consequence 3 says "forces monotonicity", but the result is monotonicity on the
support.** Counterexample to the unqualified wording: `F = {A ⊂ B}` with `μA = 1` and `μB = 0`. The
condition holds on the support, `{A}`, yet `μ` is not monotone on `F`. The paper and the Lean code say
"on the support". PROOF.md should say so too.

**N2 (nit). One informal claim is not marked as such.** VERIFICATION.md item 2 says "With the
written `g_k` the statement is also true, by the written Lemma 3 (row 19 checks its new step)". This
is true informally: I re-checked the written Lemma 3, including the identity for `ω_{g_k}`, the
nonconstancy of `a mod q` after the +1 at the top, and the `ε ≤ 1` bookkeeping, and found no error.
But only the equidistribution step is machine-checked. Add "(not machine-checked)".

**N3 (nit). The paper's proof of Proposition 5 is terse.** "If `|M| ≥ 4`, this gives
`c(A) ≥ |M| − 4`" skips a step: using `|A| ≥ |M|`, one gets `c(A) ≥ 3|M| − 10 ≥ |M| − 4`. In the
`|M| = 3` case, `|A ∩ M| ≥ 1` (from `|A ∩ M| ≥ |A| − 2`) is used without being stated. The proof is
correct, and my brute force confirms every case.

**P1 (process, not an F8 defect). The working tree mixes tasks.** "No existing Lean file was changed"
holds for the Frankl files. But the working tree also has `lean/Graffiti343.lean` modified and new
`lean/Graffiti343/*.lean` files from task G5, and the paper diff touches `graffiti343.tex`. A commit
of the F8 work should stage only the F8 files.

## 6. Documentation of scope and open items

The F8 section of VERIFICATION.md and the "Still not formalized" list match what the Lean code
proves. The same holds for PROOF.md's status line, ADDENDA's header, `frankl-lean/README.md` and
`notes/README.md`. The paper's new remarks, its table rows and its "Not formalised" list also match,
apart from M1–M3 and N1–N2.

The open items are listed correctly:
* Corollary C2 (conditional);
* the written Lemma 3 as a whole (real weights, prime `q`);
* Wang's theorem;
* the 6-point computation, the floating-point margin classification, and the searches of ADDENDA §4;
* the vertex-transitive matching observation of ADDENDA §5.

The paper correctly no longer claims that Remark (counterexample transfer) and the up-set and mean
remarks are unformalized. Its new statement that `leanchecker` passed on the four modules is
confirmed by my rerun.

## Files in this directory

* `run_checks.sh`: build, audit, leanchecker and forbidden scan.
* `build.log`, `auditF8.out`, `leanchecker-*.out`, `forbidden.out`: logs of that script.
* `Review4.lean`, `review4.out`: Lean scratch checks and their output.
* `brute_small.py`, `brute_small.out`: brute-force tests and their output.
