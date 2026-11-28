# Referee report: Lean formalization of Kazazi's Conjecture 7.8

Subject: `lean/Kazazi/` (Lean 4 v4.35.0, Mathlib), claimed in `kazazi-backbite-conjecture/LEAN_STATUS.md`
to prove Conjecture 7.8 of A. Kazazi, *Connectivity of the reconfiguration graph of Hamiltonian
paths*, arXiv:2610.05068v1 (4 Oct 2026).

Date: 2026-11-27. The reviewer read the paper (PDF v1, downloaded from arXiv), the definitions, the
statement, the checker and the certificate wiring. Every check below was run by the reviewer. The
author's claims were not taken on trust. Nothing in the repository was changed except this
directory.

## Verdict

**`kazazi_conjecture_7_8` states Conjecture 7.8 faithfully, as written in the paper.** No extra move
is allowed, the index ranges are exact, and the degree hypothesis is exactly `δ(G) ≥ n/2`. The
statement is not vacuous. To confirm this, the reviewer wrote an independent statement directly from
the paper. It does not reuse `Kazazi.Defs`, models R(G) as a `SimpleGraph` on Hamiltonian paths
modulo reversal, and concludes `(R G).Preconnected`. The reviewer then derived this statement from
`kazazi_conjecture_7_8` in Lean (`review-lean/Restate.lean`). The proof term depends only on
`propext`, `Classical.choice` and `Quot.sound`. No finding is blocking.

| # | check | result |
|---|---|---|
| 1 | backbite definition (`BBStep.front`, `.back`) vs paper §1 / Obs. 2.1 | **exact** (hand check + exhaustive comparison n ≤ 5, random n = 6, 7) |
| 2 | `BBStep.reverse` vs "a path and its reversal are the same vertex of R(G)" | **justified**; `Reach` = connectivity of the quotient graph (proved in Lean, one direction; Python both directions) |
| 3 | index ranges `3 ≤ k ≤ n`, `1 ≤ i ≤ n-2` | **exact** |
| 4 | degree hypothesis `∀ v, card V ≤ 2 * G.degree v` | **exactly** `δ ≥ n/2` (also restated over ℚ as `n/2 ≤ deg v` and derived) |
| 5 | vacuity | **not vacuous**: hypothesis satisfiable (K₄ instance checks), `Reach` is not trivial (H₂ of §7: isolated vertices) |
| 6 | edge cases n ≤ 3 | agree with the paper (details below) |
| 7 | axioms (`Audit.lean`) | only `propext`, `Classical.choice`, `Quot.sound`; no `Lean.ofReduceBool` |
| 8 | forbidden constructs | none (`scripts/lean_forbidden.py lean` exits 0; manual grep too) |
| 9 | `decide +kernel` vs `native_decide` | 4248 × `decide +kernel`, 0 × `native_decide` |
| 10 | certificate files are data plus `decide +kernel` proofs only | **yes** (whitelist script, all 84 files, 4071 `check_sound` theorems) |
| 11 | wiring `ok → classList_valid → keyLemma` | type-checked; no gap (class `d` of file `Kxx` = `classList[xx]` for all 84) |
| 12 | checker soundness | `check_sound` is a theorem (no hole can survive); rules read and found sensible |
| 13 | negative controls on a copy of K01 | 3/3 corruptions rejected by the kernel; the unmodified copy accepted |
| 14 | independent kernel replay (`leanchecker`) | 21 hand-written modules + K01 + K16 replay without error |
| 15 | build freshness | `lake build Kazazi --no-build`: "All targets up-to-date (1114 jobs)" |
| 16 | the 8 listed discrepancies | none weakens the statement (all are internal to the proof) |

## 1. Statement fidelity

### 1.1 The paper's definitions (arXiv:2610.05068v1)

§1: "A backbite move on a Hamiltonian path w₁ ⋯ wₙ of a graph G chooses an endpoint, say w₁, and an
index k ≥ 3 with {w₁, w_k} ∈ E(G), adds the edge {w₁, w_k}, and deletes {w_{k−1}, w_k}; the result is
again a Hamiltonian path. The reconfiguration graph R(G) has the Hamiltonian paths of G as its
vertices, with two joined when a single backbite carries one to the other […]. A Hamiltonian path and
its reversal are the same vertex of R(G). We study when R(G) is connected, that is, when any two
Hamiltonian paths of G can be reconfigured into one another by a sequence of backbites."

Observation 2.1: "the resulting path is w_{k−1}, …, w₁, w_k, …, wₙ […]. A backbite at wₙ is
symmetric." §2 also allows `bb(w₁, wₙ)` (k = n) and remarks that backbites are invertible.

Conjecture 7.8 (p. 9): "Let G be a graph on n vertices with minimum degree at least n/2. Then the
backbite reconfiguration graph R(G) is connected, that is, any two Hamiltonian paths of G can be
reconfigured into one another by a sequence of backbite moves."

The quotes in the `Defs.lean` docstring match the PDF text word for word.

### 1.2 Symbol-by-symbol comparison

| paper | Lean (`Defs.lean`) | assessment |
|---|---|---|
| graph on n vertices | `V` with `[Fintype V]`, `G : SimpleGraph V`, n = `Fintype.card V` | the paper's graphs are simple (it writes {u, v} ∈ E(G)). The extra `[DecidableEq V]` and `[DecidableRel G.Adj]` assumptions carry no content. |
| Hamiltonian path w₁⋯wₙ | `IsHamPath G P := P.Nodup ∧ (∀ x, x ∈ P) ∧ P.IsChain G.Adj` | exact. `List.IsChain R l ↔ ∀ i (h : i+1 < l.length), R l[i] l[i+1]` (Mathlib `List.isChain_iff_getElem`, checked) |
| backbite at w₁, k ≥ 3, w₁ ~ w_k, result w_{k−1}…w₁ w_k…wₙ | `front P k`, `3 ≤ k ≤ P.length`, `G.Adj P[0] P[k-1]`, result `(P.take (k-1)).reverse ++ P.drop (k-1)` | exact. `P[k-1] = w_k` (0-based). `take (k-1)` = w₁…w_{k−1}, reversed; `drop (k-1)` = w_k…wₙ. k = n allowed (bb(w₁,wₙ)), as in the paper |
| backbite at wₙ, "symmetric" | `back P i`, `1 ≤ i`, `i + 2 ≤ P.length`, `G.Adj P[n-1] P[i-1]`, result `P.take i ++ (P.drop i).reverse` = w₁…w_i wₙ…w_{i+1} | exact up to orientation. Front move on Pᴿ with k' = n+1−i: the conditions k' ≥ 3 and k' ≤ n become i ≤ n−2 and i ≥ 1. The literal result is w_{i+1}…wₙ w_i…w₁, which is the reversal of Lean's result, so it is the same vertex of R(G). Proved in Lean as `back_eq` / `back_BB1` in `Restate.lean`. |
| P and Pᴿ are the same vertex | `reverse P : BBStep G P P.reverse` | justified (see 1.3) |
| connected / "any two Ham. paths can be reconfigured" | `Reach G P Q := ReflTransGen (BBStep G) P Q` for all Ham. paths P, Q | exact: this is preconnectedness. Symmetric closure isn't needed (the conclusion is for all ordered pairs). |
| min degree ≥ n/2 | `∀ v, Fintype.card V ≤ 2 * G.degree v` | exact: over ℕ, `n ≤ 2d ⟺ d ≥ n/2`, including odd n (n = 3: d ≥ 2, n = 5: d ≥ 3). `G.degree` is the Mathlib degree; its value does not depend on the `Fintype` instance. |

**Are any extra moves allowed?** No. The Python sweep compared the move sets of three
definitions on every Hamiltonian path. The results agree exactly: for each oriented path P, the set
of R(G)-vertices reachable by one `front`/`back` step equals the set of R(G)-neighbours of [P] under
the paper's §1 definition. It also equals the set under the abstract's "edge-flip" definition: add
an edge {u,v} at an endpoint u, delete a path edge at v, keep the result if it is a Hamiltonian
path. That last definition is computed on edge sets, with no indices. Every step from a Hamiltonian
path yields a Hamiltonian path. `Reach` from P equals the set of both orientations of all paths in
the R(G)-component of [P]. The sweep covered all labelled graphs for n ≤ 5, 1500 random graphs for
n = 6 and 60 random graphs for n = 7 (2660 graphs, 307 816 oriented Hamiltonian paths, 747 Dirac graphs; for n = 7 the `Reach`-vs-component check starts from about 12 sample paths per graph). Script: `review-lean/fidelity.py`; output below.

Steps are defined on all lists, not only on Hamiltonian paths. That gives no extra power: all three
constructors map Hamiltonian paths to Hamiltonian paths (`Kazazi.Reach.isHamPath`, which also passes
the kernel replay), so a `Reach` chain between Hamiltonian paths only goes through Hamiltonian paths.

### 1.3 The reverse constructor

The paper explicitly says that P and Pᴿ are the same vertex of R(G). So R(G) is a graph on
equivalence classes {P, Pᴿ}, and the `reverse` step is the identity on classes. In Lean, `Reach G P Q`
holds iff [P] and [Q] are in the same component.

* (⇒) Proved in Lean: `KazaziReview.reach_to_R` maps each `BBStep` to an equality or an edge of
  the reviewer's quotient graph `R G`.
* (⇐) Immediate: each edge of R(G) is a front or back step between some representatives, plus
  reversals. The Python sweep confirms both directions.

The task also asks about the alternative where P and Pᴿ are distinct vertices. That oriented
statement is stronger, and it is not what the paper says. Whether it holds is a separate question.
In the sweep, front/back moves without `reverse` failed to connect P to Pᴿ in 14 of 2983 tested
(Dirac graph, path) pairs. The simplest case is K₂, which has no backbite at all, so [a,b] and
[b,a] are reachable only through `reverse`. The identification is therefore essential to the theorem, and the paper makes
it.

### 1.4 The independent restatement (`review-lean/Restate.lean`)

The reviewer wrote these definitions from the paper, without `Kazazi.Defs`:

* `HamSeq`: length n, no repetition, `G.Adj P[i] P[i+1]` (index form).
* `BB1`: the 1-based formula of Obs. 2.1, position by position: position j holds w_{k−j} for
  j ≤ k−1 and w_j for j ≥ k. `BB` is `BB1` at w₁, or `BB1` on Pᴿ for a backbite at wₙ.
* `RV G`: Hamiltonian paths modulo P ∼ Pᴿ.
* `R G : SimpleGraph (RV G)`: x ~ y iff x ≠ y and one backbite carries a representative of one to a
  representative of the other.

Theorem (compiled, `lake env lean ../kazazi-backbite-conjecture/review-lean/Restate.lean`, exit 0):

```
theorem conj78 [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : ∀ v, (Fintype.card V : ℚ) / 2 ≤ G.degree v) : (R G).Preconnected
'KazaziReview.conj78' depends on axioms: [propext, Classical.choice, Quot.sound]
```

It is proved from `Kazazi.kazazi_conjecture_7_8` alone. The file also checks a non-vacuity instance:
`Reach ⊤ [0,1,2,3] [1,3,0,2]` on `K₄`, with the hypotheses discharged by `decide`.

The theorem states `Preconnected`, not `Connected` (`Connected` also requires a nonempty vertex
set). The paper's own gloss is "that is, any two Hamiltonian paths … can be reconfigured", which is
preconnectedness. For n ≥ 2, nonemptiness is Dirac's theorem, and the paper does not claim it as
part of the conjecture. Severity: none.

### 1.5 Vacuity and edge cases

* The hypothesis holds for every Kₙ with n ≥ 2. The conclusion is not trivially true: in H₂ of §7
  (n = 6, δ = 1), the Lean `Reach` relation from a path reaches only that path and its reversal
  (R(H₂) has 2 vertices; `Reach` from (4,0,2,3,1,5) gives only it and (5,1,3,2,0,4)), matching "R(Hₜ) has no edges".
* n = 0: the only Hamiltonian path is `[]`, so the conclusion is `Reach [] []`. Under any
  convention, R(G) has at most one vertex. Both are trivial.
* n = 1: δ = 0 < 1/2, so the hypothesis fails in Lean (1 ≤ 0 is false) and in the paper.
* n = 2: the hypothesis forces K₂. The paths are [a,b] and [b,a], which are one vertex of R(G);
  Lean connects them by `reverse`. Agrees.
* n = 3: the hypothesis forces K₃ (2·1 < 3). R(K₃) has 3 vertices. Front moves with k = 3 connect
  them. Agrees (exhaustive sweep).

## 2. Axioms and hygiene

`lake env lean Kazazi/Audit.lean` (reviewer's run, 1.4 s) printed the `#check` block exactly as in
LEAN_STATUS.md, and for all 24 audited constants:

```
'Kazazi.kazazi_conjecture_7_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.keyLemma' depends on axioms: [propext, Classical.choice, Quot.sound]
… (lemma1 … classList_valid, K00.ok, K83.ok: subsets of the same three)
'Kazazi.ExitOf.mirror' depends on axioms: [propext, Quot.sound]
'Kazazi.KL.classList_complete' depends on axioms: [propext]
'Kazazi.KL.classList_covers' depends on axioms: [propext]
```

* No `Lean.ofReduceBool` and no `sorryAx` anywhere in the output.
* `python3 -I scripts/lean_forbidden.py lean` exits 0. A separate grep over `lean/Kazazi` and
  `lean/Kazazi.lean` for `ofReduceBool`, `native_decide`, `implemented_by`, `@[extern`, `unsafe`,
  `opaque`, `sorry`, `admit` and `axiom` found only the `#print axioms` lines.
* `decide +kernel`: 4248 occurrences. The 9 bare `decide` occurrences are the Bool coercion
  `decide (p x)` inside terms (Lemma1, ClassWorld), not tactics.
* No meta-programming: no `elab`, `macro`, `syntax`, `notation`, `run_cmd`, `#eval`,
  `initialize`, `import Lean` or `debug.*` options.
* The only `set_option`s are `linter.unusedSectionVars` and, in `Classes.lean`, `synthInstance`
  limits. The certificate files contain none.
* **Kernel replay:** `lake env leanchecker --verbose M` replayed each module's constants through
  the kernel from the `.olean`, without error. It ran on Defs, Basic, Lemma1, Complete, Exits,
  Reduction, Calc.{Defs,Sem,Leaf,Replace,Split,Check}, KL.{Pieces,Facts,Bounds,Aligned,ClassWorld,
  Reduce,Main,Classes}, Theorem, KLCerts.K01 and KLCerts.K16. As instructed, the reviewer did not
  replay the other 82 certificate modules.
* **Freshness:** `lake build Kazazi --no-build` reports "All targets up-to-date (1114 jobs)". The
  oleans used by the audit therefore match the current sources (lake traces are content hashes).

## 3. Trusted base

* **Certificate files.** `review-lean/cert_shape.py` checks every non-blank line of all 84
  `KLCerts/K??.lean` files against a whitelist. The allowed lines are the two imports, the namespace
  lines, `def x_i : World := {…}`, `def c_i : Cert := …`, `def d : CD := ⟨…⟩`, `def shapes`,
  `def top : NTree`, and the proofs:
  * `theorem v_i : Valid x_i := check_sound [hyps] (membership proof) c_i x_i (by decide +kernel)`;
  * `shapes_valid` by case split;
  * `theorem ok : Valid (toWorld (gworld d)) := checkN_valid shapes shapes_valid top _ (by decide +kernel) (by decide +kernel)`.

  It also checks three facts:
  * every `hyps` list names only earlier `v_j`;
  * the class `d` of `Kxx` equals entry xx of `classList`;
  * the files hold 4071 `check_sound` theorems in total, which matches LEAN_STATUS.

  Result: exit 0. In any case the wiring is type-checked: `classList_valid` dispatches each
  `d ∈ classList` to `KLCerts.Kxx.ok`, whose type is fixed by the file's own `d`, and `keyLemma`
  uses `classList_valid` together with `classList_complete` and `reduce`.
* **Checker.** `Valid W` (Calc/Defs.lean) is a semantic statement: for every graph F with
  `δ ≥ n/2` and every model σ of W, `Reach F (eval X) (eval X')`. `check_sound`, `checkN_sound`,
  `checkLeaf_sound`, `l1_sound` and `name_sound` are theorems with standard axioms, so the checker
  cannot be unsound unless the kernel is. Reading the code:
  * `applyMv` uses an adjacency only when `pairIn … (known W)` holds, and `known` = E ∪
    consecutive atoms of X and X', which `known_sound` justifies from the Hamiltonian-path
    property of the model.
  * `contra` closes a case only on a known non-edge or a known loop.
  * `.hyp` and `.assume` accept only worlds in the explicitly proved `hyps` list.

  No rule accepts more than its soundness lemma justifies.
* **Negative controls** (copies of K01 under scratch namespaces, compiled with `lake env lean`, then
  deleted):

  | copy | change | result |
  |---|---|---|
  | pos | none | accepted (exit 0) |
  | neg | world x4: move `.bb false 4` → `.bb false 3` (target not known adjacent) | rejected: "`decide` proved that the proposition `check [] x4 c4 = true` is false" |
  | neg2 | world x4: moves emptied, `.leaf [] []` (legal, but X ≠ X') | rejected, same message |
  | neg3 | class `d` changed `⟨3,1,2,0,2⟩ → ⟨3,1,2,0,3⟩` | rejected: "`checkN shapes (toWorld (gworld d)) top = true` is false" |

## 4. The 8 discrepancies of LEAN_STATUS.md

None of them touches `Defs.lean` or the statement. The final theorem is fully proved from those
definitions with standard axioms, so no internal choice can weaken it. Assessment of each:

1. **Lemma 1 needs n ≥ 1.** Internal; used only for n ≥ 4. Harmless.
2. **(K2) needs n ≥ 3.** `four_le_card` derives n ≥ 4 from Dirac plus a non-edge. Harmless.
3. **Prop. 4, both paths use e.** Two side conditions are added (the deleted and added edges ≠ e).
   They are proved from the paths having no repeated vertex, not assumed. This strengthens the
   written proof.
4. **Prop. 4, one path uses e: `Q*` only up to reversal; `S(P) = {P, Pᴿ}`.** This is legitimate
   only because R(G) identifies P with Pᴿ, which the paper states explicitly (§1.3 above). It is
   not a weakening. It does mean the proof establishes the statement modulo reversal, not the
   oriented version.
5. **Orientation of P′ / exits in canonical orientation.** Extra lemmas (`orient_P'`,
   `exit_aligned`, `no_rev_pair`), all proved. Harmless.
6. **§5 joins as facts.** The class world adds the true join facts as hypotheses of `Valid`. That
   is sound because `reduce` *proves* each configuration is a model including those facts. Harmless.
7. **Calculus more general than §6.** Every rule has a soundness theorem. Harmless.
8. **Contradictory worlds detected by `contra`.** Proved (`contra_false`). Harmless.

## 5. Findings

| id | severity | finding |
|---|---|---|
| R1 | info | `back` produces the orientation w₁…w_i wₙ…w_{i+1}, whereas the literal "symmetric" move gives its reversal. The two are the same vertex of R(G). The `Defs.lean` docstring describes this correctly. |
| R2 | info | The theorem is preconnectedness ("any two Hamiltonian paths are reachable"). It does not assert that R(G) is nonempty. This matches the paper's own gloss of "connected". |
| R3 | info | The statement relies on the P ≡ Pᴿ identification (constructor `reverse`), which the paper makes explicitly. A reading with oriented paths would be a different, stronger claim, and the sweep shows front/back alone do not always connect P to Pᴿ. LEAN_STATUS should say so in one sentence, so that no reader takes `reverse` for an extra move. |
| R4 | info | The reviewer kernel-replayed only 2 of the 84 certificate modules (K01, K16), as instructed. The other 82 rest on the author's build plus `lake build --no-build` freshness, and on `#print axioms` showing no `sorryAx`: an olean with an error would not exist, or would carry `sorryAx`. A full `leanchecker Kazazi` (~2 h) would close this. |

No finding is important or blocking.

## 6. Answer

**Yes. `Kazazi.kazazi_conjecture_7_8` faithfully states Conjecture 7.8 of arXiv:2610.05068 as written:**
for every finite simple graph G on n vertices with δ(G) ≥ n/2, any two Hamiltonian paths of G are
connected by a sequence of backbite moves in R(G), where a path and its reversal are the same vertex.
The move set is neither larger nor smaller than the paper's. The degree hypothesis is exact. The
statement is not vacuous at any n. The proof uses only `propext`, `Classical.choice` and `Quot.sound`,
and its computational part is checked with `decide +kernel`.

## Reproduction

```
cd math-results/lean && export PATH=$HOME/.elan/bin:$PATH
L="flock /tmp/mr-lake.lock systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0"
$L lake env lean Kazazi/Audit.lean
$L lake env lean ../kazazi-backbite-conjecture/review-lean/Restate.lean
$L lake build Kazazi --no-build
$L lake env leanchecker --verbose Kazazi.Theorem        # etc., one module at a time
python3 -I ../kazazi-backbite-conjecture/review-lean/cert_shape.py .
(cd .. && python3 -I scripts/lean_forbidden.py lean)
python3 -I ../kazazi-backbite-conjecture/review-lean/fidelity.py 1 60
```

`fidelity.py` output:

```
n=0: all 1 labelled graphs ok
n=1: all 1 labelled graphs ok
n=2: all 2 labelled graphs ok
n=3: all 8 labelled graphs ok
n=4: all 64 labelled graphs ok
n=5: all 1024 labelled graphs ok
n=6: 1500 random graphs ok
n=7: 60 random graphs ok
H_2: 2 R-vertices, Lean Reach from one path reaches 2 lists ([(4, 0, 2, 3, 1, 5), (5, 1, 3, 2, 0, 4)])
{'graphs': 2660, 'paths': 307816, 'dirac': 747, 'disconnected': 20, 'dirac_disconnected': 0, 'oriented_fail': 14, 'oriented_tested': 2983}
(4 min 33 s)
```
