# Referee report: Lean formalization of the Ore-type theorem (`kazazi_ore`)

Subject: the extension of `lean/Kazazi/` (Lean 4 v4.35.0, Mathlib) to Theorem `thm:main` of
`kazazi-backbite-conjecture/paper/kazazi-backbite.tex`, as claimed in `LEAN_STATUS.md`, section
"Ore form".

Date: 2026-11-28. The reviewer ran every check below. The author's claims and the earlier Dirac
review (`review-lean/REVIEW.md`) were not taken on trust. Nothing outside this directory was
changed, and nothing was committed.

## Verdict

**`Kazazi.kazazi_ore` states Theorem `thm:main` faithfully, and the Dirac statement
`kazazi_conjecture_7_8` is unchanged.** The Ore hypothesis is exactly "d(x) + d(y) ≥ n for every two
distinct non-adjacent x, y", with both side conditions present. The conclusion uses the unchanged
`IsHamPath` and `Reach` of `Defs.lean`. The statement is not vacuous, and it is strictly stronger
than the Dirac one: it applies to graphs with δ < n/2.

The reviewer wrote a new statement from the paper, with R(G) as a quotient graph and the backbite at
wₙ written out literally, and derived it from `kazazi_ore` in Lean (`RestateOre.lean`). All 84 Ore
certificate modules and all 11 changed or new hand-written modules pass an independent kernel replay
(`leanchecker`). The axioms are only `propext`, `Classical.choice` and `Quot.sound`. No finding is
blocking.

| # | check | result |
|---|---|---|
| 1 | `kazazi_ore` hypothesis vs. paper (`x ≠ y`, non-adjacent, `n ≤ d(x)+d(y)`) | **exact** |
| 2 | `kazazi_ore` conclusion vs. "R(G) is connected" | **exact as preconnectedness**; nonemptiness is not stated (O3) |
| 3 | edge cases n ≤ 3 | agree with the paper. n = 1 is now covered (Ore holds vacuously), see below |
| 4 | vacuity | **not vacuous**; an Ore graph that is not Dirac (n = 5, δ = 2) is instantiated in Lean |
| 5 | `kazazi_conjecture_7_8` statement | **unchanged** (`#check` identical to the Dirac review; `review-lean/Restate.lean` still compiles) |
| 6 | `Defs.lean` unchanged | **untracked by git, no recorded hash**; unchanged by the available evidence (O2). sha256 now recorded |
| 7 | `kazazi_conjecture_7_8_of_ore` derives Dirac from Ore | **yes** (`omega` from `hdeg x`, `hdeg y`), same statement as `kazazi_conjecture_7_8` |
| 8 | `checkOre_sound`, Ore split, `atom_ne` | sound theorems; Ore hypothesis used only for distinct non-adjacent vertices |
| 9 | `main_of` and `Ore.mono` | correct; adding an edge preserves Ore |
| 10 | `classListOre_complete` + `reduce` | every configuration's class is in the list |
| 11 | kernel replay, hand-written | 13 modules, 0 failures (`leanchecker_handwritten.log`) |
| 12 | kernel replay, 84 `KLCertsOre` modules | **84/84 ok, 0 failures**, 7567 s sequential (`leanchecker_ore_certs.log`) |
| 13 | negative controls (copy of K04) | 5/5 corruptions rejected; unmodified copy accepted |
| 14 | axioms (`AuditOre.lean`, `Audit.lean`) | only `propext`, `Classical.choice`, `Quot.sound`; no `Lean.ofReduceBool`, no `sorryAx` |
| 15 | forbidden constructs | none (`lean_forbidden.py` exit 0; manual grep; 0 × `native_decide`) |
| 16 | certificate files are data plus `decide +kernel` only | **yes** (`cert_shape_ore.py`, 84 files, 4034 `checkOre_sound` theorems) |
| 17 | independent small-graph sweep (Python) | R(G) connected for all 2078 labelled Ore graphs with n ≤ 6 (181 of them not Dirac, K₁ included) |

## 1. Statement fidelity

### 1.1 The paper

Theorem `thm:main` (`paper/kazazi-backbite.tex`, line 64): "Let G be a graph on n vertices such
that d(x)+d(y) ≥ n for every two distinct non-adjacent vertices x, y. Then R(G) is connected. In
particular Conjecture 1 holds."

§1 defines the backbite at w₁ (k ≥ 3, w₁w_k ∈ E(G), result w_{k−1}⋯w₁ w_k⋯wₙ), says that
backbites at wₙ "are defined symmetrically", and that "a path and its reversal are the same vertex"
of R(G). These are the definitions of arXiv:2610.05068, which the Dirac review already compared with
`Defs.lean`.

### 1.2 `kazazi_ore`, symbol by symbol

`#check` output (`lake env lean Kazazi/AuditOre.lean`, reviewer's run, `auditore.out`):

```
kazazi_ore : ∀ (V : Type u_1) [inst : Fintype V] [DecidableEq V] (G : SimpleGraph V) [inst_2 : DecidableRel G.Adj],
  (∀ (x y : V), x ≠ y → ¬G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y) →
    ∀ (P Q : List V), IsHamPath G P → IsHamPath G Q → Reach G P Q
```

| paper | Lean | assessment |
|---|---|---|
| graph on n vertices | `V`, `[Fintype V]`, `G : SimpleGraph V`, n = `Fintype.card V` | same as the Dirac statement; `DecidableEq`/`DecidableRel` carry no content |
| for every two … x, y | `∀ x y` | both orders are quantified; the condition is symmetric, so this is the same |
| distinct | `x ≠ y` | **present**. Without it, x = y (never adjacent) would force n ≤ 2d(x), i.e. Dirac, and the theorem would collapse to Conjecture 7.8 |
| non-adjacent | `¬ G.Adj x y` | **present**. Without it the condition would bind all pairs, a strictly stronger hypothesis |
| d(x) + d(y) ≥ n | `Fintype.card V ≤ G.degree x + G.degree y` | exact, in ℕ with no subtraction. `G.degree` is Mathlib's degree; its value does not depend on the instance |
| R(G) is connected | `∀ P Q, IsHamPath G P → IsHamPath G Q → Reach G P Q` | preconnectedness, with the `Defs.lean` move set (front, back, reverse), shown faithful in the Dirac review and again here by `RestateOre.lean`. Nonemptiness: see O3 |

`IsHamPath` and `Reach` in the `#check` are `Kazazi.IsHamPath`, `Kazazi.Reach` of `Defs.lean`
(the only definitions with these names in the environment). `kazazi_ore` is `Type*`, so it holds in
every universe.

### 1.3 Edge cases and vacuity

The reviewer's sweep (`ore_sweep.py`, all labelled graphs, n ≤ 6, own code using the paper's moves)
gives:

```
0 {'graphs': 1, 'ore': 1, 'ore_not_dirac': 0, 'ore_disconnected': 0, 'nonore_disconnected': 0, 'ore_empty': 0}
1 {'graphs': 1, 'ore': 1, 'ore_not_dirac': 1, 'ore_disconnected': 0, 'nonore_disconnected': 0, 'ore_empty': 0}
2 {'graphs': 2, 'ore': 1, 'ore_not_dirac': 0, 'ore_disconnected': 0, 'nonore_disconnected': 0, 'ore_empty': 0}
3 {'graphs': 8, 'ore': 1, 'ore_not_dirac': 0, 'ore_disconnected': 0, 'nonore_disconnected': 0, 'ore_empty': 0}
4 {'graphs': 64, 'ore': 10, 'ore_not_dirac': 0, 'ore_disconnected': 0, 'nonore_disconnected': 0, 'ore_empty': 0}
5 {'graphs': 1024, 'ore': 86, 'ore_not_dirac': 60, 'ore_disconnected': 0, 'nonore_disconnected': 0, 'ore_empty': 0}
6 {'graphs': 32768, 'ore': 1978, 'ore_not_dirac': 120, 'ore_disconnected': 0, 'nonore_disconnected': 720, 'ore_empty': 0}
```

* n = 0: the only path is `[]`; the conclusion is `Reach [] []`. Trivial in both readings.
* n = 1: Ore's condition holds vacuously (no two distinct vertices), but Dirac fails (1 ≤ 0 is
  false). So `kazazi_ore` covers K₁ and `kazazi_conjecture_7_8` does not. The paper says the same
  ("K₁ … satisfies Ore's condition vacuously"). The conclusion `Reach [v] [v]` is trivial.
* n = 2: a non-adjacent pair would need 0 ≥ 2, so G = K₂. Paths `[a,b]`, `[b,a]`, joined by
  `reverse` (one vertex of R(G)).
* n = 3: a non-adjacent pair has d(x), d(y) ≤ 1, sum ≤ 2 < 3, so G = K₃. Agrees.
* n = 4: the 10 Ore graphs (K₄, 6 × K₄ − e, 3 × C₄) are all Dirac.
* n = 5: 60 of the 86 Ore graphs are **not** Dirac. So the statement is strictly stronger than
  Conjecture 7.8 on non-trivial graphs.

**Non-vacuity in Lean** (`RestateOre.lean`): `G5` on `Fin 5` is K₄ on {0,1,2,3} plus vertex 4
joined to 0 and 1. Lean proves `G5_ore` (Ore holds, by `decide +kernel`) and `G5_not_dirac`, builds
the Hamiltonian paths `[4,0,2,3,1]` and `[0,4,1,2,3]`, proves that they are different vertices of
R(G5) (`p1_ne_p2`), and derives `(R G5).Reachable ⟦p1⟧ ⟦p2⟧` from the reviewer's statement, hence
from `kazazi_ore`.

### 1.4 The independent restatement (`RestateOre.lean`)

Definitions written from the paper, not from `Kazazi.Defs`:

* `HamSeq`: length n, no repetition, `G.Adj P[i] P[i+1]` (index form).
* `BBfront`: the §1 formula, position by position (1-based): position j holds w_{k−j} for j ≤ k−1
  and w_j for j ≥ k; `3 ≤ k ≤ n`, w₁ ~ w_k.
* `BBback`: the backbite at wₙ, written out literally rather than as `BBfront` on Pᴿ (which is how
  the Dirac review did it): `1 ≤ i ≤ n−2`, wₙ ~ w_i, result w_{i+1}⋯wₙ w_i⋯w₁, i.e. position j
  holds w_{i+j} for j ≤ n−i and w_{n+1−j} otherwise.
* `RV G`: Hamiltonian paths modulo P ∼ Pᴿ; `R G : SimpleGraph (RV G)`: x ~ y iff x ≠ y and one
  backbite carries a representative of one to a representative of the other.
* `OreCond`: `∀ x y, x ≠ y → s(x, y) ∉ G.edgeSet → (n : ℚ) ≤ deg G x + deg G y`, where `deg G x`
  counts `y` with `s(x, y) ∈ G.edgeSet` by `Finset.filter` (not `SimpleGraph.degree`).

Compiled with `lake env lean ../kazazi-backbite-conjecture/review-lean-ore/RestateOre.lean`, exit 0
(only deprecation and linter warnings):

```
theorem thm_main [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hO : OreCond G) :
    (R G).Preconnected
'KazaziOreReview.thm_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'KazaziOreReview.G5_ore' depends on axioms: [propext, Classical.choice, Quot.sound]
'KazaziOreReview.p1_ne_p2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Bridge lemmas proved there: `oreCond_iff` (the reviewer's condition ⟺ the hypothesis of
`kazazi_ore`), `hamSeq_iff`, `front_BB` (Lean's `front` step is `BBfront`), `back_BB` (the
reversal of Lean's `back` step is the literal `BBback`), and `reach_to_R` (each `Reach` step is an
equality or an edge in R(G)). The reverse direction (each edge of R(G) is a `Reach` step) is not
needed for this derivation. It was established for the same move set in the Dirac review.

### 1.5 The Dirac statement is unchanged

* `lake env lean Kazazi/Audit.lean` (reviewer's run, `audit.out`) prints

  ```
  kazazi_conjecture_7_8 : ∀ (V : Type u_1) [inst : Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [inst_2 : DecidableRel G.Adj],
    (∀ (v : V), Fintype.card V ≤ 2 * G.degree v) → ∀ (P Q : List V), IsHamPath G P → IsHamPath G Q → Reach G P Q
  ```

  This is the statement in the Dirac review (§1.2 and the paper's §`sec:lean`), and it has the same
  24 axiom lines (21 × the standard three, `ExitOf.mirror` with `[propext, Quot.sound]`,
  `classList_complete` and `classList_covers` with `[propext]`).
* `review-lean/Restate.lean` (unmodified, mtime 2026-11-27 23:27) still compiles and still derives
  the reviewer's `conj78 : (R G).Preconnected` from `kazazi_conjecture_7_8`, with the standard three
  axioms. If `Defs.lean` had been weakened, this derivation would very likely break.
* `Defs.lean`: see finding O2. `git diff` cannot be used, because all of `lean/Kazazi/` is untracked
  (`git status`: `?? lean/Kazazi/`), and the Dirac review recorded no hash. The available evidence
  is: `Defs.lean` mtime 2026-11-27 14:59 and `Defs.olean` mtime 15:02, both before the Dirac review
  (23:33); `lake build Kazazi --no-build` reports "All targets up-to-date", and lake traces hash the
  source, so the file has the content it was compiled from at 15:02; the text matches the
  definitions quoted in the Dirac review symbol by symbol. For future reviews:

  ```
  8b1556bdc299cbf5693f5af5a79dc651fb54e8c9f092dbc24302a98b230e8315  lean/Kazazi/Defs.lean
  ```

* `kazazi_conjecture_7_8_of_ore` has exactly the type of `kazazi_conjecture_7_8` (`#check` output
  identical up to the name). Its proof is `kazazi_ore V G (fun x y _ _ => … omega)` from
  `hdeg x : n ≤ 2 d(x)` and `hdeg y : n ≤ 2 d(y)`. That is a genuine derivation: 2n ≤ 2(d(x)+d(y)).
  The environment of `Kazazi.Ore.Theorem` loads 0 `Kazazi.KLCerts.*` modules, 84 `KLCertsOre.*`
  modules, and neither `Kazazi.KL.Classes` nor `Kazazi.Theorem` (`EnvModules.lean`). So this is a
  second proof of Conjecture 7.8 with a disjoint set of certificates, as claimed.

## 2. Soundness

Everything below is a Lean theorem that passes the kernel replay. So a mistake in the argument
could only weaken an internal lemma, never the final statement. The reading below checks that the
argument is the one the paper describes, and that nothing is assumed.

* **Where `Ore F` is used.** `Ore F` (Ore/Basic.lean) is
  `∀ x y, x ≠ y → ¬ F.Adj x y → n ≤ ncard N(x) + ncard N(y)`. It can only be applied to a pair with
  proofs of both side conditions, so the type system enforces "only distinct non-adjacent pairs".
  The uses are:
  * `ore_sound` (split rule), with `atom_ne` and the case hypothesis `hadj : ¬ F.Adj …`;
  * `lemma3_ore` (exits exist), with the pair (v, u), `hne.symm` and the given `¬ F.Adj u v`;
  * `four_le_card_ore`, with the pair (u, v);
  * `Ore.mono` in the induction.
  `lemma1_sum` and `l1_sound_sum` take only the numeric hypothesis `n ≤ d(c) + d(c')` for the one
  pair, which is what the crossing lemma of the paper needs (the paper allows c = c' there).
* **The Ore split** (`oreChildren`, `checkOre`). The checker requires `isArr W Y`, `Y ≠ []`,
  `c.1 < W.size`, `c'.1 < W.size` and `c.1 ≠ c'.1`. The children are `W + (c ~ c')` followed by the
  Lemma-1 children of `W + (c ≁ c')`. `ore_sound` proves that every model of W refines to a model of
  some child: if the two vertices are adjacent, the first child; otherwise the non-edge is recorded
  and `l1_sound_sum` applies with `hF _ _ (atom_ne …) hadj`. This is Lemma 1′ of the paper.
* **`atom_ne`.** In a model, `σ.eval W W.xArr` is the flatMap of the items `0 … size−1` in order
  (`eval_xArr_flatMap`). It is Nodup because X is a Hamiltonian path (`hM.hX.1`). So distinct
  items have disjoint vertex lists (`List.nodup_flatMap`, pairwise disjointness). An atom is the
  first or last vertex of its item, and lies in the item (`atom_mem_item`, which uses that items are
  nonempty in a model, `Asg.item_ne`). Hence atoms of items `a.1 ≠ b.1` are different vertices.
  The bound `< W.size` is needed so that both items are among those evaluated; the checker tests it.
  Mathematically this is correct. Atoms of the same item may coincide (a one-vertex segment), and the
  rule correctly refuses them (negative control `split_same`).
* **`checkOre_sound`**: structural recursion over `Cert`, mutual with `checkAllOre_sound`. Leaf:
  `checkLeaf_soundOre`, the Dirac leaf proof verbatim, since moves use no degree condition. Name:
  `name_sound`, which uses no degree condition. `.hyp`: only members of the explicitly proved
  `hyps` list. Contradictory children: `contra_false`. Nothing else is accepted.
* **`main_of`** (Reduction.lean). Strong induction on `(nonEdges G).card`. If G is complete,
  `lemma2`. Otherwise it picks a non-edge `x ≠ y`, and `nonEdges (G ⊔ edge x y) ⊂ nonEdges G`
  (proved). The induction hypothesis applies to `G ⊔ edge x y` via `hmono`, and `prop4` with
  `KeyLemmaAt G` and `Ore G` finishes. For Ore, `hmono` is `Ore.mono le_sup_left`: if x ≠ y are
  non-adjacent in H ≥ F, they are non-adjacent in F, and neighbour sets only grow. Correct. This is
  the direction the induction needs (towards Kₙ), as the paper says.
* **`classListOre_complete`.** It proves, by kernel evaluation, that every `CD` in the box
  `k, e, w, c1, c2 < 6` with `CD.wf = true` is in `classListOre`. In `keyLemmaOre`, `reduce`
  produces, for every configuration of the Key Lemma, a class `d` together with the proofs `d.k < 6`,
  …, `d.c2 < 6` and `CD.wf d = true`, and a model of `toWorld (gworld d)`. So every configuration's
  class is in the list. `reduce` takes no degree hypothesis (the call in `keyLemmaOre` passes none).
  `classListOre` is the same list as the Dirac `classList` (the generated files differ only in names).
* **Wiring.** `classListOre_valid` dispatches each of the 84 classes to `KLCertsOre.Kxx.ok`, whose
  type is fixed by that file's `d`. `cert_shape_ore.py` (the Dirac whitelist adapted to the Ore
  names) checks that every line of the 84 files is data or one of the fixed proof shapes
  (`checkOre_sound … (by decide +kernel)`, `checkNOre_valid … (by decide +kernel) (by decide +kernel)`),
  that `hyps` only cites earlier theorems, and that the class `d` of `Kxx` is entry xx of
  `classListOre`. Result: exit 0, 84 classes, 4034 `checkOre_sound` theorems (3304 shape worlds +
  730 split-off sub-derivations, matching LEAN_STATUS).
* **Changes to `Exits.lean`/`Reduction.lean`.** `lemma3` is now `lemma3_sum` applied to
  `hF v`, `hF u` (same statement). The §4 lemmas take `KeyLemmaAt F` and `Ore F`. `main_dirac` is
  `main_of Dirac` with `Dirac.mono`, `Dirac.ore`, `KeyLemma.at`. `KeyLemma` and `main_of_keyLemma`
  keep their statements. None of this can touch the final statements, which are re-checked above.

## 3. Kernel replay

`lake env leanchecker <module>` re-checks every declaration of the module in the kernel from its
`.olean`, including the `decide +kernel` evaluations. Each module ran on its own, under
`flock /tmp/mr-lake.lock systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0`.

**Hand-written modules** (`leanchecker_handwritten.log`). These are every module whose `.olean` is
newer than the Dirac review, except the 84 `KLCertsOre` files, plus `Defs` and `Lemma1`. All have
rc = 0:

| module | time | module | time |
|---|---|---|---|
| Kazazi.Defs | 9 s | Kazazi.Ore.Theorem | 21 s |
| Kazazi.Lemma1 | 8 s | Kazazi.KL.Aligned | 15 s |
| Kazazi.Exits | 8 s | Kazazi.KL.Reduce | 75 s |
| Kazazi.Reduction | 8 s | Kazazi.KL.Main | 30 s |
| Kazazi.Ore.Basic | 8 s | Kazazi.KL.ClassesOre | 23 s |
| Kazazi.Ore.Calc | 17 s | Kazazi.Theorem | 21 s |
| Kazazi.Ore.Reduction | 21 s | | |

The times are wall-clock and include waiting for the shared lock: the certificate loop was running
at the same time.

`find .lake/build/lib/lean/Kazazi -name '*.olean' -newer review-lean/REVIEW.md` lists exactly
Exits, KL/Aligned, KL/ClassesOre, KL/Main, KL/Reduce, Ore/{Basic,Calc,Reduction,Theorem},
Reduction and Theorem (plus `KLCertsOre`). No Dirac `KLCerts` olean is newer, so the coordinator's
Dirac certificate replay (`review-lean/leanchecker_all_certificates.log`) still applies to the
current oleans.

**Certificate modules** (`leanchecker_ore_certs.log`, `replay_certs.sh`, a sequential loop over
`Kazazi/KLCertsOre/K*.lean`): **84 of 84 modules ok, `FAILS=0`**. Total 7567 s ≈ 2 h 06 min wall-clock, including lock waits while the reviewer's other Lean runs held the lock. The largest are K82 (411 s), K61 (406 s), K60 (397 s) and K66 (373 s). No module needed more than the 7 GB cap. Each line of the log is `ok Kxx <seconds>`.

## 4. Negative controls

`negcontrols.sh`: copies of `KLCertsOre/K04.lean` (the smallest Ore file with a split) under the
scratch namespace `KazaziOreReviewNeg.*`, compiled with `lake env lean`, then deleted
(`negcontrols.log`).

| copy | change | result |
|---|---|---|
| pos | none | accepted (exit 0) |
| move | `c2`: first move `.bb false 3` → `.bb false 4` | rejected: "`decide` proved that the proposition `checkOre [] x2 c2 = true` is false" |
| flip | `c0`: first move `.bb true 3` → `.bb false 3` (other end) | rejected, `checkOre [] x0 c0 = true` is false |
| split_same | `c7` split atoms `(0,false) (7,true)` → `(0,false) (0,true)`: same item, the Dirac-style split `c = c'` | rejected, `checkOre [] x7 c7 = true` is false |
| split_other | `c7` second atom → `(6,false)`, a different item (passes the guard; wrong children) | rejected, same message |
| split_arr | `c7` arrangement `Y`: first two items swapped | rejected, same message |

The copies were deleted afterwards (`ls Neg_*`: none).

## 5. Hygiene

* `lake env lean Kazazi/AuditOre.lean`: all 30 constants depend on subsets of `[propext,
  Classical.choice, Quot.sound]`. `classListOre_complete` and `classListOre_covers` depend on
  `[propext]` only. The output matches LEAN_STATUS line for line. `Kazazi/Audit.lean`: the same, for
  the Dirac constants. No `Lean.ofReduceBool` and no `sorryAx` in either output (grep count 0).
* `python3 -I scripts/lean_forbidden.py lean`: exit 0. It scans every `.lean` file under `lean/`
  outside `.lake`, so it covers `Kazazi/Ore`, `KLCertsOre` and `ClassesOre`.
* Manual grep over `Ore/`, `AuditOre.lean`, `KL/ClassesOre.lean`, `KLCertsOre/`, `Exits.lean`,
  `Reduction.lean`, `Defs.lean` and `Theorem.lean`:
  * 0 hits for `native_decide`, `implemented_by`, `@[extern`, `unsafe`, `opaque`, `sorry`,
    `admit`, `axiom` declarations, `elab`, `macro`, `syntax`, `notation`, `run_cmd`, `#eval`,
    `initialize`, `import Lean` and `debug.`;
  * the only `ofReduceBool` is in the docstring of `AuditOre.lean`;
  * the `set_option`s are only `linter.unusedSectionVars` (Ore/Calc, Ore/Reduction, Reduction) and
    the two `synthInstance` limits in `ClassesOre`;
  * the certificate files contain no `set_option`.
* There are 4204 `decide +kernel` in `KLCertsOre` and `ClassesOre`: 4034 `v_i`, 2 × 84 for `ok`,
  and 2 in `ClassesOre`.
* The translator `tools/translate.py --ore` is untrusted, as before. It only switches names and
  mirrors `oreChildren` to choose children. The kernel recomputes everything it emits.

## 6. Findings

| id | severity | finding |
|---|---|---|
| O1 | low (documentation) | `paper/kazazi-backbite.tex` is now out of date. §`sec:lean` (line 402) says "The Ore-type condition of Theorem `thm:main` is not formalized; Lean covers its Dirac case." The `Lean` item of §`sec:checks` (line 384) says the same. §`sec:lean` shows only `kazazi_conjecture_7_8`. The paper should state `kazazi_ore`, mention the separate Ore certificates, and cite this review. |
| O2 | low (process) | `lean/Kazazi/` (including `Defs.lean`) is untracked by git, and the Dirac review recorded no hash. So "Defs.lean is unchanged" can be supported only by mtimes, lake freshness, the unchanged `#check` and the fact that `Restate.lean` still compiles, not by `git diff`. Commit `lean/Kazazi/`, or at least record the sha256 above, before the next change. |
| O3 | info | As in the Dirac case (R2), the Lean statement is preconnectedness. The paper's proof adds "for n ≥ 3 an Ore graph is Hamiltonian, so R(G) ≠ ∅". That nonemptiness (Ore's theorem) is not formalized, and Mathlib has no Dirac or Ore Hamiltonicity theorem. It is classical and not part of the new claim. The paper's own gloss of "connected" is "any two Hamiltonian paths …". |
| O4 | info | The Lean Ore split is a little more permissive than `review2/checker_ore.py`: it does not refuse a split when `c ~ c'` is already known. LEAN_STATUS says so. It is proved sound, and it applies the Ore hypothesis only in the non-adjacent branch, so it is no stronger. |
| O5 | info | `lemma1_sum`/`l1_sound_sum` duplicate `lemma1`/`l1_sound` (about 160 lines), to avoid rebuilding the Dirac certificates. This costs maintainability, not correctness. Deduplicating would force a ≈2 h Dirac re-check. |
| O6 | info | Neither the Dirac nor the Ore Lean proof is in `defaultTargets` or in CI (CI runs only the Python checkers). The Lean result rests on manual runs like this one. Given the 2 h cost this is reasonable, but say so where the result is cited. |

No finding is important or blocking.

## 7. Answer

**Does `kazazi_ore` faithfully state the paper's main theorem?** **Yes.** `Kazazi.kazazi_ore` says:
for every finite simple graph G on n vertices such that d(x) + d(y) ≥ n for every two distinct
non-adjacent vertices x, y, any two Hamiltonian paths of G are connected by backbite moves, where a
path and its reversal are the same vertex of R(G). That is Theorem `thm:main`, with "connected" read
as preconnected (O3), the reading that the Dirac statement and the paper's own gloss use. Both side
conditions (x ≠ y, non-adjacency) are present, the inequality is exact, and the move set is that of
`Defs.lean`. The reviewer's restatement with R(G) as a quotient graph and the literal backbite at wₙ
is derived from it in Lean. The statement is not vacuous, and it applies to graphs with δ < n/2.
Its proof passes the kernel: all 84 Ore certificate modules and every changed hand-written module replay through `leanchecker` without error, with only the three standard axioms.

**Is the Dirac statement unchanged?** **Yes.** `kazazi_conjecture_7_8` has exactly the type
recorded in `review-lean/REVIEW.md`, and `review-lean/Restate.lean` still derives the Dirac review's
restatement from it. `Defs.lean` shows no sign of change. It is not under git, however, so this rests
on mtimes, lake's content hashes and the unchanged `#check`, not on `git diff` (O2).
`kazazi_conjecture_7_8_of_ore` is a genuine second derivation of the same statement, from the Ore
certificates only.

## Reproduction

```
cd math-results/lean && export PATH=$HOME/.elan/bin:$PATH
L="flock /tmp/mr-lake.lock systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0"
R=../kazazi-backbite-conjecture/review-lean-ore
$L lake build Kazazi.Ore.Theorem --no-build
$L lake env lean Kazazi/AuditOre.lean
$L lake env lean Kazazi/Audit.lean
$L lake env lean $R/RestateOre.lean
$L lake env lean ../kazazi-backbite-conjecture/review-lean/Restate.lean
$L lake env lean $R/EnvModules.lean
$R/replay_modules.sh $R/leanchecker_handwritten.log Kazazi.Exits Kazazi.Reduction ...  # bash
$R/replay_certs.sh $R/leanchecker_ore_certs.log          # ≈ 2 h, one module at a time
$R/negcontrols.sh
python3 -I $R/cert_shape_ore.py .
python3 -I $R/ore_sweep.py 6                              # 9 s
(cd .. && python3 -I scripts/lean_forbidden.py lean)
```

(The shell scripts are bash; under zsh, `$L` does not word-split, so call the scripts or spell the
prefix out.)
