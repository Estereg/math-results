# Lean formalization of Conjecture 7.8 (Kazazi, arXiv:2610.05068): status

**Result: Conjecture 7.8 is proved in Lean 4 (v4.35.0, Mathlib v4.35.0) with no hypothesis left.**
The proof uses no `sorry`, `admit`, `native_decide`, `implemented_by` or extra axiom. The computer part
(the 3304 derivations of PROOF.md §6) is checked by kernel evaluation (`decide +kernel`) of a
Boolean checker whose soundness is proved in Lean. The reduction of §5 (configurations → classes →
worlds) is also proved in Lean, not only tested.

Route for the Key Lemma: **(b) a verified checker**. The derivation calculus is defined in Lean and
its soundness is proved once. The author's certificates are translated into Lean terms by an
untrusted script, and the kernel checks every certificate.

## The statement (`#check` output)

```
kazazi_conjecture_7_8 : ∀ (V : Type u_1) [inst : Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [inst_2 : DecidableRel G.Adj],
  (∀ (v : V), Fintype.card V ≤ 2 * G.degree v) → ∀ (P Q : List V), IsHamPath G P → IsHamPath G Q → Reach G P Q
Conjecture78 : Prop
KeyLemma : Prop
main_of_keyLemma : KeyLemma → Conjecture78
keyLemma : KeyLemma
```

The definitions are in `lean/Kazazi/Defs.lean`. Each docstring quotes the paper's wording.

* `IsHamPath G P := P.Nodup ∧ (∀ x, x ∈ P) ∧ P.IsChain G.Adj`: a sequence of all vertices without
  repetition, with consecutive vertices adjacent.
* `BBStep G P Q`, three constructors:
  * `front`: for `P = (w₁,…,wₙ)`, `3 ≤ k ≤ n` and `w₁ ~ w_k`, the result is
    `(w_{k-1},…,w₁,w_k,…,wₙ)`, i.e. `(P.take (k-1)).reverse ++ P.drop (k-1)`.
  * `back`: the symmetric move at `wₙ` with target `w_i`, `1 ≤ i ≤ n-2`, `wₙ ~ w_i`. The result is
    `(w₁,…,w_i,wₙ,…,w_{i+1})`.
  * `reverse`: `P → Pᴿ`. This implements "a path and its reversal are the same vertex of R(G)".
    It is not an extra move: the paper identifies P with Pᴿ (§1). Without that identification the
    statement would be a different and stronger claim. Even K₂ has no backbite from [a,b] to [b,a].
* `Reach G := Relation.ReflTransGen (BBStep G)`. Steps are defined on all lists. A step from a
  Hamiltonian path gives a Hamiltonian path (`Kazazi.Reach.isHamPath`), so the component of a
  Hamiltonian path consists of Hamiltonian paths, as in R(G).
* "minimum degree at least n/2" is `∀ v, Fintype.card V ≤ 2 * G.degree v`.
* All `n` are covered. For `n = 1` the hypothesis fails; for `n = 0, 2` the statement is trivial.

`KeyLemma` (`lean/Kazazi/Reduction.lean`) is the Key Lemma of §3, stated with lists:

```
def KeyLemma : Prop :=
  ∀ (V : Type u) [Fintype V] (F : SimpleGraph V), Dirac F →
    ∀ (u v : V), ¬ F.Adj u v → ∀ (L R : List V),
      (L ++ R).Nodup → (∀ x, x ∈ L ++ R) → L.IsChain F.Adj → R.IsChain F.Adj →
      L.getLast? = some u → R.head? = some v →
      ∀ (A B : List V) (a b : V), L ++ R = A ++ B → A.head? = some a → B.head? = some b →
        A.length ≠ L.length → F.Adj a b →
        ∀ E E' : List V, ExitOf F u v (L ++ R) E → ExitOf F u v (A.reverse ++ B) E' →
          Reach F E E'
```

How this matches §3:

* `P = L ++ R = (p₁…pₙ)` with `L = (p₁…p_m)`, `u = p_m`, `v = p_{m+1}`.
* `A = (p₁…p_{j-1})`, `B = (p_j…pₙ)`, so `2 ≤ j ≤ n`. The condition `|A| ≠ |L|` is `j ≠ m+1`.
* `F.Adj a b` is `p₁ ~ p_j`, and `A.reverse ++ B` is `P'`.
* `ExitOf` (`Exits.lean`) is §2's definition of `E_c(P)` in block form. Its docstring gives the
  index dictionary.

`Dirac F` is `∀ v, card V ≤ 2 * (F.neighborSet v).ncard`, and `dirac_iff` relates it to
`G.degree`.

## What is proved, file by file (`lean/Kazazi/`)

| file | content | lines |
|---|---|---|
| `Defs.lean` | definitions and `Conjecture78` | 80 |
| `Basic.lean` | block forms of backbites, inversion, (F1) invertibility, (F2) rotation `reach_rotate`, preservation of Hamiltonian paths | 214 |
| `Lemma1.lean` | **Lemma 1** (generalised crossing), `lemma1` | 102 |
| `Complete.lean` | **Lemma 2** (R(Kₙ) connected), `lemma2` | 97 |
| `Exits.lean` | exits, **Lemma 3** `lemma3` (from `lemma3_sum`; also `lemma3_ore`), mirror principle `ExitOf.mirror`, the §2 Remark `exit_of_junction` | 254 |
| `Reduction.lean` | `KeyLemma`, (K1) `keyLemma_any`, (K2) `exits_clique`, **Proposition 4** `prop4`, induction on non-edges `main_of` / `main_dirac`, `main_of_keyLemma`; stated for `KeyLemmaAt F` and Ore's condition, so that the Ore form reuses them (see "Ore form") | 400 |
| `Calc/Defs.lean`, `Calc/Sem.lean` | worlds, models, `Valid W`, evaluation, known adjacencies | 265 |
| `Calc/Leaf.lean` | moves (bb), (rot) and `checkLeaf_sound` | 202 |
| `Calc/Replace.lean` | replacing a segment by parts, model transfer `model_replace` | 407 |
| `Calc/Split.lean` | naming rule `name_sound`, Lemma-1 split rule `l1_sound` | 323 |
| `Calc/Check.lean` | certificates, checker, **`check_sound : check hyps W c = true → Valid W`** (with `∀ H ∈ hyps, Valid H`), naming trees `checkN_valid` | 159 |
| `KL/Pieces.lean`, `KL/Facts.lean`, `KL/Bounds.lean`, `KL/Aligned.lean` | words over pieces, exit words, exit facts, cutting `P` at sorted boundaries, exits in index form | ~590 |
| `KL/ClassWorld.lean` | classes `CD = (k; e, w, c1, c2)`, condition `CD.wf`, class world `gworld d`, renumbering `toWorld`, `model_toWorld` | 232 |
| `KL/Reduce.lean`, `KL/Main.lean` | orientation of `P'`, **§5 reduction `reduce`**: every configuration is a model of the class world of its class | ~445 |
| `KL/Classes.lean` (generated) | the 84 classes; `classList_complete` (every `wf` class with entries < 6 is in the list, by `decide +kernel`); `classList_covers`; `classList_valid` | 200 |
| `KLCerts/K00 … K83.lean` (generated, 14 MB) | one file per class: 4071 kernel-checked theorems `v_i : Valid x_i` (3304 shape worlds and 767 split-off sub-derivations), and `ok : Valid (toWorld (gworld d))` via the naming tree | — |
| `Theorem.lean` | `keyLemma : KeyLemma` and `kazazi_conjecture_7_8` | 43 |
| `Audit.lean` | `#check` and `#print axioms` | — |
| `tools/translate.py` | untrusted translator from the author's certificates to Lean terms | 652 |

About 4000 lines of hand-written Lean, plus 14 MB of generated certificate terms.

### Axioms (`lake env lean Kazazi/Audit.lean`)

```
'Kazazi.kazazi_conjecture_7_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.keyLemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.main_of_keyLemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.lemma1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.lemma2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.lemma3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.exit_of_junction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.ExitOf.mirror' depends on axioms: [propext, Quot.sound]
'Kazazi.exits_clique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.keyLemma_any' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.prop4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.main_dirac' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.reach_rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Calc.checkLeaf_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Calc.name_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Calc.l1_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Calc.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.KL.reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.KL.model_toWorld' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.KL.classList_complete' depends on axioms: [propext]
'Kazazi.KL.classList_covers' depends on axioms: [propext]
'Kazazi.KL.classList_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.KLCerts.K00.ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.KLCerts.K83.ok' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`decide +kernel` adds no axiom: `Lean.ofReduceBool` does not appear.

## How the computer part is trusted

* **Trusted:** the Lean kernel, the definitions in `Defs.lean`, and the statement above.
* **Not trusted:** `tools/translate.py` and the pickles/JSON. The translator only produces hints:
  * the arrangement `Y` and the vertices `c, c'` of each split;
  * which naming steps to apply;
  * each move as `(bb|rot, flip, k)`.

  The Lean checker recomputes every child world, every contradiction and every move, and accepts
  only what its proven-sound rules justify.
* **Input:** `referee/certs_json/`, produced by `referee/convert_certs.py` with the restricted
  unpickler. It is git-ignored; regenerate it with `referee/run_all.sh`, or run only its
  `convert_certs.py` step.
* **Negative controls, all rejected by the kernel:**
  * permuting two items of `X'` in a shape world;
  * a wrong class `d` in a class file;
  * flipping one move flag.

  Deleting all `E` facts of the smallest world was accepted. That world's facts are all consecutive
  pairs of `X` or `X'`, so they are known anyway.
* **Class completeness:** the 84 classes are not taken from `gen_lemmas.py`. Lean proves that every
  class arising from a configuration satisfies `CD.wf` (`reduce`). It also checks, by kernel
  evaluation over all `k, e, w, c1, c2 < 6`, that the `wf` classes are exactly the listed 84
  (`classList_complete`).
* **Shapes:** the 4884 shapes / 3304 worlds of §5 are not trusted either. They are produced inside
  Lean by the naming rule from one class world per class (one segment per piece). The translator
  found that this reaches exactly the author's 3304 shape worlds, and every one is used.

## Discrepancies with the written proof

None is a mathematical error. All are harmless, but each is a place where Lean required more than
the text says.

1. **Lemma 1 needs `n ≥ 1`.** For `n = 0` its conclusion is false. It is only used for `n ≥ 4`.
2. **(K2) needs `n ≥ 3`.** The text assumes it. Lean derives `n ≥ 4` from `δ ≥ n/2` and the
   existence of a non-edge (`four_le_card`).
3. **Proposition 4, case "both paths use e".** The text applies (K1) directly. Lean also needed two
   facts the text does not state:
   * the deleted edge is not `e` (otherwise the new path could not contain `e`);
   * the added edge is not `e`, so `p₁ ~ p_j` holds in `F`.

   Both follow from the paths having no repeated vertex (`pos_unique`). The referee lists the
   second one as implicit step 1.
4. **Proposition 4, case "exactly one path uses e".** The Remark of §2 yields `Q*` only up to
   reversal: `Q*` or `Q*ᴿ` is an exit. This is harmless because paths are taken up to reversal.
   For the same reason `S(P)` was taken to be `{P, Pᴿ}` rather than `{P}`.
5. **Exits of `P'`.** `ExitOf` uses whichever orientation of the path contains `(u,v)`. The §5
   claim on the orientation of `P'` is proved as `orient_P'`. The claim that an exit decomposition
   always lies in the canonical orientation (never in the reversed one) needed a separate argument
   (`exit_aligned`, `no_rev_pair`).
6. **§5 hypotheses.** PROOF.md lists "consecutive pieces are joined by an edge" as a hypothesis.
   The author's `gen_lemmas`/referee `worlds.py` do not count these joins as "mentioned ends" when
   building shapes; they only add joins between named points. The Lean class world states every
   join as a fact on segment ends. This is a superset of the author's hypotheses, all of them true,
   and the shapes are generated from the other hypotheses only, exactly as the author does.
7. **The calculus is slightly more general than §6, and nothing in §6 is weakened:**
   * facts may mention ends of segments ("atoms"), not only points;
   * the Lemma-1 "inside a segment" case is one cut `S = S₁S₂` followed by naming steps, instead of
     the four cases `(L,p,q,R)`;
   * the non-edges `c ≁ y₁`, `c' ≁ yₙ` are always recorded, as atoms;
   * consecutive atoms (not only points) of `X`, `X'` are known adjacent.

   Every rule is proved sound. The author's derivations translate one-to-one: 2102 Lemma-1 splits,
   604 399 moves. The extra naming nodes reproduce the author's case distinctions.
8. **Contradictory shapes and cases** are not discarded by assumption. The checker detects them
   syntactically (`contra`), and Lean proves that a contradictory world has no model.

**No genuine mathematical error was found** in §1–§6 of PROOF.md.

## Ore form

**Result: the Ore-type strengthening (PROOF.md §9.2; paper, Theorem `thm:main`) is proved in Lean.**
The proof uses the 84 Ore certificates of `proof/certs_ore/`, and it does not use the Dirac
certificates of `Kazazi/KLCerts/` at all: the environment of `Kazazi.Ore.Theorem` loads 0 modules
`Kazazi.KLCerts.*`, 84 modules `Kazazi.KLCertsOre.*`, and not `Kazazi.KL.Classes`. Conjecture 7.8 is
derived from it again (`kazazi_conjecture_7_8_of_ore`), so Lean now has two proofs of Conjecture 7.8
with disjoint sets of certificates.

### The statement (`#check` output, `lake env lean Kazazi/AuditOre.lean`)

```
kazazi_ore : ∀ (V : Type u_1) [inst : Fintype V] [DecidableEq V] (G : SimpleGraph V) [inst_2 : DecidableRel G.Adj],
  (∀ (x y : V), x ≠ y → ¬G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y) →
    ∀ (P Q : List V), IsHamPath G P → IsHamPath G Q → Reach G P Q
kazazi_conjecture_7_8_of_ore : ∀ (V : Type u_1) [inst : Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [inst_2 : DecidableRel G.Adj],
  (∀ (v : V), Fintype.card V ≤ 2 * G.degree v) → ∀ (P Q : List V), IsHamPath G P → IsHamPath G Q → Reach G P Q
conjecture78_of_ore : Conjecture78
ConjectureOre : Prop
KeyLemmaOre : Prop
main_of_keyLemmaOre : KeyLemmaOre → ConjectureOre
keyLemmaOre : KeyLemmaOre
@Ore : {V : Type u_1} → [Fintype V] → SimpleGraph V → Prop
Calc.ValidOre : Calc.World → Prop
```

`IsHamPath`, `Reach` and `Conjecture78` are the unchanged definitions of `Defs.lean`. The hypothesis
is Ore's condition as in the paper: `d(x) + d(y) ≥ n` for any two distinct non-adjacent `x, y`.
`KeyLemmaOre` is `KeyLemma` with `Ore F` in place of `Dirac F`. `Ore F` is the condition stated with
`Set.ncard`, and `ore_iff` relates it to `G.degree`.

### Where the Dirac hypothesis was used, and its Ore analogue

| use | Dirac | Ore |
|---|---|---|
| Lemma 1 (crossing) | `lemma1`, any `c, c'` | `lemma1_sum`: one pair with `d(c) + d(c') ≥ n` (all that the proof uses); `lemma1_ore` (Lemma 1′): distinct non-adjacent `c, c'` |
| Lemma 3 (exits exist) | Lemma 1 for `(v, u)` | the same pair; it is non-adjacent and distinct, so Lemma 1′ applies (`lemma3_sum`, `lemma3_ore`) |
| `n ≥ 4` in (K2) | `four_le_card` | `four_le_card_ore`: `d(u), d(v) ≤ n − 2` and `d(u) + d(v) ≥ n` |
| induction on non-edges | `Dirac.mono` | `Ore.mono`. The induction goes from `G` to `G + xy`, towards `K_n`, so it needs the condition to be preserved when an edge is added. It is: degrees do not decrease, and the set of non-adjacent pairs only shrinks. |
| Key Lemma | `KeyLemma`, Dirac certificates | `KeyLemmaOre`, Ore certificates |
| split rule of the calculus | `l1_sound`: Lemma 1 for any atoms `c, c'` | `ore_sound`, the Ore split, described below |

The reduction of §5 (`Kazazi.KL.reduce`), the leaf and naming rules, and Proposition 4 itself use no
degree condition beyond the ones listed.

**The Ore split** (`oreChildren W Y c c'` in `Kazazi/Ore/Calc.lean`). It applies to atoms `c, c'` of
two different items (`c.1 ≠ c'.1`, both `< W.size`). Its children are:

* `W + (c ~ c')`;
* the Lemma-1 children of `W + (c ≁ c')`.

Atoms of different items are different vertices in every model (`atom_ne`, because `X` has no
repeated vertex). So in the second case Ore's condition gives `d(c) + d(c') ≥ n`, and Lemma 1 holds
for this pair (`l1_sound_sum`). This is the rule of `review2/checker_ore.py` (c ≠ c′, extra case
"c ~ c′", c ≁ c′ recorded in the other cases), except that the Python checker also refuses a split
when `c ~ c'` is already known. The Lean rule does not have this restriction, which soundness does
not need. The rule is no stronger: it applies Lemma 1 only to two distinct vertices, and only in
the case where they are non-adjacent. The checker `checkOre` reads the same
certificate type `Cert` as `check`. A `.split` node is interpreted as an Ore split; the leaf, naming,
`.hyp` and naming-tree (`checkN`) parts are the same Boolean functions as for Dirac.

### Files

| file | content | lines |
|---|---|---|
| `Ore/Basic.lean` | `Ore`, `ore_iff`, `Dirac.ore`, `Ore.mono`, `lemma1_sum`, `lemma1_ore`, `four_le_card_ore` | 100 |
| `Exits.lean`, `Reduction.lean` | generalized in place (see below) | — |
| `Ore/Calc.lean` | `ValidOre`, `checkLeaf_soundOre`, `l1_sound_sum`, `atom_ne`, `oreChildren`, `ore_sound`, `checkOre`, **`checkOre_sound`**, `checkNOre_valid` | 321 |
| `Ore/Reduction.lean` | `KeyLemmaOre`, `ConjectureOre`, `main_ore` (instance of `main_of`), `main_of_keyLemmaOre` | 54 |
| `KL/ClassesOre.lean` (generated) | `classListOre` (the same 84 classes), `classListOre_complete`, `classListOre_covers`, `classListOre_valid` | 200 |
| `KLCertsOre/K00 … K83.lean` (generated, 13 MB) | 4034 kernel-checked theorems `v_i : ValidOre x_i` (3304 shape worlds and 730 split-off sub-derivations), `ok : ValidOre (toWorld (gworld d))` | — |
| `Ore/Theorem.lean` | `keyLemmaOre`, **`kazazi_ore`**, `kazazi_conjecture_7_8_of_ore`, `conjecture78_of_ore` | 59 |
| `AuditOre.lean` | `#check` and `#print axioms` | 53 |
| `tools/translate.py --ore` | translator, Ore mode | — |

**Changes to existing files.** These avoid duplicating §4. No definition of `Defs.lean` was changed,
and the statement of `kazazi_conjecture_7_8` is unchanged.

* `Exits.lean`: `lemma3` is now derived from `lemma3_sum`, which needs only `d(v) + d(u) ≥ n`.
  `lemma3_ore` was added. The statement of `lemma3` is unchanged.
* `Reduction.lean`: `keyLemma_any`, `exits_clique`, `rep_clique`, `rep_nonempty`, `block_claim`,
  `step_claim` and `prop4` now take `KeyLemmaAt F` (the Key Lemma for this one graph) and `Ore F`
  instead of `KeyLemma` and `Dirac F`. `rep_nonempty` also takes `u ≠ v`. The induction is
  `main_of`, which works for any class of graphs closed under adding an edge. `main_dirac` (same
  statement as before) is its instance via `KeyLemma.at` and `Dirac.ore`, and `four_le_card` is
  derived from `four_le_card_ore`. `KeyLemma`, `main_dirac` and `main_of_keyLemma` keep their
  statements.
* `Lemma1.lean` and `Calc/*` were **not** changed, although `lemma1` and `l1_sound` are special cases
  of `lemma1_sum` and `l1_sound_sum`. Changing them would invalidate the `.olean` of every Dirac
  certificate module and force a new 1 h 49 min kernel check. So `lemma1_sum` (30 lines) and
  `l1_sound_sum` (130 lines) are copies with the degree hypothesis replaced. The Dirac certificate
  modules did not need a rebuild: after the change, `lake build Kazazi` rebuilt only `Exits`,
  `Reduction`, `KL/Aligned`, `KL/Reduce`, `KL/Main` and `Theorem`. The Dirac audit
  (`Kazazi/Audit.lean`) gives exactly the axiom lists above.

### Axioms (`lake env lean Kazazi/AuditOre.lean`)

```
'Kazazi.kazazi_ore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.kazazi_conjecture_7_8_of_ore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.conjecture78_of_ore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.keyLemmaOre' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.main_of_keyLemmaOre' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.lemma1_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.lemma1_ore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Ore.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Dirac.ore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.four_le_card_ore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.lemma3_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.lemma3_ore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.exits_clique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.keyLemma_any' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.prop4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.main_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.main_ore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Calc.checkLeaf_soundOre' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Calc.l1_sound_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Calc.atom_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Calc.ore_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Calc.checkOre_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Calc.checkNOre_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.KL.reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.KL.classListOre_complete' depends on axioms: [propext]
'Kazazi.KL.classListOre_covers' depends on axioms: [propext]
'Kazazi.KL.classListOre_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.KLCertsOre.K00.ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.KLCertsOre.K82.ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.KLCertsOre.K83.ok' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`Lean.ofReduceBool` does not appear (0 occurrences in the output). `python3 -I
scripts/lean_forbidden.py lean` passes; it covers the new files.

### The Ore certificates

* **Input:** `referee/certs_json_ore/` (git-ignored), produced by `python3 -I convert_certs.py
  ../proof/certs_ore certs_json_ore` with the restricted unpickler. It contains the same 84 classes
  as `certs_json/`.
* **Translation:** `tools/translate.py --classes --ore`.
  * Content: 2051 Ore splits (the count of `checker_ore.py`), 59 990 naming nodes, 81 828 leaves
    and 581 083 moves. There are 10 721 contradictory children, which need no derivation.
  * All 3304 shape worlds are reached from the class worlds and used ("unused roots []" for every
    class), and the 84 classes equal the `wf` classes of the box.
  * The translator is untrusted, as before. Its Dirac output was regenerated after the change and is
    byte-identical to `Kazazi/KLCerts/` and `KL/Classes.lean`.
* **Negative controls,** all checked by `decide +kernel` (scratch file, not in the repository):
  * a Dirac certificate whose split uses two atoms of the same item (`K54.c29`): `check` accepts it,
    and `checkOre` returns `false`;
  * an Ore certificate (`KLCertsOre.K00.c2`): `checkOre` accepts it, and `check` returns `false`;
  * the same Ore certificate with `c` moved into the item of `c'`: `checkOre` returns `false`.

### How to rebuild

```
cd lean    # from the repository root
export PATH=$HOME/.elan/bin:$PATH
# (optional) regenerate the Ore certificate terms
(cd ../kazazi-backbite-conjecture/referee && python3 -I convert_certs.py ../proof/certs_ore certs_json_ore)
python3 -I Kazazi/tools/translate.py --classes --ore ../kazazi-backbite-conjecture/referee/certs_json_ore Kazazi/KLCertsOre
# build the 84 Ore certificate modules ONE AT A TIME
for m in $(ls Kazazi/KLCertsOre | sed 's/.lean//'); do lake build Kazazi.KLCertsOre.$m; done
lake build Kazazi.Ore.Theorem
lake env lean Kazazi/AuditOre.lean
```

`Kazazi.lean` (the root of `lake build Kazazi`) does not import the Ore files, so the Dirac build
does not need the Ore certificates. Build the Ore form with `lake build Kazazi.Ore.Theorem`.
Every command above was run as `flock <lockfile> systemd-run --user --scope -q -p
MemoryMax=7G -p MemorySwapMax=0 <cmd>`.

### Sizes and build times

The machine was shared with other Lean jobs during the build, so the times are upper bounds.

| item | value |
|---|---|
| hand-written Lean, new | 587 lines in 5 files (`Ore/*`, `AuditOre`). `Exits` +16 lines, `Reduction` +17 lines. |
| generated | 84 files, 13 MB, 4034 `decide +kernel` theorems, plus `KL/ClassesOre.lean` |
| kernel check of all Ore certificates | 7389 s ≈ 2 h 03 min sequential (sum of lake's per-module times); largest K72 526 s, K82 470 s |
| peak memory | 5.65 GB (K82), under the 7 GB cap. No module was split further than the Dirac translator does (threshold 300 moves). |
| `lake build Kazazi.Ore.Theorem` after the certificates | 6 s (`ClassesOre` 4.4 s); `AuditOre.lean` 1.5 s |

## Third proof via (L3) (paper §10: Theorems A, C and Corollary B)

> Independent review: [`review-lean-l3/REVIEW.md`](review-lean-l3/REVIEW.md). Both final theorems are faithful; all 54 modules were replayed by `leanchecker` (0 failures); 6 negative controls were rejected. The three Lean proofs share no certificate, but they do share the hand-written parts (the reduction, exits, Lemma 1 and the split rules), so an error there would affect all three.

**Result: Theorems A and C and Corollary B of the paper's §10 are proved in Lean.** This gives a third
Lean proof of Conjecture 7.8 and a second Lean proof of the Ore form. The final theorems do not load
any module `Kazazi.KLCerts.*` or `Kazazi.KLCertsOre.*`, nor `Kazazi.KL.Classes` or
`Kazazi.KL.ClassesOre`. The audit counts the modules in the environment of `Kazazi.L3.Theorem`: 0
`KLCerts`, 0 `KLCertsOre`, 46 `L3Cert`. No definition of `Defs.lean` and no existing file was changed.
The new files are `Kazazi/L3/*`, `Kazazi/L3Cert/*`, `Kazazi/AuditL3.lean` and
`Kazazi/tools/translate_l3.py`.

### Definitions (`#print`, `lake env lean Kazazi/AuditL3.lean`)

```
def Kazazi.edgeDist : {V : Type u} → List V → List V → ℕ :=
fun {V} P Q => {e | e ∈ pathEdges P ∧ e ∉ pathEdges Q}.ncard
def Kazazi.Lk : {V : Type u} → [Fintype V] → SimpleGraph V → ℕ → Prop :=
fun {V} [Fintype V] F k => ∀ (P Q : List V), IsHamPath F P → IsHamPath F Q → edgeDist P Q ≤ k → Reach F P Q
def Kazazi.L3 : {V : Type u} → [Fintype V] → SimpleGraph V → Prop :=
fun {V} [Fintype V] F => Lk F 3
Kazazi.DChain.refl : IsHamPath F P → DChain F k 0 P P
Kazazi.DChain.step : IsHamPath F P → edgeDist P Q ≤ k → DChain F k r Q R → DChain F k (r + 1) P R
```

`pathEdges (w₁,…,wₙ) = [s(w₁,w₂), …, s(wₙ₋₁,wₙ)]` is a list of unordered pairs (`Sym2 V`). So
`edgeDist P Q = |E(P) ∖ E(Q)|` with `E(P)` the set of undirected edges, as in §10.1. `DChain F k r P R`
says that there are Hamiltonian paths `P = Z₀, …, Z_r = R` of `F` with `d(Z_{i-1}, Z_i) ≤ k`.

### The statements (`#check` output)

```
thmA : ∀ {V : Type u_1} [inst : Fintype V] {F : SimpleGraph V} {u v : V},
  ¬F.Adj u v → ∀ {L R : List V}, (L ++ R).Nodup → (∀ (x : V), x ∈ L ++ R) →
  List.IsChain F.Adj L → List.IsChain F.Adj R → L.getLast? = some u → R.head? = some v →
  ∀ {A B : List V} {a b : V}, L ++ R = A ++ B → A.head? = some a → B.head? = some b →
  A.length ≠ L.length → F.Adj a b → ∀ {E E' : List V},
  ExitOf F u v (L ++ R) E → ExitOf F u v (A.reverse ++ B) E' → ∃ r ≤ 3, DChain F 3 r E E'
keyLemmaAt_of_L3 : ∀ {V : Type u_1} [inst : Fintype V] {F : SimpleGraph V}, L3 F → KeyLemmaAt F
corB_dirac : Conjecture78 ↔ ∀ (V : Type u_1) [inst : Fintype V] (F : SimpleGraph V), Dirac F → L3 F
corB_ore : ConjectureOre ↔ ∀ (V : Type u_1) [inst : Fintype V] (F : SimpleGraph V), Ore F → L3 F
lk_zero : ∀ {V : Type u_1} [inst : Fintype V] (F : SimpleGraph V), Lk F 0
lk_one : ∀ {V : Type u_1} [inst : Fintype V] (F : SimpleGraph V), Lk F 1
l2_of_l1_dirac : ∀ {V : Type u_1} [inst : Fintype V] {F : SimpleGraph V}, Dirac F → Lk F 1 → Lk F 2
l3_of_l2_dirac : ∀ {V : Type u_1} [inst : Fintype V] {F : SimpleGraph V}, Dirac F → Lk F 2 → L3 F
l2_of_l1_ore : ∀ {V : Type u_1} [inst : Fintype V] {F : SimpleGraph V}, Ore F → Lk F 1 → Lk F 2
l3_of_l2_ore : ∀ {V : Type u_1} [inst : Fintype V] {F : SimpleGraph V}, Ore F → Lk F 2 → L3 F
l3_dirac : ∀ {V : Type u_1} [inst : Fintype V] {F : SimpleGraph V}, Dirac F → L3 F
l3_ore : ∀ {V : Type u_1} [inst : Fintype V] {F : SimpleGraph V}, Ore F → L3 F
kazazi_conjecture_7_8_via_L3 : ∀ (V : Type u_1) [inst : Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [inst_2 : DecidableRel G.Adj],
  (∀ (v : V), Fintype.card V ≤ 2 * G.degree v) → ∀ (P Q : List V), IsHamPath G P → IsHamPath G Q → Reach G P Q
kazazi_ore_via_L3 : ∀ (V : Type u_1) [inst : Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [inst_2 : DecidableRel G.Adj],
  (∀ (x y : V), x ≠ y → ¬G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y) →
    ∀ (P Q : List V), IsHamPath G P → IsHamPath G Q → Reach G P Q
```

* `thmA` has the hypotheses of `KeyLemmaAt F` (a Key Lemma configuration) and **no degree
  condition**. Its conclusion is Theorem A: a chain of `r ≤ 3` steps, each of edge distance `≤ 3`.
* `corB_dirac` and `corB_ore` are Corollary B in both directions. `Conjecture78` and `ConjectureOre`
  are the unchanged statements of `Defs.lean` and `Ore/Reduction.lean`.
* `lk_one` is Theorem C (i), in every graph. `l2_of_l1_*` and `l3_of_l2_*` are Theorem C (ii) and
  (iii), with the hypotheses as in the paper.
* The two final theorems have exactly the statements of `kazazi_conjecture_7_8` and `kazazi_ore`.

### How each part is proved

| file | content | lines |
|---|---|---|
| `L3/Defs.lean` | `pathEdges`, `edgeDist`, `Lk`, `L3`, `DChain`; edges of appends and reversals; `DChain.reach : Lk F k → DChain F k r P R → Reach F P R` | 185 |
| `L3/Chain.lean` | valid arrangements, junction distance, `checkChain`. Lemma `lem:ports`: `validArr_ham` (a valid arrangement is a Hamiltonian path) and `edgeDist_le_jdist` (edge distance ≤ junction distance), in every graph; `checkChain_sound` | 198 |
| `L3/Calc.lean` | the calculus M_k: `Mode` (none / dirac / ore), `ValidM mode k W`, certificates `MCert` with chain leaves, the move leaves of §6, the naming rule, the Lemma-1 split (Dirac) or the Ore split, `.hyp`; **`checkM_sound`**. Theorem A certificates `ACert`, `checkA`, **`checkA_sound`** | 212 |
| `L3/ClassesA.lean` (generated) | the 88 chains of Appendix A, one entry per class; `classListA_complete` (the same completeness check as `classList_complete`, in a file that does not import the old certificates); `tableA_ok` (kernel check of all entries) | 126 |
| `L3/ThmA.lean` | **`thmA`** from `Kazazi.KL.reduce`; `keyLemmaAt_of_L3` | 54 |
| `L3/CorB.lean` | **`corB_dirac`**, **`corB_ore`**, through `main_of` | 44 |
| `L3/Pure.lean` | signed permutations; the pure world `pureW t π` (`t` segments, `X' = π`, no facts); `decomp`; `lk_zero`; **`lk_succ`** | 423 |
| `L3Cert/Step1`, `Step2D`, `Step2O`, `Step3D`, `Step3O` (generated) | certificates of the steps `(L0)⇒(L1)` (mode none), `(L1)⇒(L2)` and `(L2)⇒(L3)` (Dirac and Ore); each `Index.lean` has `certList`, `cover`, `valid`, `step` | 46 files, 12 MB |
| `L3/Theorem.lean` | `lk_one`, the steps, `l3_dirac`, `l3_ore`, the two final theorems | 76 |
| `AuditL3.lean` | `#print`, `#check`, `#print axioms`, module count | 70 |
| `tools/translate_l3.py` | untrusted translator | 592 |

About 1200 lines of hand-written Lean.

**Theorem A.** The reduction of §5 (`Kazazi.KL.reduce`) uses no degree condition. It makes every
configuration a model of the class world `toWorld (gworld d)` of its class `d`. The 88 chains of
`research-k3/tables/KL_piece_chains.txt` are written in the coordinates of these class worlds. For the
classes 60, 61, 82 and 83 the certificate first applies the naming rule to the segment of the piece
that starts at `w = p_j`. This gives the two cases `|K| = 1` and `K = (w, K°)` of the paper. `checkA 3 3`
checks every arrangement (each item once, each junction known), each step (junction distance ≤ 3) and
the length (≤ 4 arrangements). `validArr_ham` and `edgeDist_le_jdist` turn this into `DChain F 3 r`
in every model, in every graph. This is Lemma `lem:ports` of the paper. A size-1 piece is covered
because its two atoms are then the same vertex, which can only lower the edge distance. If the exit
of `P'` comes out reversed, the last path of the chain is replaced by its reversal, which has the same
edges (`DChain.rev_end`). All 88 chains passed unchanged.

**The pure cover is proved, not computed.** `research-k3` checks by computer that every pair at edge
distance `k` is a model of one of its pure worlds, up to symmetry (Lemma 4.1 of `REPORT.md`). In
Lean this is a theorem, `decomp`, for any two Hamiltonian paths:
* cut `X` at every edge that `X'` lacks (`List.splitBy`), which gives `t ≤ d(X,X') + 1` blocks;
* every block is traversed by `X'` contiguously, in one direction (`chain_infix`);
* so `X' = peval τ π` for a signed permutation `π` of the blocks (`assemble`).

Then `(X, X')` is a model of `pureW t π`, through the existing `model_toWorld`. `lk_succ` needs, for
every `t ≤ k + 2` and every signed permutation `π`, that `pureW t π` or `pureW t (flipAll π)` (X'
reversed) is valid in M_k. Each `Index.lean` checks this cover by kernel evaluation over all signed
permutations (`cover`). The certificate of `pureW t π` applies the naming rule to every block end that
is an endpoint of a junction of `X` or `X'`. This gives the block shapes of `research-k3/pure.py`
(X, FL, FSL, F, FS, L, SL, S). Shape worlds whose junction distance is already `≤ k` get the
one-step chain `[X, X']`. They are the worlds that `pure.py` drops because single-vertex blocks re-glue,
and also all patterns with fewer than `k + 2` blocks or with a junction of `X` kept. The other shape worlds
receive the author's certificate for the certified pure world of their orbit. The pickles hold one
world per orbit under reversal of `X`, reversal of `X'` and exchange of `X` and `X'`. The translator
moves the certificate to the other members of the orbit by relabelling the items (`sym_relabel`,
`sym_tree`), and the kernel re-checks the result. No symmetry is assumed in Lean.

**Theorem C (i).** `lk_zero` (`(L0)` in every graph) follows from `decomp`, since edge distance 0
gives one block. `(L0) ⇒ (L1)` is `lk_succ` in mode `none`, with the move leaves of §6 (backbite and
rotation, `checkLeaf`) found by a breadth-first search in the translator. So `lk_one` holds in every
graph.

**Split rules.** Mode `dirac` uses `l1Children` and `l1_sound`, and mode `ore` uses `oreChildren` and
`ore_sound`. These are the existing rules of `Calc/Split.lean` and `Ore/Calc.lean`, unchanged.

### Axioms (`lake env lean Kazazi/AuditL3.lean`)

```
'Kazazi.kazazi_conjecture_7_8_via_L3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.kazazi_ore_via_L3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.thmA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.keyLemmaAt_of_L3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.corB_dirac' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.corB_ore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.lk_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.lk_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.l2_of_l1_dirac' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.l3_of_l2_dirac' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.l2_of_l1_ore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.l3_of_l2_ore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.l3_dirac' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.l3_ore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.lk_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Calc.checkM_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Calc.checkA_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Calc.checkChain_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Calc.edgeDist_le_jdist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.Calc.validArr_ham' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.KL.classListA_complete' depends on axioms: [propext]
'Kazazi.KL.tableA_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.L3Cert.Step1.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.L3Cert.Step2D.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.L3Cert.Step3D.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.L3Cert.Step2O.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kazazi.L3Cert.Step3O.step' depends on axioms: [propext, Classical.choice, Quot.sound]
Kazazi.KLCerts.*: 0, Kazazi.KLCertsOre.*: 0
Kazazi.KL.Classes: false, Kazazi.KL.ClassesOre: false
Kazazi.L3Cert.*: 46
```

`Lean.ofReduceBool` does not appear (0 occurrences). `python3 -I scripts/lean_forbidden.py lean`
exits with status 0.

### The certificates

* **Input:** `research-k3/out_pure_L2.pkl`, `out_pure_L3.pkl`, `out_pure_L2_ore.pkl`,
  `out_pure_L3_ore.pkl`, read by `translate_l3.py` with a restricted unpickler that accepts only
  `set`, `frozenset`, `tuple`, `list` and `dict`. Theorem A reads `research-k3/tables/KL_piece_chains.txt`.
* **Translator:** `tools/translate_l3.py`, untrusted. It reuses the Python mirror of the Lean calculus
  in `tools/translate.py`. Its output is deterministic: a second run gave byte-identical files.

| step | mode | representatives `π` | modules | chain leaves / steps | splits | naming nodes | one-step chains | moves |
|---|---|---|---|---|---|---|---|---|
| `(L0)⇒(L1)` `Step1` | none | 5 | 1 | 0 / 0 | 0 | 21 | 10 | 16 |
| `(L1)⇒(L2)` `Step2D` | dirac | 29 | 3 | 991 / 4021 | 22 | 1061 | 270 | 0 |
| `(L1)⇒(L2)` `Step2O` | ore | 29 | 3 | 902 / 3707 | 22 | 1019 | 270 | 0 |
| `(L2)⇒(L3)` `Step3D` | dirac | 221 | 17 | 10 766 / 25 255 | 133 | 16 271 | 7112 | 0 |
| `(L2)⇒(L3)` `Step3O` | ore | 221 | 17 | 10 458 / 24 809 | 133 | 16 128 | 7112 | 0 |

These counts are larger than those of the paper's Table `tab:L3stats`, for two reasons. Every member
of an orbit gets its own copy of the certificate. A split that occurs in several shape worlds is
counted once per occurrence. No shape world was left without a certificate. A separate script run
over all signed permutations found that every certified pure world (65 and 1014, Dirac and Ore) is
matched by at least one shape world.

* **Negative controls,** all decided by `decide +kernel` (scratch file, not in the repository):
  * the Theorem A table is rejected by `checkA 2 3` (some class needs a step of distance 3) and by
    `checkA 3 2` (some chain has 4 arrangements);
  * a Step2D certificate with a split (`Step2D.P00.c0`) is accepted in mode `dirac` at level 1, and
    rejected in mode `none`, in mode `ore`, and at level 0;
  * a Step3D certificate (`Step3D.P06.c1`) is accepted at level 2 and rejected at level 1;
  * `cover` fails for Step2D when the first entry of `certList` is dropped;
  * `checkChain` rejects a step of junction distance 2 at level 1 and accepts it at level 2.

### How to rebuild

```
cd lean    # from the repository root
export PATH=$HOME/.elan/bin:$PATH
R=../kazazi-backbite-conjecture/research-k3
python3 -I Kazazi/tools/translate_l3.py thmA $R/tables/KL_piece_chains.txt Kazazi/L3/ClassesA.lean
python3 -I Kazazi/tools/translate_l3.py pure 1 none - Kazazi/L3Cert/Step1
python3 -I Kazazi/tools/translate_l3.py pure 2 dirac $R/out_pure_L2.pkl Kazazi/L3Cert/Step2D
python3 -I Kazazi/tools/translate_l3.py pure 2 ore $R/out_pure_L2_ore.pkl Kazazi/L3Cert/Step2O
python3 -I Kazazi/tools/translate_l3.py pure 3 dirac $R/out_pure_L3.pkl Kazazi/L3Cert/Step3D 6000
python3 -I Kazazi/tools/translate_l3.py pure 3 ore $R/out_pure_L3_ore.pkl Kazazi/L3Cert/Step3O 6000
# build the certificate modules ONE AT A TIME
for d in Step1 Step2D Step2O Step3D Step3O; do
  for m in $(ls Kazazi/L3Cert/$d | grep '^P' | sed 's/.lean//') Index; do lake build Kazazi.L3Cert.$d.$m; done
done
lake build Kazazi.L3.Theorem
lake env lean Kazazi/AuditL3.lean
```

Every Lean command was run as `flock <lockfile> systemd-run --user --scope -q -p
MemoryMax=7G -p MemorySwapMax=0 <cmd>`. `Kazazi.lean` (the root of `lake build Kazazi`) does not
import the new files.

### Sizes and build times

One Lean process at a time. Peak memory is the cgroup peak (`memory.peak`) of each `lake build`.

| item | value |
|---|---|
| hand-written Lean, new | ≈ 1200 lines in 8 files; each builds in under 2 s |
| generated | 47 files, 12 MB: 46 certificate modules (661 theorems, 651 `decide +kernel` calls) and `ClassesA.lean` |
| `ClassesA.lean` (Theorem A, 88 chains) | 4.8 s, 0.7 GB |
| `Step1` | 1.4 s |
| `Step2D`, `Step2O` | 87 s and 84 s; peak 2.2 GB |
| `Step3D`, `Step3O` | 936 s and 896 s; largest module 85 s; peak 3.4 GB (`Step3O.P03`) |
| total kernel check of the second proof's certificates | ≈ 2010 s ≈ 34 min |
| `lake build Kazazi.L3.Theorem` after the certificates | 1.6 s; `AuditL3.lean` 1.4 s |

The first Step3D `Index.lean` failed: `simp` hit the recursion limit on a 221-way membership case
split. The generator now writes `valid` as a nested `List.forall_mem_cons` term. Only the `Index`
files changed, and all five were rebuilt.

## What is NOT proved

* Nothing remains open for Conjecture 7.8 itself or for its Ore-type strengthening (see "Ore form"),
  nor for Theorems A and C and Corollary B of the paper's §10 (see "Third proof via (L3)").
* Not formalized:
  * Conjecture (O) (§9.1);
  * the lemmas of §9.3;
  * any bound on the number of backbites.
* The proof is not constructive in any useful sense (it uses `Classical`). No explicit backbite
  sequence is extracted.

## How to rebuild

```
cd lean    # from the repository root
export PATH=$HOME/.elan/bin:$PATH
# (optional) regenerate the certificate terms; needs referee/certs_json (see above)
python3 -I Kazazi/tools/translate.py --classes ../kazazi-backbite-conjecture/referee/certs_json Kazazi/KLCerts
# build the 84 certificate modules ONE AT A TIME (lake would run them in parallel: ~4 GB each)
for m in $(ls Kazazi/KLCerts | sed 's/.lean//'); do lake build Kazazi.KLCerts.$m; done
lake build Kazazi
lake env lean Kazazi/Audit.lean
```

`ulimit -v 7000000` cannot be used: Lean 4.35 aborts at start-up ("failed to create thread"),
because it reserves 10–20 GB of address space. The builds here ran under a cgroup cap instead:
`systemd-run --user --scope -p MemoryMax=7G -p MemorySwapMax=0`.

**Memory of a clean build (measured 2026-11-28).** In a clean checkout, the 84 certificate modules
dominate the memory and time of a plain `lake build Kazazi.KL.Classes` (or `ClassesOre`). The module
`Classes` is cheap. Lake has no `-j` flag: it runs as many modules in parallel as the Lean thread
pool allows, which is `LEAN_NUM_THREADS`, or the core count by default. Each certificate needs
4–5.65 GB, so several of them run at once and exceed the cap:

| run (7 GB cap unless stated) | peak | time |
|---|---|---|
| clean `lake build Kazazi.KL.Classes`, default threads | OOM at 7 GB and at 10 GB | — |
| clean `lake build Kazazi.KL.Classes`, `LEAN_NUM_THREADS=2` (2 certificates at a time) | 7 GB | 52 min (1 h 49 min CPU) |
| clean `lake build Kazazi.KL.ClassesOre`, `LEAN_NUM_THREADS=2` | OOM while K82 (5.65 GB alone) was building | — |
| `Kazazi/KL/Classes.lean` alone, certificates built, default threads | 0.68 GB | 5 s |
| `Kazazi/KL/ClassesOre.lean` alone, certificates built | 1.0 GB | 5 s |
| `classList_complete` alone; `classList_covers` alone; the 84-way `classList_valid` alone | 1.0 GB; 0.37 GB; 0.33 GB | 3 s; 2 s; 5 s |
| `Kazazi/Theorem.lean`; `Kazazi/Ore/Theorem.lean` | 0.34 GB; 0.32 GB | 2 s each |

So build the certificates one module at a time, as in the loops above. One process at a time stays
under 6 GB. After that step, `lake build Kazazi` and `lake build Kazazi.Ore.Theorem` stay under 1 GB
at the default thread count. On a 16 GB CI runner, `LEAN_NUM_THREADS=2` also fits: two
certificates at a time need at most about 11 GB, and each family takes about 1 h. The CI workflow
does not build the Kazazi library at present, because `Kazazi` is not one of the `defaultTargets`.

## Independent kernel replay

On 2026-11-28 the coordinator replayed all 84 certificate modules with `lake env leanchecker
Kazazi.KLCerts.Kxx`. This re-checks every declaration of the module in the kernel from its `.olean`,
including the evaluation of `decide +kernel`. There were 0 failures, and the replay took 6316 s in
total. The log is `review-lean/leanchecker_all_certificates.log`. The independent reviewer had already
replayed the 21 hand-written modules (`review-lean/REVIEW.md`, item 14). This closes its finding R4.

## Sizes and build times (this machine, one Lean process at a time)

| item | value |
|---|---|
| hand-written Lean | ≈ 4000 lines, 23 files; builds in about 1 min |
| generated certificates | 84 files, 14 MB, 4071 kernel-checked `decide +kernel` theorems |
| certificate content | 2102 Lemma-1 splits, 61 715 naming nodes, 87 435 leaves, 604 399 moves |
| kernel check of all certificates | 6549 s ≈ 1 h 49 min sequential; largest file K82: 474 s |
| peak memory | 4.2 GB per certificate file |
| final `lake build Kazazi` after the certificates | 10 s; `Audit.lean` 1.5 s |

A first attempt checked each class as one `decide` and was OOM-killed at 7 GB. The certificates are
therefore split: sub-derivations of more than 300 moves become separate theorems, used through the
proven-sound `.hyp` leaf.

Nothing was committed or pushed.
