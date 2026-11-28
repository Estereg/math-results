# Referee report: the Lean proof via (L3) (paper §10)

Reviewer: an independent AI referee (Claude Opus 5.5). Date: 2026-11-28.

Scope: `lean/Kazazi/L3/` (8 files), `lean/Kazazi/L3Cert/` (46 modules), `lean/Kazazi/AuditL3.lean`,
`lean/Kazazi/tools/translate_l3.py`, the section "Third proof via (L3)" of `LEAN_STATUS.md`, and the
paper's abstract, §1, §8, §9, §10, limitations and Appendix A. I edited nothing outside this
directory and committed nothing.

All commands were run from `lean/` with `export PATH=$HOME/.elan/bin:$PATH`, each Lean or lake call
prefixed by `flock /tmp/mr-lake.lock systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0`.
One Lean process ran at a time. `lake build Kazazi.L3.Theorem --no-build` reported
`All targets up-to-date (1084 jobs)` before I started.

## Verdict

| # | task | verdict | evidence |
|---|---|---|---|
| 1 | statement fidelity | **pass** (3 nits) | `StmtCheck.lean`, `stmtcheck.out`, `auditl3.out` |
| 2 | independence from KLCerts / KLCertsOre / KL.Classes / KL.ClassesOre | **pass** | `imports_closure.py` → `imports.out`; `DepCheck.lean` → `depcheck.out`; `AuditL3` count |
| 3 | soundness of `checkA`, `checkM`, `decomp`, `lk_succ`; cover; relabelling | **pass** | source reading; everything is a kernel-checked theorem |
| 4 | kernel replay (`leanchecker`) of all 54 modules | **pass**: 54/54 accepted, 0 failures, 1544 s in total | `replay.py` → `replay.tsv` |
| 5 | negative controls | **pass** (6 of 6 rejected; one first attempt was a no-op, see below) | `neg.py` → `neg.tsv`; `Diag2D.lean` |
| 6 | hygiene | **pass** | `auditl3.out`; `lean_forbidden.py` exit 0 |
| 7 | the paper's claims about the formalization | **pass** with 3 minor corrections | §7 below |

**Does each main theorem faithfully state its claim?**

* `kazazi_conjecture_7_8_via_L3`: **yes.** Its type is `Conjecture78` (Kazazi's Conjecture 7.8),
  by `rfl`, and it is syntactically identical to the type of `kazazi_conjecture_7_8`.
* `kazazi_ore_via_L3`: **yes.** Its type is `ConjectureOre` (the paper's Theorem `thm:main`), by
  `rfl`, and it is syntactically identical to the type of `kazazi_ore`, up to the name of the universe
  variable.
* `thmA` (Theorem A): **yes.**
* `corB_dirac`, `corB_ore` (Corollary B): **yes**, with the caveat in finding N1. As propositions they
  are equivalences between two statements that are both proved, so they are trivially true. The
  content is that the `←` direction is proved without Theorem C, and that holds (§2).
* `lk_one`, `l2_of_l1_*`, `l3_of_l2_*` (Theorem C): **yes.**

No finding affects correctness. No finding is above "minor".

## 1. Statement fidelity

Definitions as printed by Lean (`auditl3.out`, `stmtcheck.out`), compared with the paper's §10.

* **`pathEdges`**: `[s(w₁,w₂), …, s(wₙ₋₁,wₙ)]` in `Sym2 V`, that is, unordered pairs. So `E(X)` is the
  set of undirected edges of `X`, as in §10.1.
* **`edgeDist P Q`** `= {e | e ∈ pathEdges P ∧ e ∉ pathEdges Q}.ncard`. The set is a subset of a
  list, so it is finite and `ncard` is its real cardinality. (On an infinite set `ncard` is `0`. That
  would make `Lk` stronger, not weaker, and it cannot happen here.) This is the paper's
  `d(X,X') = |E(X) ∖ E(X')|`.
  * *Symmetry.* On arbitrary lists `edgeDist` is not symmetric, for example `[0,1,2]` against
    `[0,1]`. On two Hamiltonian paths it is symmetric, because both have `n − 1` distinct edges
    (`pathEdges_nodup`). The paper states this symmetry. No Lean statement needs it: `Lk` quantifies
    over ordered pairs `(P, Q)`, so it requires both `d(P,Q) ≤ k ⇒ P ≈ Q` and `d(Q,P) ≤ k ⇒ Q ≈ P`.
    It is at least as strong as the paper's `(L_k)` under either reading. `lk_succ` proves `Lk`
    for the same ordered reading, so the chain of implications is consistent. The reversal lemmas
    `edgeDist_reverse_left/right` are proved and are the only invariances that are used.
* **`Lk F k`** `:= ∀ P Q, IsHamPath F P → IsHamPath F Q → edgeDist P Q ≤ k → Reach F P Q`. This is
  Definition `def:Lk`, with `≈_F` as `Reach F`, the relation of the main statement. **`L3 F := Lk F 3`.**
  It is not vacuous: it is a universal statement over the Hamiltonian paths of `F`.
* **`DChain F k r P R`**: `refl` needs `IsHamPath F P`, and `step` needs `IsHamPath F P` and
  `edgeDist P Q ≤ k`. So every member `Z₀ … Z_r` of a chain is a Hamiltonian path of `F`, and there
  are exactly `r` steps. This is the conclusion of Theorem A.
* **`thmA`**: its hypotheses are exactly those of `KeyLemmaAt F` (`keyLemmaAt_of_L3` is
  `intro …; exact (thmA …).reach h3`), for an arbitrary `F` with no degree condition. The
  conclusion `∃ r ≤ 3, DChain F 3 r E E'` is Theorem A: `X = Z₀, …, Z_r = X'` with `r ≤ 3` and
  `d(Z_{i−1}, Z_i) ≤ 3`. `ExitOf` and the configuration encoding are the ones the earlier referees
  reviewed (`review-lean/`, `review-lean-ore/`). They are unchanged: `git status` shows no modified
  Lean file.
* **`keyLemmaAt_of_L3 : L3 F → KeyLemmaAt F`**: "(L3) in F implies the Key Lemma in F", as in the
  proof of Corollary B.
* **`corB_dirac : Conjecture78 ↔ ∀ V F, Dirac F → L3 F`** and
  **`corB_ore : ConjectureOre ↔ ∀ V F, Ore F → L3 F`**: Corollary B for both classes. The universe
  is the same on both sides. `Dirac F` is `∀ v, n ≤ 2·|N(v)|` and `Ore F` is
  `∀ x ≠ y, ¬adj → n ≤ |N(x)| + |N(y)|`, with `dirac_iff`/`ore_iff` translating to `G.degree`. See
  N1 for why the equivalence is trivial as a proposition and what makes it meaningful.
* **`lk_zero : ∀ F, Lk F 0`**: the paper says "every graph satisfies (L0)".
  **`lk_one : ∀ F, Lk F 1`**: Theorem C (i), in every graph.
* **Steps**: `l2_of_l1_dirac : Dirac F → Lk F 1 → Lk F 2` and `l3_of_l2_dirac : Dirac F → Lk F 2 → L3 F`
  are Theorem C (ii). The `_ore` versions are (iii). These match the paper: the hypotheses are on
  the same graph `F`, with no "for all graphs" strengthening hidden in the hypothesis.
  `l3_dirac`/`l3_ore` are "hence every Dirac/Ore graph satisfies (L3)".
* **Final theorems** (`StmtCheck.lean`, all checks pass):
  ```
  example : (type_of% @kazazi_conjecture_7_8_via_L3.{u}) = (type_of% @kazazi_conjecture_7_8.{u}) := rfl
  example : (type_of% @kazazi_ore_via_L3.{u}) = (type_of% @kazazi_ore.{u}) := rfl
  example : (type_of% @kazazi_conjecture_7_8_via_L3.{u}) = Conjecture78.{u} := rfl
  example : (type_of% @kazazi_ore_via_L3.{u}) = ConjectureOre.{u} := rfl
  ```
  A metaprogram compares the stored types after renaming the universe parameters. It reports
  `syntactically equal … = true` for both pairs.
* **Vacuity.** The final statements are those of the earlier, already reviewed theorems. Their
  hypotheses are satisfiable (complete graphs, for example) and `Reach` is the reviewed relation:
  front and back backbites with `3 ≤ k` / `1 ≤ i ≤ n−2` and the adjacency side conditions, plus
  reversal. The intermediate notions are not vacuous either: `ValidM` and `ChainOK` quantify over
  models, which `model_toWorld` constructs from real pairs of paths in `lk_succ` and `thmA`.

## 2. Independence

Three independent checks.

1. **Source import closure** (`imports_closure.py`, `imports.out`): `Kazazi.L3.Theorem` has 87
   modules in its closure, 76 of them local. None of them is `Kazazi.KLCerts.*`,
   `Kazazi.KLCertsOre.*`, `Kazazi.KL.Classes`, `Kazazi.KL.ClassesOre`, `Kazazi.Theorem` or
   `Kazazi.Ore.Theorem`. The only local non-L3 modules are the shared infrastructure: `Defs`,
   `Basic`, `Lemma1`, `Complete`, `Exits`, `Reduction`, `Calc.*` (calculus and the soundness of the
   Lemma-1 split), `KL.{Pieces,Facts,Bounds,Aligned,ClassWorld,Reduce,Main}` and
   `Ore.{Basic,Calc,Reduction}`. I probed `Kazazi.Calc.Check`, which is imported. It holds the generic
   checker `check`/`checkN` and `contra` with their soundness theorems, and no certificate data.
2. **Environment module list** (`DepCheck.lean`, `depcheck.out`; and the `#eval` in `AuditL3`):
   loading only `Kazazi.L3.Theorem` gives 0 modules `KLCerts`, 0 `KLCertsOre`, and neither
   `KL.Classes` nor `KL.ClassesOre`.
3. **Constant-level closure** (`DepCheck.lean`): the transitive closure of each theorem's type and
   value, mapped to modules.
   * `kazazi_conjecture_7_8_via_L3` (10 795 constants) uses `L3Cert.Step1.*`, `Step2D.*` and
     `Step3D.*`, and **no `Step2O`/`Step3O` module**.
   * `kazazi_ore_via_L3` uses `Step1.*`, `Step2O.*` and `Step3O.*`, and **no Dirac step module**.
   * `corB_dirac` and `corB_ore` use **no `L3Cert` module and not `L3.Pure`**. So Corollary B is
     proved from Theorem A (`L3.ClassesA`) and the induction alone, not from Theorem C.
   * `thmA` uses no degree-condition certificate. `lk_one` uses only `Step1`.

So the claim in LEAN_STATUS and in §9 holds: the third proof loads none of the certificates of the
first two. It does share the human-part infrastructure (reduction, exits, Lemma 1, the split rules
and their soundness proofs). §9 says "no certificate in common", which is accurate. See N3.

## 3. Soundness

Every soundness claim is a Lean theorem whose axioms are `propext`, `Classical.choice` and
`Quot.sound` (`auditl3.out`). The certificates are discharged by `decide +kernel` against these
theorems. So a rule that "accepts too much" could only make a `decide +kernel` call succeed on a
`checkM`/`checkA` value. It could not make a false `ValidM`/`ChainOK` provable. I still read the
rules, looking for a soundness statement that is weaker than the use made of it.

* **`checkChain` / `checkChain_sound`** (`L3/Chain.lean`). `validArr`: `isArr` (each item once) and
  each junction `pairIn … (known W)`. `known W` contains the facts `E` and the junctions of `X` and
  `X'`, which are edges in every model (`pairIn_known`). `validArr_ham` derives `IsHamPath` from
  this and the model. `edgeDist_le_jdist` bounds `edgeDist` by the number of junctions of `a` that
  are absent from `b` as unordered atom pairs. Its proof maps every edge of `E(Z) ∖ E(Z')` either
  into an item, where it is impossible because both arrangements contain all items, or to a
  junction of `Z` that is not a junction of `Z'`. `checkChain` pins `head = X` and `last = X'` by
  `arrEq`, and `stepsOK` bounds every consecutive step. The output is a `DChain` with
  `zs.length − 1` steps. This is Lemma `lem:ports`. Nothing is over-accepting.
* **`checkA` / `checkA_sound`** (`L3/Calc.lean`). Its leaves are `checkChain` plus
  `zs.length ≤ r + 1`, which gives `r' ≤ r`. Its naming nodes require `isSeg i`, `i < size` and
  exactly two children. A child is skipped only when `contra C = true`, and `contra_false` shows that
  `contra` is false in every model. `name_sound` gives a refining model. There is no `hyp` and no
  split, so Theorem A uses no degree condition, as claimed.
* **`checkM` / `checkM_sound`**. The rules are as follows.
  * `chain`: `checkChain` plus `DChain.reach` under `Lk F k`.
  * `moves`: `checkLeaf` of §6, valid in every graph.
  * `split`: `splitOK` is `false` in mode `none`. `dirac` requires an arrangement `Y` and calls
    `l1_sound` under `Dirac F`. `ore` requires distinct `c.1 ≠ c'.1` in range and calls `ore_sound`
    under `Ore F`. `Mode.Holds` supplies exactly that hypothesis.
  * `name`: as above.
  * `hyp`: `hyps.contains W`, with `hv : ∀ H ∈ hyps, ValidM mode k H` an explicit hypothesis of
    `checkM_sound`. In the certificate files every `hyps` list is discharged by previously proved
    theorems `v0, v1, …` of the same module (`exacts [v3]` and so on). So `.hyp` is lemma sharing,
    not an assumption. Well-foundedness is automatic, because the `v_j` are earlier declarations.
* **`decomp`** (`L3/Pure.lean`). It uses `List.splitBy` with `r x y = decide (s(x,y) ∈ pathEdges X')`,
  so the blocks are the maximal runs of `X` whose inner edges all lie in `X'`. The blocks are
  non-empty (`nil_notMem_splitBy`), and `t ≤ d(X,X') + 1`, because the `t − 1` junction edges are
  distinct (`pathEdges_nodup` of `X`) and missing from `X'` (`isChain_getLast_head_splitBy`).
  Each block is an infix of `X'` or of its reverse (`chain_infix`). `assemble` then writes `X'` as
  `peval τ π` with `π.map fst` a permutation of `range t`. This proves Lemma 4.1 of
  `research-k3/REPORT.md` (the pure cover), which was previously a computer check. Lean proves only
  `≤ d + 1`. The paper's "exactly `k + 1`" is not needed, because `lk_succ` asks for every
  `t < k + 3`.
* **`lk_succ`**. If `d ≤ k`, it uses `Lk F k`. Otherwise it decomposes. Then `(X, X')`, or
  `(X, X'ᴿ)` when the cover gives the flipped representative, is a model of `pureW t π` by
  `model_toWorld`. `covers_pureG` and the non-emptiness of the blocks discharge its side conditions,
  and the facts are empty. `ValidM` gives `Reach`. The flipped case composes with
  `reach_reverse'`. Its hypothesis `hc` covers **every** `t` with `1 ≤ t < k + 3` and **every**
  `π ∈ signedPerms t`.
* **The cover.** Each `Index.lean` proves `cover : ∀ t < k+3, 1 ≤ t → ∀ π ∈ signedPerms t,
  (t, π) ∈ certList ∨ (t, flipAll π) ∈ certList` by `decide +kernel`. `signedPerms t` is defined
  as all `t`-tuples over `{(i,b) | i < t}` filtered by "indices are a permutation of `range t`",
  and `mem_signedPerms` proves that it is exactly the set of signed permutations. So the cover is
  checked over the real set, not over a list supplied by the generator. The counts are consistent:
  `certList` has 5, 29, 29, 221 and 221 entries. A full set of representatives modulo `flipAll` has
  `Σ_{t ≤ k+2} 2^t t!/2`, which is 1 + 4 = 5, then + 24 = 29, then + 192 = 221.
  `valid : ∀ p ∈ certList, ValidM …` is a term built from the per-entry theorems `okN`, each of
  which states its own `pureW t π` in its type.
* **Orbit relabelling.** It is not used in Lean at all. Each of the 221 (or 29, or 5)
  representatives has its own theorem `okN : ValidM mode k (pureW t π)`, whose proof is
  `checkM_sound … (by decide +kernel)` on that exact world. The translator applies the symmetries
  (`sym_relabel` and `sym_tree` for reversal of `X`, swap, and swap with reversal) and the
  subsumption match (`tr.subsumes`) in Python. The kernel then re-runs `checkM` on the relabelled
  certificate against the concrete world, so a wrong relabelling would make the `decide` fail. The
  only symmetry used in Lean is `flipAll` (reversal of `X'`), and it is proved in `lk_succ`.
* **`lk_zero`** uses `decomp` with `t = 1`, where `signedPerms 1` is computed by `decide +kernel`, and
  `reach_reverse`. **`lk_one`** is `lk_succ .none 0 Step1.step trivial lk_zero`. Mode `none` refuses
  every split (`splitOK .none = false`), so (i) holds in every graph.

I found no rule that accepts more than its soundness theorem allows, and no soundness theorem that is
weaker than its use.

## 4. Kernel replay

`python3 -I replay.py` runs `lake env leanchecker <module>` on each of the 8 modules of
`Kazazi/L3` and the 46 of `Kazazi/L3Cert`, one at a time. The result is in `replay.tsv`: module,
wall-clock seconds, peak RSS, exit code and output.

All 54 modules were accepted: exit code 0 and no output for every module.

| group | modules | total time | slowest module | peak RSS |
|---|---|---|---|---|
| `Kazazi.L3.*` | 8 | 34 s | `ClassesA` 7 s | 1.9 GB |
| `L3Cert.Step1` | 2 | 8 s | `P00` 4 s | 1.5 GB |
| `L3Cert.Step2D` | 4 | 63 s | `P00` 28 s | 2.7 GB |
| `L3Cert.Step2O` | 4 | 67 s | `P01` 28 s | 2.7 GB |
| `L3Cert.Step3D` | 18 | 766 s | `P03` 81 s | 4.2 GB (`Index`) |
| `L3Cert.Step3O` | 18 | 605 s | `P03` 51 s | 4.2 GB (`Index`) |
| **total** | **54** | **1544 s ≈ 26 min** | | |

Each figure includes about 3.5 s of loading the imported environment (a trivial module such as
`L3.Defs` takes 3.9 s). The replay re-checks every declaration of the module, including all the
`decide +kernel` proofs of the certificates. It does not re-check the imported modules (Mathlib and
the shared `Kazazi` infrastructure), which is the standard per-module use of `leanchecker`. The
times scale with certificate size: the 5.5 MB of `Step3D` takes 766 s and the 8 KB of `Step1`
takes 8 s, as a real replay should. The total is consistent with the paper's "about 34 minutes"
(LEAN_STATUS: build time, elaboration plus kernel).

## 5. Negative controls

`python3 -I neg.py` writes an unmodified copy and a corrupted copy of each target under scratch
names in `./neg/` and elaborates both with `lake env lean`. It then deletes `./neg/`, and the
deletion was confirmed. The unmodified copies are positive controls, so a failure cannot come from
the copying itself. The times in `neg.tsv` include waiting for the lock while the replay ran.

| case | corruption | unmodified | corrupted |
|---|---|---|---|
| A-table | Theorem A chain of class ⟨3,1,2,0,0⟩: `(1,false)` → `(1,true)` | accepted | **rejected**: `decide` proved `(tableA.all fun p => checkA 3 3 …) = true` false |
| A-complete | entry of class ⟨3,1,2,0,0⟩ deleted from `tableA` | accepted | **rejected**: `classListA_complete` false |
| Step1-moves | `Step1.P00.t2`: backbite target `.bb true 2` → `.bb true 3` | accepted | **rejected**: `checkM Mode.none 0 [] (pureW 2 [(0,false),(1,true)]) t2 = true` false |
| Step2D-chain | `Step2D.P00.c0`: a chain arrangement with items 1 and 5 swapped | accepted | **rejected**: `checkM Mode.dirac 1 [] x0 c0 = true` false |
| Step1-cover | `certList` entry `(2,[(0,true),(1,false)])` replaced by a duplicate of entry 1, `valid` adjusted | accepted | **rejected**: `cover` false |
| Step3D-cover | last `t = 4` entry replaced by a duplicate of entry 29, `valid` adjusted | accepted | **rejected** by the kernel (`application type mismatch … Eq.refl true`) |

My first Step2D corruption flipped the orientation flag of item 1 in an arrangement, and the
kernel accepted it. This run is still in `neg.tsv` (file lines 8 and 9). The replacement run is appended after a
second header (lines 15 and 16).
`Diag2D.lean` shows the reason. That chain lies in a child world (split child 3, named at items 0
and 5) whose six items are all points, so `kinds` is all `false`. A point reversed is the same
point: `consec` of both arrangements is identical, and both are valid with the same junction
distance. So the corruption changed nothing, and accepting it was correct. The replacement swaps
items 1 and 5. `Diag2D.lean` confirms that this arrangement is invalid (`validArr = false`) and
that the uncorrupted certificate fails at level 0. The kernel rejects it.

## 6. Hygiene

* `lake env lean Kazazi/AuditL3.lean` (`auditl3.out`, 1.5 s): every listed theorem depends only on
  `[propext, Classical.choice, Quot.sound]`. `classListA_complete` depends on `[propext]` only.
  The module count gives `KLCerts.*: 0, KLCertsOre.*: 0`, `KL.Classes: false`, `KL.ClassesOre: false`
  and `L3Cert.*: 46`.
* `Lean.ofReduceBool` does not occur in the audit output, which lists the axioms of every final and
  intermediate theorem and of all five `step`s. `grep` finds no `native_decide`, `ofReduceBool`,
  `implemented_by`, `extern`, `unsafe`, `sorry`, `admit`, `axiom` or `debug.skipKernelTC` in
  `Kazazi/L3`, `Kazazi/L3Cert` or `AuditL3.lean`.
* `python3 -I scripts/lean_forbidden.py lean` printed nothing and exited 0.
* The options used are `maxRecDepth 100000` and `synthInstance.maxHeartbeats/maxSize` on the
  `Index`/`ClassesA` decides, and `linter.unusedSectionVars false`. None of them weakens checking.

## 7. The paper

The claims about the formalization are in the abstract, §1, §8 item 7, §9 "The second proof",
§10 (opening paragraph and the end of "How Theorem C is checked") and the limitations. I checked
each one against the code.

* Abstract: "Both proofs are formalized in Lean 4." **Correct.**
* §1: "Theorems A and C and Corollary B are also formalized in Lean, which gives a third Lean proof of
  Conjecture 7.8 and a second Lean proof of Theorem 1.2." **Correct.**
* §9: `edgeDist` described as "the number of undirected edges of P that are not edges of Q". The
  description of `thmA` (no degree condition, `r ≤ 3`, distance ≤ 3) is right. "Its proof is the
  reduction … together with the 88 chains … accepted by kernel evaluation" is right. The description
  of `M_k` (chain leaves, move leaves, naming, Dirac or Ore split, soundness proved once) is right.
  "The pure cover is proved in Lean, not computed" is right (`decomp`, `cover`). "Their images under
  the symmetries … translated by an untrusted script and checked by the kernel" is right. "Part (i)
  … for every graph, with move leaves" is right. "Load none of the certificates of the first proof"
  is right (§2). "Three proofs of Conjecture 7.8 and two of Theorem 1.2" is right, in the sense of
  disjoint certificate sets. The axioms are right. The figure of about 34 minutes is the build time
  in LEAN_STATUS. My `leanchecker` replay took 26 minutes in total (§4).
* §10 and the limitations are accurate. They state that an AI agent wrote the formalization and that
  no human has checked that its definitions match §10.

Minor corrections (findings P1–P3 below).

## Findings

| id | severity | where | finding |
|---|---|---|---|
| N1 | minor (presentation) | `L3/CorB.lean`, LEAN_STATUS, paper §10.3 | `corB_dirac`/`corB_ore` are equivalences between two propositions that are both proved in the same development (`l3_dirac`, `kazazi_conjecture_7_8`). As Lean propositions they are therefore trivially true, and the `iff` by itself says nothing. What makes Corollary B meaningful is how its `←` direction is proved: from Theorem A and the induction, with no Theorem C certificate and no `Pure` (checked at constant level in §2). That is how the paper uses it ("a computer-free proof … is the same as a human proof of (L3)"). LEAN_STATUS should say this explicitly, for example "the proof of `corB_*` uses no `L3Cert` module (constant-level check)". The docstring of `CorB.lean`, "No certificate is used in this file", is literally true, but the proof depends on the 88-chain certificate `tableA` through `thmA`. |
| N2 | nit | `L3/Defs.lean`, `edgeDist` | `edgeDist` is defined on all lists and is asymmetric there. The paper notes symmetry for Hamiltonian paths. No Lean statement relies on symmetry (`Lk` is over ordered pairs), so nothing is wrong. A one-line lemma `edgeDist_comm` for Hamiltonian paths, or a sentence in the docstring, would pre-empt the question. |
| N3 | nit | LEAN_STATUS, paper §9 | "three proofs … with no certificate in common" is accurate, but the three share the human-part Lean infrastructure (`Reduction`, `Exits`, `Lemma1`, `KL.Reduce`, `Calc.Split`, `Ore.Calc`). A bug there would affect all three. This is worth one clause. |
| P1 | nit | paper §10.2, "Pieces and classes" | "Lean checks that the list is complete, in the theorem `classList_complete`." The third proof does not import that theorem. It uses its own copy, `classListA_complete` (`L3/ClassesA.lean`). Name both, or name `classListA_complete` here. |
| P2 | nit | paper §10.4, "Pure worlds" | The paper's pure world has the junctions of `X'` as facts `E`, and exactly `k + 1` blocks. The Lean world `pureW t π` has no facts (the junctions of `X'` are "known" through `known W`), and Lean covers every `t ≤ k + 2`. These are equivalent for the argument, and §9 describes the Lean version correctly. A reader comparing §10.4 with `Pure.lean` may still stumble. |
| P3 | nit (pre-existing) | paper §9, code block | The listing shows `theorem kazazi_conjecture_7_8 (V : Type*) … :` with binders. The Lean theorem states `∀ (V : Type u) …` after the colon. Same meaning. This predates this formalization. |
| L1 | nit | LEAN_STATUS | "≈ 1200 lines of hand-written Lean in 8 files": the 7 hand-written `L3/*.lean` files have 1192 lines, and with `AuditL3.lean` the 8 files have 1262. `translate_l3.py` has 592 lines, not 591. The other counts check out: 661 theorems, 651 `decide +kernel`, 12.35 MB in 47 generated files, and 5/29/29/221/221 representatives. |
| T1 | informational | my negative control | My first Step2D corruption was a semantic no-op (a point item reversed), and the kernel rightly accepted it. It is kept in `neg.tsv` and explained in §5. It is not a defect of the formalization. |

## Files in this directory

* `REVIEW.md`: this report.
* `StmtCheck.lean`, `stmtcheck.out`: `rfl` and syntactic comparison of the final statements; `#print`
  of the definitions.
* `DepCheck.lean`, `depcheck.out`: environment modules and constant-level module dependencies.
* `imports_closure.py`, `imports.out`: source-level transitive import closure.
* `replay.py`, `replay.tsv`: kernel replay.
* `neg.py`, `neg.tsv`: negative controls (copies deleted after the run).
* `Diag2D.lean`: diagnosis of the no-op corruption (diagnostic `#eval` only).
* `auditl3.out`: output of `lake env lean Kazazi/AuditL3.lean`.
