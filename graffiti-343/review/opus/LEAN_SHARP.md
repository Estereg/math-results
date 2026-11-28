# Lean: path facts, the exception in Theorem B, and Proposition `prop:sharp`

Files: `lean/Graffiti343/Sharp.lean` (360 lines), `lean/Graffiti343/AuditSharp.lean` (77 lines).
No other file was edited. Toolchain: Lean 4.35.0, Mathlib v4.35.0.

## Summary

Everything requested is proved, for arbitrary path trees (not only `pathGraph`), and also
instantiated for `pathGraph`. Every theorem depends only on `[propext, Classical.choice, Quot.sound]`.
The sources contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`extern` or `opaque` (checked with `grep`).

"`T` is a path" is `∀ v, T.degree v ≤ 2`, as in `TheoremB.lean`. For a tree with `n ≥ 2`, this is
equivalent to `Nonempty (T ≃g pathGraph n)` (`forall_degree_le_two_iff_iso_pathGraph`). `n` is
`Fintype.card V`.

## Hand check of the exact formula

`γt = n/2 + [n % 4 = 2] + [n odd]` (natural-number division):

| n | formula | by hand |
|---|---------|---------|
| 3 | 1 + 0 + 1 = 2 | P3 = a-b-c: {a,b} is a TDS; one vertex cannot dominate itself. γt = 2. |
| 4 | 2 + 0 + 0 = 2 | P4 = a-b-c-d: {b,c}. γt = 2. |
| 5 | 2 + 0 + 1 = 3 | P5 = a-b-c-d-e: the supports b,d are forced. They are not adjacent, and each needs a neighbour in D, so a third vertex is needed; {b,c,d} works. γt = 3. |
| 6 | 3 + 1 + 0 = 4 | P6 = a-…-f: b,e are forced. No vertex is adjacent to both b and e, so b and e need two further, distinct dominators; {b,c,d,e} works. γt = 4. |

`AuditSharp.lean` also derives these four values in Lean from `totalDominationNumber_pathGraph`.

## Proof route

* **γt is an isomorphism invariant** (`totalDominationNumber_congr`). A TDS is mapped along the
  isomorphism and keeps its size, so the two `sInf` sets are equal.
* **Leaf-rooted structure.** Root `T` at a leaf `r`. By `depth_injective` and `exists_child`
  (TheoremB.lean), the depth is a bijection onto `{0, …, n-1}`. A vertex `y ≠ r` with
  `depth y + 1 < n` has a parent and a child, so it has degree 2. The vertex at depth `n-1` has
  degree 1. Hence `deg y = 1 ↔ y = r ∨ depth y = n-1`, and there are exactly two leaves.
* **`c(<D₂>) = 1`.** Every vertex of `D₂` with depth `d ≥ 2` is adjacent, inside `<D₂>`, to its
  parent, which also lies in `D₂`. By induction on depth, every vertex of `D₂` reaches the
  depth-1 vertex, which lies in `D₂` because `n ≥ 3`. So the component type has exactly one
  element (`Nat.card_eq_one_iff_unique`).
* **Lower bounds.** `n ≤ 2γt` is `card_le_twice_totalDominationNumber` applied directly. Its
  hypotheses are "no isolated vertex", from `degree_pos`, and max degree 2. `n + 2 ≤ 2γt` for
  `n ≡ 2 (mod 4)` is `exceptional_path_lower k`, moved along `T ≃g pathGraph n` with
  `totalDominationNumber_congr`.
* **Upper bounds** are `two_mul_totalDominationNumber_le_path` and
  `two_mul_totalDominationNumber_le_of_path` (TheoremB.lean). For odd `n`, parity closes the gap.
* **`A(T̄)`** comes from `annihilationNumber_compl_tree` with 2 leaves. For odd `n`, the extra 1 is
  present iff `(n-1)/2 ≤ 2`, iff `n ≤ 5`.
* **(d)** If `n` is even, `A(T̄) = n/2`. `theorem_B_of_not_exceptional` gives `2γt ≤ n + c₂`, and
  `natCeil_half` gives `⌈c₂/2⌉ = (c₂+1)/2`. The equivalence then follows by `omega`.

## Exact statements (output of `#check`)

```
@IsTotalDominating.map_iso : ∀ {V : Type u_1} {W : Type u_2} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
  {D : Finset V}, IsTotalDominating G D → IsTotalDominating H (Finset.map e.toEmbedding D)
@totalDominationNumber_congr : ∀ {V : Type u_1} {W : Type u_2} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H),
  totalDominationNumber G = totalDominationNumber H
@degree_eq_two_of_interior : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj] (hT : T.IsTree) {r : V},
  T.degree r = 1 → (∀ (v : V), T.degree v ≤ 2) → ∀ {y : V}, y ≠ r → depth hT r y + 1 < Fintype.card V → T.degree y = 2
@degree_eq_one_of_depth_last : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj] (hT : T.IsTree) {r : V},
  T.degree r = 1 → (∀ (v : V), T.degree v ≤ 2) → ∀ {z : V}, depth hT r z + 1 = Fintype.card V → T.degree z = 1
@degree_eq_one_iff_depth : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj] (hT : T.IsTree) {r : V},
  T.degree r = 1 → (∀ (v : V), T.degree v ≤ 2) → ∀ (y : V), T.degree y = 1 ↔ y = r ∨ depth hT r y + 1 = Fintype.card V
@numCompDegTwo_eq_one_of_leafRoot : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj],
  T.IsTree → ∀ {r : V}, T.degree r = 1 → (∀ (v : V), T.degree v ≤ 2) → 2 < Fintype.card V → numCompDegTwo T = 1
@card_leaves_of_leafRoot : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    ∀ {r : V}, T.degree r = 1 → (∀ (v : V), T.degree v ≤ 2) → 1 < Fintype.card V → {v | T.degree v = 1}.card = 2
@numCompDegTwo_eq_one_of_path : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj], T.IsTree → 2 < Fintype.card V → (∀ (v : V), T.degree v ≤ 2) → numCompDegTwo T = 1
@card_leaves_of_path : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj],
  T.IsTree → 2 < Fintype.card V → (∀ (v : V), T.degree v ≤ 2) → {v | T.degree v = 1}.card = 2
@card_le_two_mul_totalDominationNumber_of_path : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj],
  T.IsTree → 2 < Fintype.card V → (∀ (v : V), T.degree v ≤ 2) → Fintype.card V ≤ 2 * totalDominationNumber T
@add_two_le_two_mul_totalDominationNumber_of_path : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V]
  {T : SimpleGraph V} [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    2 < Fintype.card V →
      (∀ (v : V), T.degree v ≤ 2) → Fintype.card V % 4 = 2 → Fintype.card V + 2 ≤ 2 * totalDominationNumber T
@two_mul_totalDominationNumber_of_path : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    2 < Fintype.card V →
      (∀ (v : V), T.degree v ≤ 2) →
        2 * totalDominationNumber T =
          (Fintype.card V + if Fintype.card V % 2 = 1 then 1 else 0) + if Fintype.card V % 4 = 2 then 2 else 0
@totalDominationNumber_of_path : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    2 < Fintype.card V →
      (∀ (v : V), T.degree v ≤ 2) →
        totalDominationNumber T =
          (Fintype.card V / 2 + if Fintype.card V % 4 = 2 then 1 else 0) + if Fintype.card V % 2 = 1 then 1 else 0
@two_mul_totalDominationNumber_of_path_of_odd_or_two : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V]
  {T : SimpleGraph V} [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    2 < Fintype.card V →
      (∀ (v : V), T.degree v ≤ 2) →
        Fintype.card V % 2 = 1 ∨ Fintype.card V % 4 = 2 →
          2 * totalDominationNumber T = Fintype.card V + 1 + if Fintype.card V % 4 = 2 then 1 else 0
@two_mul_totalDominationNumber_of_path_of_zero : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    2 < Fintype.card V →
      (∀ (v : V), T.degree v ≤ 2) → Fintype.card V % 4 = 0 → 2 * totalDominationNumber T = Fintype.card V
@annihilationNumber_compl_of_path : ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    2 < Fintype.card V →
      (∀ (v : V), T.degree v ≤ 2) →
        annihilationNumber Tᶜ = Fintype.card V / 2 + if Fintype.card V % 2 = 1 ∧ Fintype.card V ≤ 5 then 1 else 0
@two_mul_totalDominationNumber_of_exceptional : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    2 < Fintype.card V →
      (∀ (v : V), T.degree v ≤ 2) →
        Fintype.card V % 4 = 2 → 2 * totalDominationNumber T = Fintype.card V + numCompDegTwo T + 1
@theorem_B_eq_of_exceptional : ∀ {V : Type u_1} [inst : Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    2 < Fintype.card V →
      (∀ (v : V), T.degree v ≤ 2) →
        Fintype.card V % 4 = 2 →
          epsilon T = 1 ∧ 2 * totalDominationNumber T = Fintype.card V + numCompDegTwo T + epsilon T
@sharp_a : ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    (∀ (v : V), T.degree v ≤ 2) →
      ∀ {k : ℕ},
        1 ≤ k →
          Fintype.card V = 4 * k + 2 →
            totalDominationNumber T = 2 * k + 2 ∧
              annihilationNumber Tᶜ + ⌈↑(numCompDegTwo T) / 2⌉₊ = 2 * k + 2 ∧
                2 * totalDominationNumber T = Fintype.card V + numCompDegTwo T + 1
@sharp_b : ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    (∀ (v : V), T.degree v ≤ 2) →
      ∀ {m : ℕ},
        3 ≤ m →
          Fintype.card V = 2 * m + 1 →
            totalDominationNumber T = m + 1 ∧ annihilationNumber Tᶜ + ⌈↑(numCompDegTwo T) / 2⌉₊ = m + 1
@sharp_c : ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    (∀ (v : V), T.degree v ≤ 2) →
      Fintype.card V = 6 →
        totalDominationNumber T = 4 ∧
          annihilationNumber Tᶜ + ⌊↑(numCompDegTwo T) / 2⌋₊ = 3 ∧
            annihilationNumber Tᶜ + ⌊↑(numCompDegTwo T) / 2⌋₊ < totalDominationNumber T
@sharp_d' : ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    2 < Fintype.card V →
      Fintype.card V % 2 = 0 →
        ¬(Fintype.card V % 4 = 2 ∧ ∀ (v : V), T.degree v ≤ 2) →
          (totalDominationNumber T = annihilationNumber Tᶜ + ⌈↑(numCompDegTwo T) / 2⌉₊ ↔
            2 * totalDominationNumber T = Fintype.card V + numCompDegTwo T)
@sharp_d : ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] {T : SimpleGraph V}
  [inst_2 : DecidableRel T.Adj],
  T.IsTree →
    2 < Fintype.card V →
      Fintype.card V % 2 = 0 →
        ¬(Fintype.card V % 4 = 2 ∧ ∀ (v : V), T.degree v ≤ 2) →
          (degTwo T).Nonempty →
            (totalDominationNumber T = annihilationNumber Tᶜ + ⌈↑(numCompDegTwo T) / 2⌉₊ ↔
              2 * totalDominationNumber T = Fintype.card V + numCompDegTwo T)
@sharp_a_pathGraph : ∀ {k : ℕ},
  1 ≤ k →
    totalDominationNumber (pathGraph (4 * k + 2)) = 2 * k + 2 ∧
      annihilationNumber (pathGraph (4 * k + 2))ᶜ + ⌈↑(numCompDegTwo (pathGraph (4 * k + 2))) / 2⌉₊ = 2 * k + 2 ∧
        2 * totalDominationNumber (pathGraph (4 * k + 2)) = 4 * k + 2 + numCompDegTwo (pathGraph (4 * k + 2)) + 1
@sharp_b_pathGraph : ∀ {m : ℕ},
  3 ≤ m →
    totalDominationNumber (pathGraph (2 * m + 1)) = m + 1 ∧
      annihilationNumber (pathGraph (2 * m + 1))ᶜ + ⌈↑(numCompDegTwo (pathGraph (2 * m + 1))) / 2⌉₊ = m + 1
sharp_c_pathGraph : totalDominationNumber (pathGraph 6) = 4 ∧
  annihilationNumber (pathGraph 6)ᶜ + ⌊↑(numCompDegTwo (pathGraph 6)) / 2⌋₊ = 3 ∧
    annihilationNumber (pathGraph 6)ᶜ + ⌊↑(numCompDegTwo (pathGraph 6)) / 2⌋₊ < totalDominationNumber (pathGraph 6)
@totalDominationNumber_pathGraph : ∀ {n : ℕ},
  2 < n → totalDominationNumber (pathGraph n) = (n / 2 + if n % 4 = 2 then 1 else 0) + if n % 2 = 1 then 1 else 0
@numCompDegTwo_pathGraph : ∀ {n : ℕ}, 2 < n → numCompDegTwo (pathGraph n) = 1
```

The `{v | T.degree v = 1}.card` that `#check` prints is `(univ.filter fun v => T.degree v = 1).card`.
`⌈↑(numCompDegTwo T) / 2⌉₊` and `⌊…⌋₊` are `Nat.ceil` and `Nat.floor` over `ℚ`, the same form as
`graffiti_343`.

### Correspondence with the task

| Item | Theorem(s) |
|------|-----------|
| 1. path ⇒ c₂ = 1 | `numCompDegTwo_eq_one_of_path` (also `numCompDegTwo_pathGraph`) |
| 1. exact γt | `totalDominationNumber_of_path`, `two_mul_totalDominationNumber_of_path`, `two_mul_totalDominationNumber_of_path_of_odd_or_two` (2γt = n+1+[n≡2] for n odd or n≡2), `two_mul_totalDominationNumber_of_path_of_zero` (2γt = n for n≡0), `totalDominationNumber_pathGraph` |
| 1. lower bounds transferred | `card_le_two_mul_totalDominationNumber_of_path`, `add_two_le_two_mul_totalDominationNumber_of_path`; `totalDominationNumber_congr` |
| 2. necessity of the exception | `two_mul_totalDominationNumber_of_exceptional` (2γt = n + c₂ + 1), `theorem_B_eq_of_exceptional` (ε = 1 and equality in Theorem B) |
| 3(a) | `sharp_a` (any path tree with n = 4k+2, k ≥ 1), `sharp_a_pathGraph` |
| 3(b) | `sharp_b` (any path tree with n = 2m+1, m ≥ 3), `sharp_b_pathGraph` |
| 3(c) | `sharp_c` (any path tree with n = 6), `sharp_c_pathGraph` |
| 3(d) | `sharp_d` (paper form, with `(degTwo T).Nonempty`), `sharp_d'` (same without it) |

## Notes for the referee

* **(d) does not need `D₂ ≠ ∅`.** `sharp_d'` proves the equivalence without it. `sharp_d` keeps the
  paper's hypothesis, which is unused (named `_hD2`). This is consistent with the paper's remark
  about `K_{1,3}` at `n = 4`: there, `2γt = 4 = n + c₂` with `c₂ = 0`, and `γt = 2 = A(T̄) + 0`. So
  both sides of the equivalence hold. The hypothesis matters only for the conjecture's scope, not
  for (d).
* **"T ≠ P_{4k+2}" in (d)** is encoded as `¬ (n % 4 = 2 ∧ ∀ v, T.degree v ≤ 2)`, which is
  `epsilon T = 0`. Under `n ≥ 3` and `n` even, this is exactly "not a path on `4k+2` vertices,
  `k ≥ 1`".
* **(a) also needs `k ≥ 1`.** That hypothesis is required, since it gives `n ≥ 3`. `P_2` is not
  covered, and `annihilationNumber_compl_tree` needs `n > 2`.
* **New fact:** `annihilationNumber_compl_of_path` shows that `A(P̄ₙ) = ⌊n/2⌋ + [n ∈ {3,5}]`. This
  agrees with the `#eval` values `A(P̄₅) = 3` and `A(P̄₆) = 3` in `Audit.lean`.
* **Nothing was left unfinished.**

## Build output

Command (serialized, memory-capped):

```
cd lean && flock /tmp/mr-lake.lock systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0 lake build Graffiti343.Sharp
```

Output. The first build compiled `Sharp.lean` from scratch with no errors. The run below is the
final rebuild, filtered with `grep -v "module system"`. The filtered lines are pre-existing
warnings about imported files that are not modules.

```
⚠ [1231/1332] Replayed Graffiti343.Defs
⚠ [1329/1332] Replayed Graffiti343.PathLower
⚠ [1330/1332] Replayed Graffiti343.Main
Build completed successfully (1332 jobs).
```

The first compile of the final source printed `✔ [1332/1332] Built Graffiti343.Sharp (1.0s)` and
had no warnings in `Sharp.lean`. An earlier revision raised deprecation warnings for
`if_pos`/`if_neg`; they were replaced by `ite_eq_left`/`ite_eq_right`.

## Axiom audit

Command:

```
cd lean && flock /tmp/mr-lake.lock systemd-run --user --scope -q -p MemoryMax=7G -p MemorySwapMax=0 lake env lean Graffiti343/AuditSharp.lean
```

The command exited with status 0, with no errors or warnings. The sanity `example`s for γt(P3..P6) = 2, 2, 3, 4 and
c₂(P3) = 1 compile. `#print axioms` output (28 theorems, all of them in `Sharp.lean`):

```
'Graffiti343.IsTotalDominating.map_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.totalDominationNumber_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.degree_eq_two_of_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.degree_eq_one_of_depth_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.degree_eq_one_iff_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.numCompDegTwo_eq_one_of_leafRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.card_leaves_of_leafRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.numCompDegTwo_eq_one_of_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.card_leaves_of_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.card_le_two_mul_totalDominationNumber_of_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.add_two_le_two_mul_totalDominationNumber_of_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Graffiti343.two_mul_totalDominationNumber_of_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.totalDominationNumber_of_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.two_mul_totalDominationNumber_of_path_of_odd_or_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Graffiti343.two_mul_totalDominationNumber_of_path_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.annihilationNumber_compl_of_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.two_mul_totalDominationNumber_of_exceptional' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.theorem_B_eq_of_exceptional' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.sharp_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.sharp_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.sharp_c' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.sharp_d'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.sharp_d' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.sharp_a_pathGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.sharp_b_pathGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.sharp_c_pathGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.totalDominationNumber_pathGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'Graffiti343.numCompDegTwo_pathGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
```

SHA-256: `2af3d3996dce2416a7f129e161fa7c30d53aed4c9214dde67f2365e80aa98bd1` Sharp.lean, `93e8c8b6b6f50dc9648eeea58d446c533ffbc007dcdfd4b96f35db5d294dc4c5` AuditSharp.lean.
