# Referee audit of the claimed proof of Conjecture 7.8 (Kazazi, arXiv:2610.05068)

Audited object: `agentA/REPORT.md` §1–§6 and `agentA/certs/` (84 files).
Checksums of what was audited are in `logs/inputs.sha256`. `agentA/REPORT.md` was edited by its
author during the audit; I re-read the changed parts (header, last paragraph of §6) and §1–§6 are
unchanged in substance. The certificate files did not change (same checksum before and after).

## Overall verdict

**No gap and no error found. The Theorem (δ(G) ≥ n/2 ⟹ R(G) connected) is established for all n,
conditional on the items listed under "What the verdict rests on".**

| step | subject | verdict |
|---|---|---|
| 1 | §1–§4 by hand (Lemmas 1–3, exits, mirror, Remark, Prop. 4, use of the Key Lemma, induction) | **CORRECT** (four small steps are left implicit, listed below; none is a gap) |
| 1 | §6 soundness of moves and splits, by hand | **CORRECT** |
| 2 | Prop. 4 and Key Lemma tested literally, all graphs with δ ≥ n/2, n = 5..9, exhaustive | **PASS**, 0 failures |
| 3 | §5 reduction: classes, shapes, worlds re-derived independently | **CORRECT** (84 classes, 3304 worlds, identical to the author's) |
| 4 | certificates checked with my own checker | **CORRECT** (all 88 968 nodes accepted, all 3304 of my worlds certified) |

### What the verdict rests on

1. My hand reading of §1–§4 and of the soundness statements of §6 (below).
2. My own code, about 600 lines, none of it taken from the author: `worlds.py` (reduction),
   `checker.py` (calculus), `convert_certs.py` (format conversion).
3. The reduction of §5 is correct "by construction" and is tested, not formally proved: every
   combinatorial type of configuration with n ≤ 16 is mapped to a world of which it is a model
   (`step3_coverage_complete.py`), and so are all 3 202 972 concrete configurations on Dirac graphs
   with n ≤ 7. The construction treats a run of length ≥ 1 uniformly, so nothing changes for larger n.
4. Nothing here is machine-formalised (no proof assistant).

### Not audited

* The Ore-condition variant (§9.2, `certs_ore/`), Conjecture (O) (§9.1) and the refutation attempts (§9.4).
* Novelty: I did not search the literature for an existing proof.
* Editorial: line 387 of `agentA/REPORT.md` still has unfilled placeholders (`O10_CHUNKS`, `O10_GRAPHS`, `O10_WITH`).

---

## STEP 1 — the human proof, line by line

### Lemma 1 — CORRECT
Assume (α), (β) fail. Every neighbour of c is some y_{i+1} with 1 ≤ i ≤ n−1, because y_1 is not a
neighbour (this also covers c = y_1). So |I| = d(c), and likewise |I′| = d(c′). Both are subsets of
[1, n−1] and d(c)+d(c′) ≥ n, so they meet. c = c′ is allowed.

### Lemma 2 — CORRECT
Checked every index condition of the backbites used:
* r = 1 is impossible (the last vertex would be t_n), so r ≥ 2, and j ≥ 2.
* k = 0, j < r: target y_{j+1} has index j+1 ≥ 3. Result starts with y_j = t_1.
* k ≥ 1, j = r: target t_k has index k ≤ n−2 because r ≥ 2. Result (t_1..t_k, y_r, .., y_1) has prefix k+1.
* k ≥ 1, 2 ≤ j < r: target y_{j−1} has index k+j−1 ≤ n−2. The new path still has prefix exactly k
  and ends in t_{k+1}, so the previous case applies to it.

### Exits (§2) — CORRECT
* **E_c(P) is a Hamiltonian path of F.** For c < m the new consecutive pairs are (p_c, p_m) = (p_c, u)
  (only if c ≥ 1, required) and (p_{c+1}, p_{m+1}) = (p_{c+1}, v) (required). All other pairs are pairs
  of P other than (u,v), hence edges of F. Same for c > m. c = m±1 would need u ~ v.
* **Lemma 3.** Lemma 1 with (y_i) = (p_i), c := v, c′ := u. (α) gives c = 0 (and m ≥ 2), (β) gives
  c = n, (γ) gives c = i, where i ≠ m since v ≁ v; for i < m and i > m the two conditions are
  exactly those of the definition.
* **Mirror principle.** With p̄_i = p_{n+1−i}, ū = v, v̄ = u: m̄ = n−m, the conditions for c in P are
  literally those for n−c in P̄, and E_{n−c}(P̄) is the reversal of E_c(P). Verified by substitution
  and by computer (0 mismatches, Step 2).
* **Remark.** A backbite at p_1 with target p_k deletes (p_{k−1}, p_k); this is e iff k = m+1, which
  needs m ≥ 2 and p_1 ~ v (in F, since p_1 ≠ u). The result is E_0(P). Symmetric at p_n (target u,
  m ≤ n−2, result E_n(P)). Conversely E_0 exists ⟹ v ~ p_1 ⟹ p_1 ≠ u ⟹ m+1 ≥ 3. Correct.

### Key Lemma: statement versus use (§3) — CORRECT
Steps the text leaves implicit; each is immediate:
1. In (K1) the backbite P → P′ is a backbite of J. Its added edge is not an edge of P, and e is an
   edge of P, so the added edge is not e and p_1 ~ p_j holds **in F**, as the Key Lemma requires.
2. The backbite keeps e iff the deleted edge (p_{j−1}, p_j) ≠ (p_m, p_{m+1}), i.e. iff j ≠ m+1.
3. Exits(P′) is defined through the canonical orientation, so it is a well-defined set whatever
   orientation P′ is written in (§5 "Orientation of P′" handles j > m+1: m′ = j−1−m, roles exchanged;
   checked by computer).
4. A backbite at p_n is a backbite at the first vertex of P̄ for the pair (ū, v̄) = (v, u). The Key
   Lemma is stated for an arbitrary ordered non-adjacent pair, so it applies to (v, u), and by the
   mirror principle the exit sets are the same sets of paths.

(K2): m ≥ 2 → j = 2 is allowed (p_1 ~ p_2 in F because (p_1,p_2) ≠ (u,v); 2 ≠ m+1), P′ = P.
m = 1 → m̄ = n−1 ≥ 2 because n ≥ 3, and (p̄_1, p̄_2) = (p_n, p_{n−1}) ≠ e. Correct.

### Proposition 4 — CORRECT
* Both paths of F: the added edge lies in P_{i+1} ⊆ F, so it is a backbite of F.
* Exactly one uses e: backbites are invertible, so P → Q\* is a backbite of J; by (F3) it deletes e;
  by the Remark Q\* ∈ {E_0(P), E_n(P)}; (K2) gives the claim. This covers the backbite of J that
  **adds** e (read backwards).
* Both use e: (K1), see points 1–4 above.
* S_0 = {Q}, S_t = {Q′}, all S_i non-empty by Lemma 3; the chain x_0 ≈ x_1 ≈ … closes the proof.

### Theorem — CORRECT
Induction on the number of non-edges; base Lemma 2; δ(G+uv) ≥ n/2; Proposition 4 with F = G. n ≤ 2 is trivial.

### §6 soundness, by hand — CORRECT
* (bb): the target item has item index ≥ 3, hence vertex index ≥ 3; the edge is known; it is a backbite.
* (rot): (F2). "Known adjacent" = E ∪ consecutive points of X, X′; these are edges in every model.
* Splits: Lemma 1 holds for any ordering and any two vertices. The cases "single vertex / end split
  off / pair inside a segment with L, R empty or not" are exhaustive. Adding c ≁ y_1, c′ ≁ y_n in the
  (γ) children is legitimate, because the distinction can be read as (α) or (β) or (¬α ∧ ¬β ∧ γ).

---

## STEP 2 — independent computational test

`step2_test.c`, written from the definitions. For every graph F from `geng -d⌈n/2⌉ n` and every
**ordered** non-adjacent pair (u,v), with J = F+uv: components of R(F) and R(J) by union–find over
all Hamiltonian paths, then

* (a) Proposition 4 literally;
* (b) Key Lemma literally: all P ∈ 𝒫_e, all j ∈ [2,n], j ≠ m+1, p_1 ~ p_j in F, all pairs (exit of P, exit of P′);
* every exit is a Hamiltonian path of F (edge by edge); Lemma 3; mirror principle; the §5 orientation
  claim for P′; the Remark; P′ ∈ 𝒫_e.

| n | graphs | ordered non-edges | paths P | (P, j) | exit pairs checked | failures |
|---|---|---|---|---|---|---|
| 5 | 3 | 6 | 96 | 256 | 2 304 | 0 |
| 6 | 19 | 138 | 5 054 | 15 722 | 130 440 | 0 |
| 7 | 29 | 252 | 53 824 | 217 342 | 3 070 228 | 0 |
| 8 | 424 | 6 820 | 4 460 740 | 19 709 990 | 266 599 170 | 0 |
| 9 | 1 165 | 21 776 | 106 339 188 | 562 766 242 | 11 420 604 722 | 0 |

All exhaustive, including n = 9 (two halves, 307 s and 347 s). R(F) is connected for every one of
these graphs.

**Caveat.** Because R(F) is connected for every Dirac graph with n ≤ 9, Proposition 4 and the Key
Lemma hold trivially there. So (a) and (b) confirm the conjecture for n ≤ 9 and the definitional
claims of §2–§5; they are not evidence for the Key Lemma beyond that. No test on small graphs can be.

**Negative control** (the tester can fail): without the degree condition it reports failures.
On F?zew and GCRUVK the Key Lemma fails for 68 and 216 configurations, the same numbers as the
author's T7. Among all connected graphs, 4 (n = 6) and 43 (n = 7) violate Proposition 4.

---

## STEP 3 — audit of §5

**Classes, re-derived.** Marked internal boundaries: m, j−1, c_1, c_2\*, so 3 ≤ k ≤ 5. The map
c_2 ↦ c_2\* (t < cw ↦ cw−t, cw ↦ 0, t > cw ↦ t) is a bijection of [0,k] sending e′ to e. Counting:
* k = 3: (e, cw) in 2 orders, c_1 and c_2\* free in [0,3]∖{e}: 2·3·3 = 18;
* k = 4: 6 ordered pairs (e, cw), the third boundary must be c_1 or c_2\*: 4+4−1 = 7; 42;
* k = 5: 12 ordered pairs, the two remaining boundaries are {c_1, c_2\*} in 2 orders: 24.

Total **84**, as claimed. `worlds.py` enumerates the same 84.

**Hypotheses.** Everything used is an adjacency between first/last vertices of pieces: p_1 ~ p_j is
first(K_1) ~ first(K_{cw+1}); the exit conditions of c_1 on P and of c_2 on P′ (including c_2 at the
new junction, which involves p_1 and p_j); u ≁ v; path edges. A hypothesis can never be a loop; the
only contradictory shapes are those forcing u ~ v. Nothing is forgotten.

**Worlds.** My generator gives **3304** worlds (4884 shapes, 1580 contradictory), 13 items at most.

**Coverage of my reduction** (`step3_coverage*.py`): the instance is checked to be a model of its
world, with X = E_{c_1}(P), X′ = E_{c_2}(P′) computed directly from §2.
* all (m, j, c_1, c_2) on a path in K_n − uv, n = 3..16: 138 712 configurations, every one lands in
  a listed world, and all 3304 worlds are hit (two of them only at n = 3, where no Dirac model exists);
* all Dirac graphs n = 5, 6, 7: 2 304 + 130 440 + 3 070 228 configurations, all 84 classes occur.

**Comparison with the author, done only after the above.** `gen_lemmas.classes()` uses the same
conditions as mine. `gen_lemmas.build` adds one more family of true hypotheses to E (consecutive
named vertices of P other than (u,v)); with these added, **all 3304 of my worlds coincide with
certificate roots, hypotheses identical** (`step4_roots.py`).

---

## STEP 4 — certificates

The pickles were read only by `python3 -I convert_certs.py` with a restricted unpickler (no global
except builtin containers) and turned into JSON. `agentA/verify.py` was not read.

`checker.py` treats a certificate as hints only:
* **goal node**: both chains start at X resp. X′, every step is a (bb) or (rot) move valid from
  E ∪ consecutive points, and they end in the same arrangement up to reversal.
* **go node**: Y must be an arrangement and c, c′ points or ends. The checker enumerates the cases
  of Lemma 1 itself, with every fact it can justify, and requires each non-contradictory case to be
  **subsumed** by a listed child (same items and X′, child's E and N contained in what is known).
  Then every model of the node is a model of a listed child.
* children must be earlier nodes, so the derivations are well-founded.

Result (`logs/step4_checker.log`):

| | mine | author's T2 |
|---|---|---|
| roots / split nodes / leaves | 3304 / 2102 / 86 866 | same |
| cases of Lemma 1 enumerated | 88 066 | 88 066 |
| moves checked | 601 436 | 601 436 |
| contradictory cases | 1622 | 1533 |

The last line differs because my enumeration adds more known facts; it is not a disagreement.
The statistics of §6 (2100 / 1014 / 189 / 1 by depth, 22 items, ≤ 15 moves, 1356 / 229 / 517 split
kinds) are reproduced exactly (`logs/cert_stats.log`).

**Is the acceptance vacuous? No.**
* Mutation test (`mutation_test.py`, 40 mutants per kind): deleted child 40/40 rejected, deleted
  chain step 40/40, spurious edge in a child 40/40, perturbed X′ 40/40, perturbed Y 36/40, c ↔ c′
  34/40, deleted edge in a leaf 14/40. I did not inspect the accepted mutants one by one. Acceptance
  is expected whenever the mutated node is still a valid derivation step (an edge the chain never
  uses, a symmetric split); it does not show a hole in the checker, and the semantic test below is
  the direct check of the split enumeration.
* Semantic test (`semantic_test.py`): 3000 random nodes with random concrete models (random graph
  with δ ≥ n/2). For 1081 split nodes, with the certificate's split and with a random split, some
  generated child and some listed child is satisfied by the model; for 1919 leaves all 7629 steps
  are genuine backbites or cycle rotations. No failure.
* Negative control (`semantic_negctl.py`): without the degree condition, 361 of 400 sampled splits
  have no satisfied child.

---

## Files

| file | purpose |
|---|---|
| `step2_test.c` | Step 2 tester (mode 0 Dirac, mode 1 negative control) |
| `worlds.py` | my classes, shapes, worlds |
| `step3_coverage.py`, `step3_coverage_complete.py` | coverage of the reduction |
| `convert_certs.py` | pickles → JSON, restricted unpickler |
| `checker.py`, `step4_roots.py` | calculus checker; root comparison |
| `mutation_test.py`, `semantic_test.py`, `semantic_negctl.py` | tests of the checker |
| `run_all.sh` | reproduces everything (regenerates `certs_json/`, 120 MB, which I deleted) |
| `logs/` | all outputs |

Limits respected: every run under 20 minutes, at most 2 concurrent processes, `ulimit -v 3000000`.
Nothing was posted or pushed.
