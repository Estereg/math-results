# Kazazi's Conjecture 7.8: backbite connectivity at minimum degree n/2

**Claim.** If G is a simple graph on n vertices with minimum degree at least n/2, then the backbite
reconfiguration graph R(G) of its Hamiltonian paths is connected. This is Conjecture 7.8 of
A. Kazazi, *Connectivity of the reconfiguration graph of Hamiltonian paths*, arXiv:2610.05068v1
(Oct 2026). Kazazi proved it for δ ≥ ⌈(2n−1)/3⌉ and gave disconnected examples at δ = ⌊n/2⌋−3.

**Status: proved and machine-checked in Lean 4 + Mathlib** (`lean/Kazazi/`, theorem
`Kazazi.kazazi_conjecture_7_8`). The proof depends only on `propext`, `Classical.choice` and
`Quot.sound`. The 3304 certificates are checked by Lean's kernel, with `decide +kernel`, against a
checker whose soundness is proved in Lean. See [`LEAN_STATUS.md`](LEAN_STATUS.md).

An independent AI referee compared the Lean statement with the paper, symbol by symbol, in
[`review-lean/REVIEW.md`](review-lean/REVIEW.md). It wrote its own statement from the paper and derived
it in Lean from ours. It concluded that the formal statement is exactly Conjecture 7.8, with paths
identified with their reversals as in the paper.

The Ore-type strengthening below is also proved in Lean (`Kazazi.kazazi_ore`, from the Ore
certificates alone), and it was reviewed independently in [`review-lean-ore/`](review-lean-ore/REVIEW.md).

**Not checked by a human.** All review was done by AI systems.

The same certificates in Ore mode prove the stronger statement: if d(x) + d(y) ≥ n for all distinct
non-adjacent x, y, then R(G) is connected (`proof/certs_ore/`, PROOF.md §9.2). It is also proved in Lean.

## Proof in one paragraph

Induction on the number of non-edges, starting from K_n (where R is connected). The step is
Proposition 4: if δ(F) ≥ n/2, uv is a non-edge and J = F + uv, then two Hamiltonian paths of F that
are connected in R(J) are already connected in R(F). The key is a crossing lemma that holds for
*every* pair of vertices c, c' and every ordering of the vertex set (not only the two ends of a path),
which uses the degree of every vertex; this is why a Bondy–Chvátal-type closure argument, which only
uses two vertices, is false in general. Proposition 4 reduces to a *Key Lemma* about paths through the
new edge, which is split into 84 classes and 3304 finite "worlds". Each world has a derivation
certificate (case analysis of depth ≤ 3 with backbites, cycle rotations and the crossing lemma).

## A second, smaller proof via (L3) (not formalized)

[`research-k3/`](research-k3/REPORT.md) reduces the Key Lemma, in any graph, to (L3): two Hamiltonian
paths that differ in at most 3 edges are connected by backbites (Theorem A, a finite table of 88
chains that a person can check). So Conjecture 7.8 is equivalent to (L3) for Dirac graphs, and the
Ore form to (L3) for Ore graphs (Corollary B). It then proves (L1) ⇒ (L2) ⇒ (L3) for Dirac and Ore
graphs with a certificate of 1079 root worlds and 69 crossing-lemma splits, against 3304 roots and
2102 splits in the original (Theorem C, computer-assisted). An AI agent found these results, and a
second, independent AI agent verified them in [`research-k3/review/REVIEW.md`](research-k3/review/REVIEW.md).
No human has checked them. Theorem C is checked by two Python checkers and is **not** formalized in Lean.
The paper presents this in Section 10 and Appendix A, and lists the 11 block patterns that still stand
between this and a computer-free proof.

## Contents

| path | what |
|---|---|
| [`proof/PROOF.md`](proof/PROOF.md) | the full argument (sections 1–6), verification table (7), caveats (8), side findings (9) |
| `proof/certs/` | the 3304 derivation certificates (gzip pickles; **untrusted format**, see below) |
| `proof/verify.py` | the author's certificate verifier, run inside `proof/`: `python3 verify.py --roots` and `python3 verify.py --roots --ore` (~20 s each; restricted unpickler, rejects circular certificates) |
| `proof/certs_ore/`, `prove_all_ore.py`, `ore_mode.py`, `ore_tests.py`, `directed_test.py`, `gen.py`, `oreprop.c` | Ore-type version (PROOF.md §9.2) |
| `proof/prover2.py`, `gen_lemmas.py`, `prove_all.py` | search that produced the certificates (~25 min) |
| `proof/exhaustive_small.py`, `coverage_*.py`, `negative_control.py` | end-to-end tests of the reduction |
| `referee/REPORT.md` | independent referee audit: hand check of §1–§4, independent exhaustive tests n ≤ 9, independent re-derivation of the 84 classes / 3304 worlds, independent checker accepting all certificates |
| `referee/*.py`, `step2_test.c` | the referee's own code (written without reading the author's) |
| `review2/REVIEW.md` | second independent review: rigorous proof of the §5 reduction (Lemmas R1–R4), soundness of the calculus, Ore checker, sharpness data, prior-art search |
| `review2/reduction_check.py` | checks R4 from the definitions only: all 192 712 abstract configurations with n ≤ 17 are covered by certified root worlds (~10 s) |
| `review2/checker_ore.py` | the first referee's checker with the Ore split rule; accepts all of `certs_ore/` and rejects `certs/` |
| [`paper/kazazi-backbite.pdf`](paper/kazazi-backbite.pdf) | paper (LaTeX source alongside) |
| [`research-k3/`](research-k3/REPORT.md) | second proof via (L3): Theorem A table `tables/KL_piece_chains.txt`, Theorem C certificates `out_pure_L*.pkl`, checkers, replays; independent review in `review/` (not in Lean) |
| [`../lean/Kazazi/`](../lean/Kazazi/) | Lean 4 proof of Conjecture 7.8. Main theorem `Kazazi.kazazi_conjecture_7_8` in `Theorem.lean`; audit in `Audit.lean`; the 84 generated certificate modules are in `KLCerts/`, and their translator is `tools/translate.py` (untrusted) |
| [`LEAN_STATUS.md`](LEAN_STATUS.md) | what the Lean proof covers, the trusted base, how to rebuild (certificate modules one at a time, about 2 h) |
| [`review-lean-ore/REVIEW.md`](review-lean-ore/REVIEW.md) | independent AI review of the Ore formalization: statement against the paper, kernel replay of all 84 Ore modules, negative controls, restatement `RestateOre.lean` |
| [`review-lean/REVIEW.md`](review-lean/REVIEW.md) | independent AI review of the Lean formalization: the statement checked against the paper, independent restatement `Restate.lean`, negative controls, kernel replay |

## What was and was not checked

* The referee found no error or gap in the hand proof, re-derived the same 84 classes and 3304
  worlds, and its own clean-room checker accepted all 88 968 certificate nodes (88 066 cases,
  601 436 moves).
* Exhaustive tests on all graphs with δ ≥ n/2: Proposition 4 and the Key Lemma literally, n ≤ 9
  (about 1.1·10^10 exit pairs at n = 9). They are trivially true there because R(F) is connected
  for those graphs; they test the definitions, not the lemma at large n. Negative controls
  (graphs without the degree condition) do fail, so the tests can detect errors.
* The reduction of §5 to finitely many worlds now has a written proof (`review2/REVIEW.md`, Theorem R):
  segments are never cut (R1), every configuration is a model of its world (R2), deleting all but one
  vertex of each segment leaves the world unchanged and gives n ≤ 17 (R3), and a finite computation
  that does not use the author's generator shows every abstract configuration is covered (R4).
* **Not done:** human refereeing, a completed proof-assistant formalisation, a human-readable proof of
  the Key Lemma (open; `review2/REVIEW.md` reduces it to a local statement (L4) about paths differing
  in at most 4 edges, and `research-k3/` reduces it further to (L3), at most 3 edges).
* The certificates are Python pickles. Both `proof/verify.py` and `referee/convert_certs.py` load them
  with a restricted unpickler that refuses every global, so no code in a certificate is executed.

## Prior art (checked 2026-11-27)

* Kazazi's paper is still v1 and calls the statement a conjecture.
* `the-arma-of-owl/kazazi-backbite-asymptotic` (2026-11-26) proves only the asymptotic version
  δ ≥ (1/2+γ)n for n ≥ n_0(γ), verifies n ≤ 12 by computer, and states the exact conjecture is open.
* A GitHub preregistration (the-omega-institute/trureturing#20137) records a failed attempt.
* I found no proof of the exact statement. Unindexed work cannot be excluded.

## Provenance

Produced by AI agents (Claude models) directed by the repository owner; the proof search, the
certificates and the audit were all done by AI. No human has refereed it.
