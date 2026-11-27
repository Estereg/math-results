# Kazazi's Conjecture 7.8: backbite connectivity at minimum degree n/2

**Claim.** If G is a simple graph on n vertices with minimum degree at least n/2, then the backbite
reconfiguration graph R(G) of its Hamiltonian paths is connected. This is Conjecture 7.8 of
A. Kazazi, *Connectivity of the reconfiguration graph of Hamiltonian paths*, arXiv:2610.05068v1
(Oct 2026). Kazazi proved it for δ ≥ ⌈(2n−1)/3⌉ and gave disconnected examples at δ = ⌊n/2⌋−3.

**Status: computer-assisted proof, checked by an independent AI referee, NOT checked by a human
and NOT formalised in a proof assistant.** Read the caveats below before relying on it.

## Proof in one paragraph

Induction on the number of non-edges, starting from K_n (where R is connected). The step is
Proposition 4: if δ(F) ≥ n/2, uv is a non-edge and J = F + uv, then two Hamiltonian paths of F that
are connected in R(J) are already connected in R(F). The key is a crossing lemma that holds for
*every* pair of vertices c, c' and every ordering of the vertex set (not only the two ends of a path),
which uses the degree of every vertex; this is why a Bondy–Chvátal-type closure argument, which only
uses two vertices, is false in general. Proposition 4 reduces to a *Key Lemma* about paths through the
new edge, which is split into 84 classes and 3304 finite "worlds". Each world has a derivation
certificate (case analysis of depth ≤ 3 with backbites, cycle rotations and the crossing lemma).

## Contents

| path | what |
|---|---|
| [`proof/PROOF.md`](proof/PROOF.md) | the full argument (sections 1–6), verification table (7), caveats (8), side findings (9) |
| `proof/certs/` | the 3304 derivation certificates (gzip pickles; **untrusted format**, see below) |
| `proof/verify.py` | the author's certificate verifier: `python3 verify.py --roots` (~20 s) |
| `proof/prover2.py`, `gen_lemmas.py`, `prove_all.py` | search that produced the certificates (~25 min) |
| `proof/exhaustive_small.py`, `coverage_*.py`, `negative_control.py` | end-to-end tests of the reduction |
| `referee/REPORT.md` | independent referee audit: hand check of §1–§4, independent exhaustive tests n ≤ 9, independent re-derivation of the 84 classes / 3304 worlds, independent checker accepting all certificates |
| `referee/*.py`, `step2_test.c` | the referee's own code (written without reading the author's) |

## What was and was not checked

* The referee found no error or gap in the hand proof, re-derived the same 84 classes and 3304
  worlds, and its own clean-room checker accepted all 88 968 certificate nodes (88 066 cases,
  601 436 moves).
* Exhaustive tests on all graphs with δ ≥ n/2: Proposition 4 and the Key Lemma literally, n ≤ 9
  (about 1.1·10^10 exit pairs at n = 9). They are trivially true there because R(F) is connected
  for those graphs; they test the definitions, not the lemma at large n. Negative controls
  (graphs without the degree condition) do fail, so the tests can detect errors.
* **Not done:** human refereeing, a proof-assistant formalisation, and a prior-art search beyond
  2026-11-27 (see below). The reduction of §5 to finitely many worlds is correct "by construction";
  it is tested (all configurations on Dirac graphs with n ≤ 7, all combinatorial types up to n = 16)
  but not formally proved.
* The certificates are Python pickles. Do not unpickle files you do not trust; the referee converted
  them with a restricted unpickler (`referee/convert_certs.py`).

## Prior art (checked 2026-11-27)

* Kazazi's paper is still v1 and calls the statement a conjecture.
* `the-arma-of-owl/kazazi-backbite-asymptotic` (2026-11-26) proves only the asymptotic version
  δ ≥ (1/2+γ)n for n ≥ n_0(γ), verifies n ≤ 12 by computer, and states the exact conjecture is open.
* A GitHub preregistration (the-omega-institute/trureturing#20137) records a failed attempt.
* I found no proof of the exact statement. Unindexed work cannot be excluded.

## Provenance

Produced by AI agents (Claude models) directed by the repository owner; the proof search, the
certificates and the audit were all done by AI. No human has refereed it.
