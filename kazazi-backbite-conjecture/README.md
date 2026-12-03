# Kazazi's Conjecture 7.8: backbite connectivity at minimum degree n/2

**Claim.** If G is a simple graph on n vertices with minimum degree at least n/2, then the backbite
reconfiguration graph R(G) of its Hamiltonian paths is connected. This is Conjecture 7.8 of
A. Kazazi, *Connectivity of the reconfiguration graph of Hamiltonian paths*, arXiv:2610.05068v1
(Oct 2026). Kazazi proved it for δ ≥ ⌈(2n−1)/3⌉ and gave disconnected examples at δ = ⌊n/2⌋−3.

**Status: written argument plus computer-checked coverage and certificates, formalized in Lean 4 +
mathlib** (`lean/Kazazi/`). The direct Dirac, Ore and L3 routes are formalized. The L3 route has a
separate certificate family. No human peer review is reported. See the current status in
[`LEAN_STATUS.md`](LEAN_STATUS.md) and the L3 audit in [`review-lean-l3/REVIEW.md`](review-lean-l3/REVIEW.md).

There are three Lean routes to Conjecture 7.8 and two to the Ore form. They share definitions,
reductions and mathematical ideas, so they are not three independent proofs:

| route | Conjecture 7.8 | Ore form |
|---|---|---|
| direct, Dirac certificates | `Kazazi.kazazi_conjecture_7_8` | |
| via the Ore certificates | `Kazazi.kazazi_conjecture_7_8_of_ore` | `Kazazi.kazazi_ore` |
| via (L3) | `Kazazi.kazazi_conjecture_7_8_via_L3` | `Kazazi.kazazi_ore_via_L3` |

Each main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The certificates
are checked by Lean's kernel, with `decide +kernel`, against checkers whose soundness is proved in
Lean. The kernel check shows that the theorems follow from the Lean definitions. Whether the
definitions say what the paper says was checked by AI referees only.

An independent AI referee compared the Lean statement with the paper, symbol by symbol, in
[`review-lean/REVIEW.md`](review-lean/REVIEW.md). It wrote its own statement from the paper and derived
it in Lean from ours. It concluded that the formal statement is exactly Conjecture 7.8, with paths
identified with their reversals as in the paper.

The Ore-type strengthening below is also proved in Lean (`Kazazi.kazazi_ore`, from the Ore
certificates alone), and it was reviewed independently in [`review-lean-ore/`](review-lean-ore/REVIEW.md).
The (L3) route was reviewed independently in [`review-lean-l3/`](review-lean-l3/REVIEW.md), which reports a
kernel replay of its 54 modules and checks that it imports none of the first proof's certificates.

**Not checked by a human.** All review was done by AI systems.

The Ore-mode certificates prove the stronger statement: if d(x) + d(y) ≥ n for all distinct
non-adjacent x, y, then R(G) is connected (`proof/certs_ore/`, PROOF.md §9.2). It is also proved in Lean.

## Proof in one paragraph

Induction on the number of non-edges, starting from K_n (where R is connected). The step is
Proposition 4: if F satisfies the degree condition, uv is a non-edge and J = F + uv, then two
Hamiltonian paths of F that are connected in R(J) are already connected in R(F). The key is a crossing
lemma that holds for *any* pair of vertices c, c' with d(c) + d(c') ≥ n and any ordering of the vertex
set, not only the two ends of a path. Under Dirac's condition every pair qualifies, even c = c'; under
Ore's condition only distinct non-adjacent pairs are guaranteed to. The lemma is not new: it follows
from the path-insertion count of Flandrin, Li and Shu (LRI Research Report 1341, 2002, Lemma 3.2;
journal version Li, Flandrin, Shu, *Discrete Math.* 307 (2007) 1291–1297,
[doi:10.1016/j.disc.2005.11.066](https://doi.org/10.1016/j.disc.2005.11.066)); Remark 2.2 of the
paper gives the reduction. The proof uses the lemma at many pairs, not just {u, v}; this is why an
analogue of the Bondy–Chvátal closure, which only uses two vertices, is false in general. Proposition 4 reduces to a *Key Lemma* about paths through the
new edge, which is split into 84 classes and 3304 finite "worlds". Each world has a derivation
certificate (case analysis of depth ≤ 3 with backbites, cycle rotations and the crossing lemma).

## A second, smaller proof via (L3)

[`research-k3/`](research-k3/REPORT.md) shows that, in any graph, the two paths compared in the Key
Lemma are joined by at most three steps, each replacing at most three edges (Theorem A, a finite table
of 88 chains that a person can check). Here the edge distance is d(P,Q) = |E(P) \ E(Q)|, the number of
edge replacements; it is not the size of the symmetric difference and not a number of backbites. So,
for the class of Dirac graphs, which is closed under adding edges, Conjecture 7.8 is equivalent to (L3)
for every graph of the class: two Hamiltonian paths with d ≤ 3 are connected by backbites. The same
holds for the Ore form and the class of Ore graphs (Corollary B). It then proves (L1) ⇒ (L2) ⇒ (L3) for Dirac and Ore
graphs with a certificate of 1079 root worlds and 69 crossing-lemma splits, against 3304 roots and
2102 splits in the original (Theorem C, computer-assisted). An AI agent found these results, and a
second, independent AI agent verified them in [`research-k3/review/REVIEW.md`](research-k3/review/REVIEW.md).
No human has checked them. Theorem C(i), that paths at edge distance at most one are connected, is
not new: Kazazi's introduction and Observation 2.1 already explain it. Theorems A and C and Corollary B
are checked by two Python checkers and are also formalized in Lean (`lean/Kazazi/L3/`). The second
certificate has roughly 25 times fewer derivation nodes than the first, but a leaf step of the second
certificate stands for a chain of backbites, while a leaf move of the first is one backbite. The paper
presents this in Section 10 and Appendix A, and lists the 11 block patterns that still stand between
this and a computer-free proof.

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
| [`research-k3/`](research-k3/REPORT.md) | second proof via (L3): Theorem A table `tables/KL_piece_chains.txt`, Theorem C certificates `out_pure_L*.pkl`, checkers, replays; independent review in `review/`. The Lean version is `lean/Kazazi/L3/` |
| [`review-lean-l3/REVIEW.md`](review-lean-l3/REVIEW.md) | independent AI review of the Lean (L3) route: statements, independence from the first proof's certificates, kernel replay of 54 modules, negative controls |
| [`review-lit/REVIEW.md`](review-lit/REVIEW.md) | literature, credit and contact audit (28 November 2026), with its search logs |
| [`../lean/Kazazi/`](../lean/Kazazi/) | Lean 4 formalization: the direct route (`Kazazi.kazazi_conjecture_7_8` in `Theorem.lean`, audit in `Audit.lean`, 84 generated certificate modules in `KLCerts/`, translator `tools/translate.py`, untrusted), the Ore route (`Ore/`, `KLCertsOre/`), and the (L3) route (`L3/`, `L3Cert/`) |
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
* **Not done:** human refereeing, and a computer-free proof of the Key Lemma (open; `review2/REVIEW.md`
  reduces it to a local statement (L4) about paths at edge distance at most 4, and `research-k3/`
  reduces it further to (L3), edge distance at most 3).
* The Python checkers are one route to trusting the certificates. The Lean formalization is another,
  which does not depend on them. Earlier dated reports in this folder are historical snapshots; for the
  current state of the formalization see `LEAN_STATUS.md`.
* The certificates are Python pickles. Both `proof/verify.py` and `referee/convert_certs.py` load them
  with a restricted unpickler that refuses every global, so no code in a certificate is executed.

## Prior art and credit (searched 2026-11-27; audited 2026-11-28 in [`review-lit/`](review-lit/REVIEW.md))

No earlier proof of the full Dirac or Ore statement was found in the sources searched. A negative
search result is not a finding about priority: ranked search results, partial code indexing, varying
terminology and unpublished work limit it. The following records overlap with parts of this work.

* **Kazazi**, arXiv:2610.05068v1 (posted 4 October 2026; the manuscript is dated 24 September 2026). It is
  still v1 and calls the statement a conjecture. Its introduction and Observation 2.1 already contain
  Theorem C(i): Hamiltonian paths at edge distance at most one are backbite-connected. They also contain
  the cycle calculation (F2).
* **Efe Çam**, *Backbite reconfiguration of Hamiltonian paths: the minimum-degree threshold is
  asymptotically n/2*, v1.1, 26 November 2026,
  [`the-arma-of-owl/kazazi-backbite-asymptotic`](https://github.com/the-arma-of-owl/kazazi-backbite-asymptotic/tree/61cc337b22a440f266c6b359782524ee2e40d063)
  at commit `61cc337`. It proves δ ≥ (1/2+γ)n for n ≥ n_0(γ) and each fixed γ > 0; γ = 0 is not allowed.
  It verifies n ≤ 12 by computer. Its Fact A is the endpoint crossing count, and it derives from it that
  under Ore's condition every path is one backbite from a path with adjacent ends. Its Fact B reverses
  an interval of a Hamiltonian cycle. It also proposes the fixed-endpoint conjecture, which its author
  now calls the **anchored backbite conjecture** (see the next item), and gives counterexamples
  to a closure version, with degree-sum threshold n at order 7 and threshold n+1 at order 9. The paper
  credits each of these where it uses them. That version leaves the exact case open. Çam directed the work;
  according to the manuscript, an OpenAI model proposed the proof, and Claude ran the computations and
  wrote the text.
* **Efe Çam, later versions of the same repository** (v1.2 to v1.11, 29–30 November 2026, read at commit
  [`57096f4`](https://github.com/the-arma-of-owl/kazazi-backbite-asymptotic/tree/57096f4); all of it is
  later than our proof, and none of it is used here).
  * Its Theorem 1 (the asymptotic statement) is reported as fully formalized in Lean 4 with Mathlib,
    standard axioms only (`theorem1`, `theorem1_connected` in `lean/KazaziLean/Thm1/`). We have not built it.
  * The **anchored backbite conjecture**: if δ(G) ≥ n/2, then for every vertex b the Hamiltonian paths
    ending at b are connected by backbites at the other end alone. It was first stated in that repository
    on 26 November 2026, it implies Conjecture 7.8, and it is open. That repository reports it for
    n ≤ 13 and for δ ≥ (2/3+γ)n with n large, and reduces it to even n.
  * **Theorem KD and Theorem KD-Ore** (30 November 2026) go below our threshold: R(G) is connected if
    δ(G) ≥ (n−1)/2 with n odd, and more generally if d(u) + d(v) ≥ n−1 for all non-adjacent u, v. The
    second statement contains our Ore theorem. The proofs are computer-assisted (4486 certified
    "worlds") and, by their own account, build on the method of this folder (edge deletion, exits, the
    crossing lemma, the world calculus), re-implemented from our text, with a new anchored setting.
    This answers the question "does δ ≥ (n−1)/2 suffice?" that our paper lists as open, if their
    proof is correct. On 3 December 2026 we re-ran their checker and coverage script on the KD
    certificates (`VERIFIED roots=4486`, `covered 4486 missing 0`). We have **not** checked their
    written reduction, their world generator or the Ore certificates, so we do not vouch for it.
  * It also derives, granting our theorem, that any two Hamiltonian cycles of a graph with δ ≥ n/2 are
    joined by switches of size at most 4 (a question of Kleer–Patel–Stroh).
* **Alpar Garib**, *Backbite connectivity above the Dirac threshold*, result 2 of
  [`Repla09/solved-conjectures`](https://github.com/Repla09/solved-conjectures/tree/dd680f435556c50fff5f8797b1d3ab5552adb676/results/backbite-dirac)
  at commit `dd680f4` (27 November 2026). It proves the asymptotic theorem for every fixed positive surplus.
  At the exact threshold, it proves the conjecture for Dirac graphs that contain a spanning balanced or
  almost-balanced complete bipartite graph K_{⌊n/2⌋,⌈n/2⌉}, which includes K_{h,h}. It checks all graphs
  with at most 11 vertices by computer. Our theorem contains the exact-threshold family, and the methods
  differ. That work leaves the exact case open. The repository credits Garib together with Claude
  (Anthropic) and an OpenAI model. Its Lean badge does not refer to this result.
* **trureturing issue [#20137](https://github.com/the-omega-institute/trureturing/issues/20137)**
  (22 October 2026). It contains a preregistration and a research report. The report proves that every
  Hamiltonian path can be backbitten into a path of any spanning Dirac subgraph using only that
  subgraph's edges. It reduces the conjecture to connecting edge-deletions of different Hamiltonian
  cycles, and it gives a 16-vertex graph of minimum degree 2 in which two cycles lie in different
  components. It names the edge-deletion step as a possible bridge but does not prove it. In the form it
  states, using only d(u) + d(v) ≥ n, the step is false; Proposition 4 proves it when the whole graph is Ore.
  The report states that it does not show that different reductions land in the same component.
* **Flandrin, Li and Shu**, LRI Research Report 1341 (2002), Lemma 3.2. This path-insertion count
  implies the crossing lemma (Lemma 1 / paper Lemma 2.1) for any pair and any ordering. The crossing
  lemma is therefore not new.
* **Yonezu**, *Exact Backbite Diameter of Squared Paths*, v0.4,
  [doi:10.5281/zenodo.23548698](https://doi.org/10.5281/zenodo.23548698). It gives the exact diameter of
  R(P_n^2), which is linear in n. It says nothing about general Dirac graphs.

## Provenance

Produced by AI agents (Claude models) directed by the repository owner; the proof search, the
certificates and the audit were all done by AI. No human has refereed it.
