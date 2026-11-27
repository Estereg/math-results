# Frankl's conjecture implies weighted FUNC

**Partial research; the union-closed sets conjecture itself remains open.** This note answers a question left open in Polymath11: *does weighted FUNC follow from FUNC?* It does, so the two statements are equivalent. [Tracking issue #530](https://github.com/1337isnot1337/solved-conjectures/issues/530)

**Weighted FUNC** (Gowers, [FUNC4](https://gowers.wordpress.com/2016/02/22/func4-further-variants/), 2016): for every finite union-closed family with a nonempty member and every nonnegative weight on its members that is monotone under inclusion and positive on a nonempty member, some element lies in members carrying at least half of the total weight. T. Fritz wrote there on 18 March 2016 that he did not know whether it follows from FUNC; only weights that are powers of 2 were derived, and from Poonen's strong form.

**Theorem.** Frankl's conjecture holds for all finite union-closed families if and only if weighted FUNC does. By linear-programming duality both are equivalent to: every such family has a probability vector on its ground set for which every up-set of the family has average weighted size at least 1/2.

* [Proof, prior art, consequences](PROOF.md)
* [Lean 4 proof of `Frankl ↔ MWF ↔ HW`](lean/README.md) for natural-number weights and rational weight vectors: `FranklA.frankl_iff_mwf`, `FranklA.mwf_iff_hw`, `FranklA.frankl_iff_hw`, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`. The duality `MWF → HW` uses a self-contained Fourier–Motzkin proof of Ville's theorem of the alternative over ℚ (`FranklF.lean`). Real-valued weights and the kernel form are not formalized. The files are a standalone Lake package with the repository's toolchain and Mathlib pins; they are not yet registered in the shared `lean/` package.
* [Checks](checks/): exact-LP verification of the up-set form for every union-closed family on at most 6 points (`enum.cpp`, `enum_min.cpp`, `hw.py`, `hw_all5.py`, `hw_bin.py`), and a brute-force check of the construction (`tensor_check.py`).
* [Addenda](ADDENDA.md): entropy constants transfer to monotone weights (weighted FUNC holds with (3−√5)/2), FC-families transfer, optimal constants, searches for a weighted counterexample (none found).
* [Research log](RESEARCH-LOG.md): refuted strengthenings with explicit witnesses, dead ends, literature state.

**Verification status.** Lean: as above. Independent review: one adversarial read of the written proof by a fresh Claude Fable 5.2 agent found no error. A GPT-6.2 Astra review was started four times and never completed (provider usage limit). Not refereed. The prior-art search was bounded (FUNC1–FUNC4 posts and comments, two literature searches; the Polymath wiki could not be fetched).

**Scope.** This is an equivalence between two open statements. It gives no bound on frequencies and does not prove or disprove Frankl's conjecture.
