# Repository audit of `Estereg/math-results` at `b49c7fb`

Date: 2026-11-28. Reviewer: an AI agent (Claude Opus 5.5) acting as a hostile independent auditor. I
did not write any of the audited material. No human has checked this report. I edited nothing outside
`docs/review-repo/`, and I committed and pushed nothing.

**Scope.** The whole tree at `b49c7fb`: every Markdown file and every paper, the Lean project (names
only; I built nothing), CI, licences and hygiene. I did not re-check the mathematics. Line numbers refer
to `b49c7fb`.

**HEAD moved during the audit.** A local commit `4b15fd7` ("License: MIT for code, CC BY 4.0 for papers
and written documents") appeared on top of `b49c7fb` while I worked. It is not pushed. It changes only
the licence sections of `README.md` and `graffiti-343/README.md`, `CITATION.cff`, `zenodo.json`, and adds
`LICENSE-CC-BY-4.0`. It does not touch any finding below, except H6, which it partly answers.

## Verdict

I found **no blocker**. I found no secret and no e-mail address. I found no third-party file
redistributed against its licence, and no broken relative Markdown link. Every namespaced Lean name that
the READMEs, LEAN_STATUS, VERIFICATION files and papers cite exists, apart from documented renames and
module-path notation. All four papers compile with no undefined reference.

The main problems are documentation drift from today's many revisions and missing AI disclosures:

- The Kazazi README still says the (L3) proof is not formalized. It is formalized, CI-checked, and
  reviewed.
- Three READMEs and the Liu folder (which has no README) carry no AI-use statement.
- The documented Lean hygiene command fails if you follow the READMEs literally.
- Several research scripts call `pickle.load` without restriction on committed pickles, although the
  README says the pickles are only ever read through a restricted unpickler.
- `docs/TASKS.md`, which the top-level README links to, has a status table that is a day out of date.

Counts: 0 blocker, 9 major, 17 minor, 12 nit.

## How I checked (scripts in this directory)

| Script | What it does | Result |
|---|---|---|
| `check_links.py` | resolves every relative `[..](..)` link in every tracked `.md` | 1 hit, a false positive (`$1-b$` in LaTeX math, `liu-psd-hypothesis/review-2/REVIEW.md:175`) |
| `check_paths.py` | lists backticked or `\nolinkurl` paths in `.md`/`.tex` that do not resolve | 369 candidates. Most point to other repositories, the old flat layout (already flagged in each file) or git-ignored downloads. The real ones are reported below |
| `check_lean_names.py` | heuristic: each backticked Lean-looking identifier in the main docs is declared under `lean/` | only external Mathlib names, documented renames and Python identifiers left |
| `gen_checks.py` → `NameCheck.lean`, `NameCheck.out` | `#check @N` for the 98 namespaced Lean names cited in the main docs and papers, run with `lake env lean` on the existing build (no module built) | 86 resolve. 12 fail: 5 are module names (`Kazazi.KL.Classes`, `Liu.Repair`, …), 3 are documented renames (`EntIneq.bin`, `FranklH.bin`, `FranklJ.W_sharp`), and 4 are notation nits (N9) |

I also used other commands:

- `scripts/lean_forbidden.py lean`: exit 0.
- A grep for `#eval`, `macro`, `elab` and `skipKernelTC` outside the certificates: only review files and
  three harmless `#eval`s in `lean/Graffiti343/Audit.lean`.
- `tectonic -X compile --outdir <scratch>` for all four papers, then a `pdftotext` diff against the
  committed PDFs.
- `gh run list` and `gh run view`.
- Greps for `/home/`, `/tmp/`, e-mail patterns, tokens and pickle loading.
- Runs of five stdlib-only scripts in `already-solved-by-others/`. All passed and left the tree clean.

To re-run (from the repository root):
```sh
python3 -I docs/review-repo/check_links.py
python3 -I docs/review-repo/check_paths.py
python3 -I docs/review-repo/check_lean_names.py
python3 -I docs/review-repo/gen_checks.py && (cd lean && lake env lean ../docs/review-repo/NameCheck.lean)
```

---

## Major

**M1. Kazazi README says the (L3) proof is not in Lean. It is.**
`kazazi-backbite-conjecture/README.md:37` ("A second, smaller proof via (L3) (not formalized)"), `:46`
("Theorem C … is **not** formalized in Lean"), `:66` ("(not in Lean)"), and `:85` ("**Not done:** … a
completed proof-assistant formalisation"). All four contradict the following:
- `LEAN_STATUS.md` §"Third proof via (L3)": `kazazi_conjecture_7_8_via_L3`, `kazazi_ore_via_L3`,
  `thmA`, `corB_*` and `l3_dirac/ore`.
- The paper, `kazazi-backbite.tex:467` and `:625` ("Theorems A and C and Corollary B are formalized in
  Lean").
- CI job `kazazi-lean-l3`, green in runs 46152425290 and 46158321797.
- `review-lean-l3/REVIEW.md`.

Line 85 was already false before the L3 work, because the Dirac and Ore proofs are complete in Lean.

*Fix.* Retitle §"A second, smaller proof via (L3)" and say that Theorems A and C and Corollary B are
formalized in `lean/Kazazi/L3/`, with an independent review in `review-lean-l3/`. Change line 66 to "also
formalized: `lean/Kazazi/L3/`". Rewrite line 85 to list only what is really not done (human
refereeing, a human-readable proof of (L3)).

**M2. Kazazi README omits the L3 Lean review and the third proof. The top-level README undercounts the
reviews.**
- `kazazi-backbite-conjecture/README.md:50–70`: the Contents table has no row for `review-lean-l3/` and
  none for `lean/Kazazi/L3/`.
- `README.md:24` lists only `kazazi_conjecture_7_8` and `kazazi_ore`.
- `README.md:25` says "2 of the Lean statements". There are three Lean reviews: `review-lean/`,
  `review-lean-ore/` and `review-lean-l3/`.
- `README.md:76–81` (Reproduce) and `:87` ("both Kazazi certificate families") ignore the third family
  (`L3Cert`, 46 modules) and its required build order (chunks before `Index`; see `ci.yml:176`).

*Fix.*
- Add both rows to the Kazazi Contents table.
- Change `README.md:24` to "… `Kazazi.kazazi_ore`, and a third proof via (L3)".
- Change `README.md:25` to "2 of the proof, 3 of the Lean formalizations, 1 of the smaller proof".
- Add the L3 loop from `ci.yml:176` to the Reproduce block, and change "both" to "all three".

**M3. Three READMEs and the whole Liu folder have no AI-use statement.**
The brief requires every paper and README to say plainly that AI produced the work and that only AI
review has taken place. A grep for "AI", "Claude", "GPT", "automated", "no human" and "peer" finds
**nothing** in:
- `frankl-lean/README.md` (340 lines);
- `already-solved-by-others/README.md`;
- `liu-psd-hypothesis/REPORT.md`;
- `liu-psd-hypothesis/VERIFICATION.md`.

The papers, `README.md`, `graffiti-343/README.md` and `kazazi-backbite-conjecture/README.md` do carry
one.

*Fix.* Put the paragraph of `README.md:7–14` near the top of each file, adapted to the folder. For
`frankl-lean/README.md`, add it after line 7. For `already-solved-by-others/README.md`, add it after the
first paragraph.

**M4. `liu-psd-hypothesis/` has no README.**
`README.md:48` says "Each folder's README lists its own limitations", and `README.md:98` gives the layout
`<result>/README.md`. The Liu folder has `REPORT.md` (dated 2026-11-27 and partly superseded; see its
note at line 5), `VERIFICATION.md` (997 lines, with appended dated sections) and the paper. There is no
entry point that states the current status, the Lean theorem names, how to reproduce, the limitations and
the AI disclosure. A reader who opens the folder on GitHub sees only a file list.

*Fix.* Add `liu-psd-hypothesis/README.md` with the same sections as `graffiti-343/README.md`:
- the claim;
- the Lean names (`Liu.psd_hypothesis_measure`, `coercivity`, `strictPositivity`, `zeroSet`,
  `theoremB`, `liuO_not_summable`, `repair`, `not_repairAsPrinted`);
- the numbering map (the paper's Theorem C is Lean `theoremB` and REPORT's Theorem 2);
- the reviews (`referee/` and `review-2/`);
- the reproduction commands;
- the limitations and the AI disclosure.

**M5. The documented hygiene command fails on a fresh checkout.**
`scripts/check_lean_hygiene.sh:12` audits **every** file under `lean/` that contains `#print axioms`.
This includes `Kazazi/Audit.lean`, `AuditOre.lean` and `AuditL3.lean`, which import the certificate
modules, and the Frankl and Liu audits.
- `README.md:69–70` runs it right after `lake build`, which builds everything except Kazazi. It
  therefore fails with "does not compile" on the three Kazazi audit files.
- `graffiti-343/README.md:118` and `:124` build only `Graffiti343` and then run it, so it also fails on
  every Frankl, Liu and Kazazi audit.

CI avoids this only by setting `HYGIENE_EXCLUDE='^\./Kazazi/'` (`ci.yml:24`).

*Fix.* In both READMEs, write
`HYGIENE_EXCLUDE='^\./Kazazi/' scripts/check_lean_hygiene.sh`, as CI does. For Graffiti, use
`HYGIENE_ONLY='^\./Graffiti343/'`. Better, make the script skip, with a warning, any audit file whose
imports are not built.

**M6. Committed pickles are loaded without restriction, contrary to the README.**
`kazazi-backbite-conjecture/README.md:55` calls the pickles an "**untrusted format**", and lines 88–89
say that `proof/verify.py` and `referee/convert_certs.py` read them through a restricted unpickler, "so
no code in a certificate is executed". The paper (`kazazi-backbite.tex:694`) says "They should be read
only with a restricted unpickler". But these scripts call bare `pickle.load` on committed files:
- `research-k3/check_macro.py:143,169,178`, `replay.py:113,293`, `accounting.py:10`,
  `dump_tables.py:25`, `split_stats.py:22`;
- `proof/coverage_test.py:55`, `show_cert.py:24`, `summarize.py:10`, `t8.py:22`.

`research-k3/check_macro.py` is the checker of Theorem C that the paper cites (`kazazi-backbite.tex:620`)
and that `research-k3/REPORT.md:366–372` tells readers to run. If any of these pickles is ever replaced,
running the documented commands executes arbitrary code.

*Fix.* Route every load through the restricted unpickler that already exists in
`research-k3/review/safeload.py` (or `proof/verify.py:190`). Better, convert `out_*.pkl` and `certs*/` to
JSON, as `referee/convert_certs.py` already does, and commit the JSON. State in README:88 which scripts
are safe.

**M7. `docs/TASKS.md` status table is stale and contradicts the README.**
`README.md:103` presents this file as the task log. Its summary table "Status per result (2026-11-28)"
was not updated after the tasks finished:
- `:29`: Kazazi Lean statement "1 AI referee"; published "old version only (157cb1f)"; open items
  "full kernel replay (K1); Ore case in Lean (K2); search for a shorter proof (K3)". K1, K2 and K3 are
  marked **done** at `:40–42`.
- `:30`: "Lean audit K5 running"; Published "no". K5 is done at `:49`, and the Ore proof is pushed.
- `:31`: Graffiti Lean "complete **except the Appendix A induction**"; "local commit 500894b, not
  pushed". G5 and G6 at `:69–70` are done and pushed.
- `:32`: Liu "not formalized: … repair proposition"; paper `papers/liu/`; "L2 running". L5 at `:56`
  formalized the repair. The paper is at `liu-psd-hypothesis/paper/`.
- `:33`: Frankl "Poonen's theorem … not formalized"; `papers/frankl/`. F2 at `:59` formalized it in
  `FranklPoonen`.
- `:42`: K3 "Not yet independently checked or in Lean". K6 and K8 did both.
- `:62` (F3): "Still open: the abstract says the kernel form is formalized, but only the rational kernel
  is (waits for F2)". F2 is done (`FranklKernelR`).
- `:73–74` (X2, R1): "CI running"; "to be pushed after …". These are stale states.
- `:89–90`: the Kazazi obstacle is "isolated as (L4)". It is now (L3) (`README.md:40–42`).

*Fix.* Regenerate the status table from the task rows. Mark F3, X2 and R1 with their final state. Change
`:90` to (L3).

**M8. The README overstates what CI covers.**
`README.md:85–90` says that `ci.yml` "runs all of it on every push" (the Lean build, the certificates,
"the Python checkers", "the exact checks", the papers). CI does **not** run:
- the Theorem A and Theorem C Python checkers of `kazazi-backbite-conjecture/research-k3/`
  (`check_macro.py`, `check_piece_table.py`, `review/thmA_check.py`, `review/thmC_check.py`);
- the Kazazi end-to-end tests (`proof/exhaustive_small.py`, `coverage_*.py`);
- `liu-psd-hypothesis/referee/*.py` and `review-2/r2_*.py`;
- `graffiti-343/computations/check_proofB.py`;
- the Frankl 6-point exact check (`exact_hw.py` on 6 points; CI does ≤ 5);
- anything in `already-solved-by-others/`.

CI also runs `check343.py` only to n = 16 (the README says 20) and `census` only to n = 22 (the README
and paper say 28). These limits are reasonable, but they must be stated.

*Fix.* Replace "runs all of it" with an exact list of jobs and ranges. Optionally add a cheap job for the
research-k3 checkers, which take about 3 minutes (`research-k3/REPORT.md:366`).

**M9. The committed Liu PDF does not match its source.**
`liu-psd-hypothesis/paper/liu-psd.pdf` was built before a path fix. Its reproduction block prints
`python3 -I papers/liu/check_paper_numbers.py`, but `liu-psd.tex:817` reads
`liu-psd-hypothesis/paper/check_paper_numbers.py`. A fresh `tectonic` build differs from the committed
PDF in exactly those three lines (`pdftotext` diff, 8 lines). The other three PDFs match their sources
exactly.

*Fix.* Rebuild and commit `liu-psd.pdf`. Optionally add a CI step that fails if `pdftotext` of the
committed PDF differs from a fresh build.

## Minor

**m1. The Graffiti originality cell in the top-level README contradicts the folder and the paper.**
`README.md:26` says "**not first**: levzzz5154 published a Lean proof the same day". The evidence points
the other way:
- `graffiti-343/README.md:46–52` and `graffiti343.tex:105–110` give our first commit `ca64beb` at
  04:45:32 UTC with the induction proof, and the levzzz5154 commit at 14:24:54 UTC.
- Both of those texts say "We do not know the order of first public disclosure".

"Not first" is therefore not supported.

*Fix.* Write "priority undetermined; no priority claimed. levzzz5154 published a Lean proof the same day.
Our support-bound proof follows theirs."

**m2. The Fritz claim is stated more firmly than the paper supports.**
`README.md:26` says "FC ⇒ weighted FUNC answers an open question of T. Fritz (2016)". The paper
(`weighted-union-closed.tex:99`) says it "is the part that **may** be new", and notes that the power-of-two
case "is close to Fritz's 2016 remark". `frankl-lean/notes/STATE_OF_THE_ART.md:213–215` says the search
"does not cover MathOverflow, unpublished notes, or Poonen's original text. Before any public claim, ask
Fritz or Gowers directly." The repository is public.

*Fix.* Write "FC ⇒ weighted FUNC addresses a question raised by T. Fritz in a 2016 blog comment; a bounded
search found no earlier answer". Either act on the note at `STATE_OF_THE_ART.md:215` or remove it.

**m3. The Frankl docs miss review-4, and the paper says it was not refereed.**
- `frankl-lean/README.md:10–11` lists `review-2/` and `review-3/` but not `review-4/` (the F8 review,
  commit `b49c7fb`).
- `frankl-lean/notes/README.md:15` says "Independent review: one adversarial read … Not refereed". This
  predates review-2, review-3 and review-4.
- `weighted-union-closed.tex:615` says "this text itself has not been refereed". But
  `review-3/REVIEW.md:167` and `review-4/REVIEW.md:3–6` reviewed the paper.
- `README.md:25` says "3" reviews for Frankl. I count four independent AI reviews: `REFEREE.md`,
  `review-2`, `review-3` and `review-4`, plus the Fable read of the notes.

*Fix.* List all reviews in the README. Update `notes/README.md:15` and `tex:615` ("independent AI referees
reviewed this text in `review-2/` to `review-4/`; no human has"). Make the count match.

**m4. The Frankl README says "three groups" and lists four.**
`frankl-lean/README.md:13` says "three groups" and then lists four (item 4 is F8). `:300` repeats "all
three groups".

*Fix.* Change both to "four".

**m5. The Frankl build commands do not say where to run them.**
`frankl-lean/README.md:285–303`: `lake build` and `lake env lean Audit.lean` must be run in `lean/`, and
the block does not say so.

*Fix.* Add `cd lean` as its first line.

**m6. The Liu reproduction script is tied to one machine and overwrites committed outputs.**
`liu-psd-hypothesis/verify/build_lean.sh:9` hard-codes
`flock /tmp/mr-lake.lock systemd-run --user --scope …`. It fails on macOS, in containers and on systems
without a user systemd session. Lines 15–19 also overwrite the committed `verify/lean_audit*.out`. The
paper's "How to reproduce" (`liu-psd.tex:814–820`) presents this as the reproduction command. The same
wrapper is hard-coded in these scripts:
- `liu-psd-hypothesis/review-2/run_lean.sh:7`;
- `frankl-lean/review-4/run_checks.sh:7`;
- `kazazi-backbite-conjecture/review-lean-ore/negcontrols.sh:11`, `replay_certs.sh:11`,
  `replay_modules.sh:9`;
- `kazazi-backbite-conjecture/review-lean-l3/neg.py:66`, `replay.py:16`;
- `graffiti-343/review/astra/build:5`.

*Fix.* Make the wrapper optional, for example `${LEAN_WRAP:-}` set to that prefix by the operator. Write
outputs to a temporary directory or `--out`. In the paper, give the portable
`cd lean && lake build Liu && lake env lean Liu/Audit.lean …` first.

**m7. Absolute local paths with the user name are committed.**
Each occurrence below contains `/home/estereg/...` or a `/tmp/claude-1000/-home-estereg-...` session
path:
- `kazazi-backbite-conjecture/review-lean-ore/negcontrols.log:9,18,27,36,45`
  (`/home/estereg/Descargas/math-results/...`);
- `kazazi-backbite-conjecture/review2/REVIEW.md:4`
  (`/home/estereg/Descargas/frankl-research/hunt/kazazi/agentA/certs_ore/`);
- `kazazi-backbite-conjecture/review2/logs/negctl_checker_ore_on_dirac_certs.log:1`
  (`/tmp/claude-1000/-home-estereg-Descargas/d1800a16-…/scratchpad/...`);
- `graffiti-343/review/opus/LEAN_B.md:131` (`/tmp/claude-1000/-home-estereg-Descargas/047e0455-…/...`).

Relative paths into a sibling, unpublished repository:
- `kazazi-backbite-conjecture/review2/REVIEW.md:42`, `:340`, `:357` (`frankl-research/hunt/kazazi/...`).

`/tmp/mr-lake.lock` appears in prose in:
- `frankl-lean/VERIFICATION.md:518,701`;
- `frankl-lean/review-2/REVIEW.md:191,443`;
- `frankl-lean/review-4/REVIEW.md:18`;
- `graffiti-343/review/astra/CROSS_REVIEW.md:52–54`;
- `graffiti-343/review/opus/LEAN_B.md:147,167`;
- `graffiti-343/review/opus/LEAN_SHARP.md:232,255`;
- `graffiti-343/review/verification-1/VERIFICATION.md:174`;
- `kazazi-backbite-conjecture/LEAN_STATUS.md:362,591`;
- `kazazi-backbite-conjecture/review-lean-l3/REVIEW.md:11`;
- `kazazi-backbite-conjecture/review-lean-ore/REVIEW.md:240,343`;
- `kazazi-backbite-conjecture/review-lean/REVIEW.md:261`;
- `liu-psd-hypothesis/VERIFICATION.md:235,239,494,663,838`;
- `liu-psd-hypothesis/review-2/REVIEW.md:154`.

It also appears in logs:
- `graffiti-343/review/astra/lean-build-and-audit.log:9`;
- `graffiti-343/review/induction-review/build.log:10`;
- `kazazi-backbite-conjecture/review-lean-l3/auditl3.out:92`.

The scripts are listed in m6. The user name matches the public GitHub handle, so the privacy impact is
low. The paths still expose the local layout and the name of an unpublished sibling repository.

*Fix.*
- Replace `/home/estereg/Descargas/math-results/` with `<repo>/` in `negcontrols.log`.
- Replace the scratchpad paths with `<scratch>/`.
- Replace the `frankl-research/hunt/...` paths with "the author's working directory (not published)".
- In prose, write "under a 7 GB memory cap (`systemd-run … MemoryMax=7G`) and a global lock".

**m8. Research reports keep "not in Lean" statements without a note.**
- `kazazi-backbite-conjecture/research-k3/REPORT.md:379` says "The first referee's checker and Lean were
  **not** run on them". The corrections box at `:7–24` does not mention that Theorems A and C are now
  kernel-checked.
- `graffiti-343/notes/REPORT.md:224` says "not formalized". `graffiti-343/README.md:108–109` warns only
  that the paths in it are old, not that its status lines are old.

*Fix.* Add one line to each header note: "Since 2026-11-28 these results are formalized in Lean
(`lean/Kazazi/L3/` and `lean/Graffiti343/`)".

**m9. Liu VERIFICATION.md has stale sentences that its later sections contradict.**
- `liu-psd-hypothesis/VERIFICATION.md:451`: "The top-level `README.md` still says that the
  general-measure case is not formalized". It no longer says so.
- `:460`: "REPORT.md's Theorem 2 and the paper's **Theorem B** … Theorem 2 / Theorem B is still not
  formalized". The PDF prints it as Theorem C (`liu-psd.tex:47–49`; maincor shares the counter), and §9
  (`:604–611`) formalizes it.
- `:600`, `:606`: "the paper's Theorem B". The PDF prints Theorem C.

*Fix.* Add "*Superseded, see §9*" to `:451` and `:460`. Say "paper's Theorem C (label `thm:O`)" throughout.

**m10. The Liu REPORT cites files that are not in the repository, and the superseded note does not say
so.**
`liu-psd-hypothesis/REPORT.md:24` ("downloaded to `papers/`"), `:65` (`problems/union-closed/ATTACK.md`, in another repository),
`:200–260` (`luraz.py`, `isl_closure.py`, `generator.cpp`, `venv/`). None of these exists.
`liu-psd-hypothesis/referee/REFEREE.md:3` (`../uc/REPORT.md`, `../uc/lean/LiuHead.lean`).

*Fix.* Extend the note at `REPORT.md:5` and add a note to `REFEREE.md`: "Paths refer to the author's
working directory before consolidation; `papers/`, `uc/`, `luraz.py`, … are not in this repository."

**m11. Review reports cite the old `papers/` paths with no header note.**
- `kazazi-backbite-conjecture/review2/REVIEW.md:31` (`../../papers/kazazi/kazazi-backbite.tex`);
- `liu-psd-hypothesis/review-2/REVIEW.md:3`;
- `frankl-lean/review-2/REVIEW.md:380`;
- `frankl-lean/review-3/REVIEW.md:167`;
- `graffiti-343/review/astra/REVIEW.md:5`.

The Graffiti README warns about the old layout. The other folders do not.

*Fix.* Add one line to each folder README: "Reviews dated before 2026-11-28 cite the papers at
`papers/<name>/`; they are now at `<result>/paper/`."

**m12. `graffiti-343/review/README.md` has no row for `induction-review/`.**
The table at `:9–17` lists six reviews. It has no row for `induction-review/`, although the paper
(`graffiti343.tex:439`) cites that review as item (vi).

*Fix.* Add a row: Claude model, fresh context, reviewed `TheoremBInduction.lean` against Appendix A and
its independence from the first proof, independent: yes.

**m13. The Kazazi paper undercounts its AI agents.**
`kazazi-backbite.tex:696` says "a prover agent, two independent referee agents, and the author of this
text". The work also had the research-k3 agent and its reviewer (`:695`), the Lean implementers, and
three Lean reviewers (`review-lean/`, `review-lean-ore/`, `review-lean-l3/`). The paper does not cite
`review-lean-l3/` anywhere. `:691` still says trust "rests on two independently written Python
checkers", although `:693` says Lean removes that need.

*Fix.* List the roles, as `graffiti343.tex:433–440` does, and cite `review-lean-l3/REVIEW.md` in §9.
Begin `:691` with "Apart from Lean (below), …".

**m14. Three paper dates do not reflect their 28 November changes.**
- `liu-psd.tex:71` and `weighted-union-closed.tex:51` say `\date{27 November 2026}`, but both were
  substantively revised on 28 November: the Liu Theorems A–C, the repair and §8; the Frankl F2 and F8
  remarks and their table rows.
- `graffiti343.tex:38` says 27 November, but it now describes a Lean formalization of Appendix A
  (`:441`, "Both proofs of Theorem B are formalized") done on 28 November.

The Kazazi paper shows the right practice (`kazazi-backbite.tex:38`).

*Fix.* Write "27 November 2026; revised 28 November 2026" and add a version line that names the commit.

**m15. `CITATION.cff` and `zenodo.json` claim a release that does not exist.**
`graffiti-343/CITATION.cff:13–14` give `version: 1.0.0` and `date-released: 2026-11-27`, and
`zenodo.json:53` gives `"version": "1.0.0"`. The repository has no tag and no GitHub release, and the
content changed on 28 November. The other three results have no citation metadata.

*Fix.* Tag a release (for example `graffiti-343-v1.0.0`) on the commit being described, or remove
`date-released`. Optionally add a top-level `CITATION.cff`.

**m16. The archive script's output cannot run `lake build` and lands in the repository.**
`scripts/make_archive.sh`: the archive keeps `lean/lakefile.toml`, whose `defaultTargets` list all 30
libraries, but holds the sources of only one result. So `lake build`, which the archived top-level README
tells the reader to run, refers to roots that do not exist. I did not run Lake on an archive; this is
PLAUSIBLE, not confirmed. The script also writes `<dir>-<sha>.tar.gz` into the repository root (`:26`),
which `.gitignore` does not cover.

*Fix.* Add a small README to the archive that says `lake build <Lib>`. Write the tarball to `${OUT:-.}`
and add `*.tar.gz*` to `.gitignore`.

**m17. The latest CI run is not yet complete for the certificate families.**
For `b49c7fb`, run 46158321797 has 7 of 9 jobs green. The two 2-hour jobs, "Lean kernel check of the
Dirac certificates" and "… Ore certificates", were still in progress when I last checked. The same two
jobs are still in progress for `abf7f9d` (run 46152425290). The last run with every job green is
46140774845 (`1d8f442`). The README does not claim a green run, so this is not a defect yet. Do not
announce or deposit before both runs finish. `4b15fd7` is not pushed and has no run.

## Nits

- **N1.** `.gitignore:12–14` ignores `papers/**/*.aux|log|out`, a directory that no longer exists.
  Change the patterns to `*/paper/*.aux` and so on. Several untracked directories are neither committed nor
  ignored: `kazazi-backbite-conjecture/research-k3/chunks/` and `*/review-lit/`, which appeared in four
  result folders during the audit. Ignore them, or commit them deliberately, so that a `git add -A`
  cannot sweep third-party downloads into a commit.
- **N2.** CI uses `actions/checkout@v4`, `setup-python@v5` and `upload-artifact@v4`, and every job
  prints a Node 20 deprecation annotation. Bump them to the Node 24 majors.
- **N3.** `graffiti-343/README.md:139–140` describes CI but omits the `census 22` step (`ci.yml:105–108`).
  The CI job name "all trees n <= 16" (`ci.yml:96`) omits it too.
- **N4.** `kazazi-backbite-conjecture/README.md:18–24` states the Ore result twice, in two paragraphs.
  Merge them. `:97` uses "I" in a README that is otherwise impersonal.
- **N5.** `kazazi-backbite-conjecture/LEAN_STATUS.md:90` gives `tools/translate.py` 620 lines. It has
  652. `:349`, `:574` and `:628` say `cd math-results/lean`, which assumes the clone's directory name. Write `cd lean`
  from the repository root.
- **N6.** The bibliography format varies between the papers.
  - `graffiti343.tex` gives no DOIs. Its entries are not in alphabetical order (`AHK`, `Jiang` and
    `DLPW09` come after `HYbook`), and the key `AHK` does not match its authors (Alikhani, Fatehi,
    Mynhardt).
  - `liu-psd.tex` cites Liu only as arXiv v1, while `weighted-union-closed.tex` cites the CISS 2024
    version with its DOI. The Liu paper explains why (limitation at `:828`); add the CISS DOI as "not
    consulted".
  - Only the Liu paper cites Lean 4 and Mathlib. Add both to the other three, which depend on them.
- **N7.** No paper states its licence, although `4b15fd7` now puts the papers under CC BY 4.0. Add one
  line to each `\thanks`.
- **N8.** `kazazi-backbite.tex:180` and `:421` mention the Bondy–Chvátal closure without a citation.
- **N9.** Cited Lean names that are module paths, not declarations:
  - `frankl-lean/VERIFICATION.md:140` writes `FranklF.mwf_imp_hw`. The declaration is
    `FranklA.mwf_imp_hw` in `FranklF.lean`.
  - `liu-psd-hypothesis/VERIFICATION.md:160,162` write `LiuHead.Nmn` and `LiuHead.head_pd`, which are
    root-namespace declarations in module `LiuHead`.
  - `docs/TASKS.md:45` writes `KL.Classes` and `KL.ClassesOre`, which are modules.

  Use the real declaration names, or write module paths as file names.
- **N10.** `frankl-lean/notes/PROOF.md:74` uses `python`. Everywhere else the docs say `python3 -I`.
- **N11.** `kazazi-backbite-conjecture/research-k3/graphs/conn9.g6` (2.0 MB) is regenerable with nauty
  `geng -c 9`. The committed binaries total 29 MB, which is acceptable, but this file could be generated
  on demand by `run_tests.sh`.
- **N12.** `liu-psd-hypothesis/referee/liu_code_matrix.py:1` is a "Transcription of Liu's frankl7.m".
  This is fine as a short derivative for verification. Name its source (the arXiv ancillary or code
  link) in the header, and say that Liu's code itself is not redistributed.

## Items checked and found in order

- **Licences.** `LICENSE` (MIT) is present. `graffiti-343/paper/fonts/LICENSE-DejaVu` is present for the
  four committed DejaVu TTFs. `4b15fd7` adds CC BY 4.0. All third-party downloads (`dl/`, `dl-*/`,
  `cache/`) are git-ignored and absent. The `FormalConjecturesFrankl` statement in
  `lean/FranklStatement.lean:107–112` is a one-line restatement with attribution.
- **Secrets and personal data.** I found no tokens, no keys and no e-mail addresses. "Estereg" appears
  only as the public GitHub handle.
- **AI disclosure in papers.** All four papers have a `\thanks` and a limitations section that say AI
  produced the work and that no human has checked it. Graffiti credits the GPT model's contributions
  precisely (`graffiti343.tex:36`, `:433`).
- **External credit.** Gilmer, AHS, Chase–Lovett, Pebody, Sawin, Boppana, Ho, Poonen, Wang, Fritz,
  Gowers, DHH, Chellali–Haynes, levzzz5154, the-arma-of-owl and Kazazi are credited where they are used.
  `already-solved-by-others/README.md:12–18` names who was first, with UTC times.
- **Kazazi counts.** `KLCerts/` and `KLCertsOre/` each hold 84 modules (13.6 MB and 13.2 MB). `L3Cert/`
  holds 46 modules (12.3 MB). The L3 hand-written Lean is 1192 lines, plus 126 generated. These match
  `LEAN_STATUS.md`.
- **Lean hygiene.** `lean_forbidden.py` passes. The latest CI "Lean 4 build and axiom audit" job is green
  for `b49c7fb`.
- **Papers.** All four build with tectonic, with no undefined citation or reference (only underfull-box
  warnings). The Frankl, Graffiti and Kazazi PDFs match their sources exactly.
