#!/usr/bin/env bash
# Fails if any Lean source contains a forbidden construct, or if an audited theorem
# depends on an axiom other than propext, Classical.choice, Quot.sound.
set -euo pipefail
cd "$(dirname "$0")/../lean"
# forbidden constructs outside comments and strings (sorry, admit, native_decide,
# implemented_by, unsafe, opaque, @[extern], axiom declarations)
python3 -I ../scripts/lean_forbidden.py . || { echo "FAIL: forbidden construct in Lean code"; exit 1; }
status=0
# Optional filters on the audit files (extended regexes on paths such as ./Kazazi/Audit.lean):
#   HYGIENE_ONLY     audit only matching files;  HYGIENE_EXCLUDE  skip matching files.
files=$(grep -rlE --include='*.lean' --exclude-dir=.lake '^#print axioms' . | sort)
[ -n "${HYGIENE_ONLY:-}" ] && files=$(echo "$files" | grep -E "$HYGIENE_ONLY" || true)
[ -n "${HYGIENE_EXCLUDE:-}" ] && files=$(echo "$files" | grep -vE "$HYGIENE_EXCLUDE" || true)
[ -n "$files" ] || { echo "FAIL: no audit file selected"; exit 1; }
for f in $files; do
  out=$(lake env lean "$f" 2>&1) || { echo "$out"; echo "FAIL: $f does not compile"; status=1; continue; }
  if echo "$out" | grep -q 'sorryAx'; then echo "$out"; echo "FAIL: sorryAx in $f"; status=1; fi
  # Lean wraps long `#print axioms` lines, so join the output before parsing it
  flat=$(echo "$out" | tr '\n' ' ' | tr -s ' ')
  lists=$(echo "$flat" | grep -oE "depends on axioms: \[[^]]*\]" || true)
  extra=$(echo "$lists" | sed 's/.*depends on axioms: \[//; s/\]//' | tr ',' '\n' \
          | sed 's/ //g' | grep -v '^$' | sort -u | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' || true)
  if [ -n "$extra" ]; then echo "FAIL: unexpected axioms in $f: $extra"; status=1; fi
  n=$(echo "$flat" | grep -oE "depends on axioms: \[|does not depend on any axioms" | wc -l)
  echo "ok  $f ($n theorems audited)"
done
exit $status
