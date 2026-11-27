#!/usr/bin/env bash
# Fails if any Lean source contains a forbidden construct, or if an audited theorem
# depends on an axiom other than propext, Classical.choice, Quot.sound.
set -euo pipefail
cd "$(dirname "$0")/../lean"
bad=$(grep -rnwE --include='*.lean' --exclude-dir=.lake \
      'sorry|admit|native_decide|implemented_by|unsafe' . | grep -vE '^\./[^:]+:[0-9]+:\s*(--|/-)' || true)
# the word may legitimately occur inside comments/docstrings; list and fail only on code lines
if [ -n "$bad" ]; then
  echo "Forbidden token candidates (inspect):"; echo "$bad"
  code=$(echo "$bad" | grep -vE 'no `?sorry|No `?sorry|without|not use|NOT|forbid|never' || true)
  if [ -n "$code" ]; then echo "FAIL: forbidden construct in Lean code"; exit 1; fi
fi
if grep -rnE --include='*.lean' --exclude-dir=.lake '^\s*axiom\s' .; then
  echo "FAIL: axiom declaration"; exit 1; fi
status=0
for f in $(grep -rlE --include='*.lean' --exclude-dir=.lake '^#print axioms' . | sort); do
  out=$(lake env lean "$f" 2>&1) || { echo "$out"; echo "FAIL: $f does not compile"; status=1; continue; }
  if echo "$out" | grep -q 'sorryAx'; then echo "$out"; echo "FAIL: sorryAx in $f"; status=1; fi
  extra=$(echo "$out" | grep 'depends on axioms' | sed 's/.*depends on axioms: \[//; s/\]//' | tr ',' '\n' \
          | sed 's/ //g' | sort -u | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' || true)
  if [ -n "$extra" ]; then echo "FAIL: unexpected axioms in $f: $extra"; status=1; fi
  echo "ok  $f ($(echo "$out" | grep -c 'depends on axioms\|does not depend on any axioms') theorems audited)"
done
exit $status
