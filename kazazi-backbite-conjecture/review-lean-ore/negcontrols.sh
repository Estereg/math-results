#!/usr/bin/env bash
# Negative controls on copies of KLCertsOre/K04 (scratch namespaces, deleted afterwards).
set -u
export PATH=$HOME/.elan/bin:$PATH
# LEAN_WRAP: optional command prefix for every Lean process (a lock, a memory cap)
HERE=$(cd "$(dirname "$0")" && pwd); cd "$HERE/../../lean"
SRC=Kazazi/KLCertsOre/K04.lean
mk() { # name sed-expr
  sed -e "s/Kazazi\.KLCertsOre\.K04/KazaziOreReviewNeg.$1/g" -e "$2" "$SRC" > "$HERE/Neg_$1.lean"
  if cmp -s <(sed "s/Kazazi\.KLCertsOre\.K04/KazaziOreReviewNeg.$1/g" "$SRC") "$HERE/Neg_$1.lean"; then echo "$1: (unmodified copy)"; else echo "$1: diff:"; diff <(sed "s/Kazazi\.KLCertsOre\.K04/KazaziOreReviewNeg.$1/g" "$SRC") "$HERE/Neg_$1.lean" | cut -c1-200 | head -4; fi
  t0=$(date +%s)
  out=$(${LEAN_WRAP:-} lake env lean "$HERE/Neg_$1.lean" 2>&1); rc=$?
  echo "$1: exit $rc ($(( $(date +%s)-t0 ))s)"; echo "$out" | grep -A2 "error" | cut -c1-220 | head -8
  rm -f "$HERE/Neg_$1.lean"
}
mk pos 's/^$//'
mk move 's/^def c2 : Cert := (.leaf \[.bb false 3,/def c2 : Cert := (.leaf [.bb false 4,/'
mk flip 's/^def c0 : Cert := (.leaf \[.bb true 3,/def c0 : Cert := (.leaf [.bb false 3,/'
mk split_same 's/(7,false)\] (0,false) (7,true)/(7,false)] (0,false) (0,true)/'
mk split_other 's/(7,false)\] (0,false) (7,true)/(7,false)] (0,false) (6,false)/'
mk split_arr 's/split \[(0,false),(1,false),(2,false)/split [(1,false),(0,false),(2,false)/'
ls "$HERE"/Neg_* 2>/dev/null || echo "copies deleted"
