#!/bin/bash
for kind in repos issues code; do
  for q in '"2610.05068"' '"backbite" "Kazazi"' '"kazazi_conjecture_7_8"' '"backbite" "Ore"' 'kazazi-backbite'; do
    echo "gh search $kind $q"
    gh search "$kind" "$q" --limit 35 --json url | jq -r '.[].url'
    echo "exit=${PIPESTATUS[0]}"
  done
done
