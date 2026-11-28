#!/usr/bin/env bash
# Build a self-contained, reproducible archive of one result from a pinned commit.
#
#   scripts/make_archive.sh <result-dir> [<commit>]   e.g.  scripts/make_archive.sh graffiti-343 HEAD
#
# The archive contains the result directory plus everything needed to re-check it:
# the Lean project (lakefile, manifest, toolchain, the result's Lean sources and every
# library they import), the hygiene scripts, the licence and the top-level README.
# It is produced with `git archive`, so it holds exactly the committed files.
set -euo pipefail
dir=${1:?usage: make_archive.sh <result-dir> [<commit>]}
rev=${2:-HEAD}
cd "$(git rev-parse --show-toplevel)"
sha=$(git rev-parse --short=12 "$rev")
case "$dir" in
  graffiti-343)               lean=(lean/Graffiti343.lean lean/Graffiti343) ;;
  kazazi-backbite-conjecture) lean=(lean/Kazazi.lean lean/Kazazi) ;;
  liu-psd-hypothesis)         lean=(lean/Liu.lean lean/Liu lean/LiuHead.lean) ;;
  frankl-lean)                lean=(lean/Frankl*.lean lean/EntIneq.lean lean/Sharp1.lean lean/Audit*.lean lean/Referee*.lean lean/Sanity.lean) ;;
  *) echo "unknown result directory: $dir" >&2; exit 1 ;;
esac
paths=("$dir" lean/lakefile.toml lean/lake-manifest.json lean/lean-toolchain scripts LICENSE README.md .github)
for p in "${lean[@]}"; do
  for q in $(git ls-tree -r --name-only "$rev" -- "$p"); do paths+=("$q"); done
done
out="$dir-$sha.tar.gz"
git archive --format=tar.gz --prefix="$dir-$sha/" -o "$out" "$rev" -- "${paths[@]}"
sha256sum "$out" | tee "$out.sha256"
echo "wrote $out from commit $(git rev-parse "$rev")"
