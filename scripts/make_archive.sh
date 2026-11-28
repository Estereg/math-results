#!/usr/bin/env bash
# Build a self-contained, reproducible archive of one result from a pinned commit.
#
#   scripts/make_archive.sh <result-dir> [<commit>]   e.g.  scripts/make_archive.sh graffiti-343 HEAD
#
# The archive contains the result directory plus everything needed to re-check it:
# the Lean project (lakefile, manifest, toolchain, the result's Lean sources and every
# library they import), the hygiene scripts, the licence and the top-level README.
# It is produced with `git archive`, so it holds exactly the committed files, plus a generated
# ARCHIVE.md that says which Lake targets to build (a plain `lake build` names every library of the
# repository, and the archive holds only one result's sources).
# The tarball and its .sha256 go to $OUT (default: the current directory).
set -euo pipefail
dir=${1:?usage: make_archive.sh <result-dir> [<commit>]}
rev=${2:-HEAD}
cd "$(git rev-parse --show-toplevel)"
sha=$(git rev-parse --short=12 "$rev")
case "$dir" in
  graffiti-343)               lean=(lean/Graffiti343.lean lean/Graffiti343); build="lake build Graffiti343" ;;
  kazazi-backbite-conjecture) lean=(lean/Kazazi.lean lean/Kazazi); build="see kazazi-backbite-conjecture/README.md (the certificate modules are built one at a time)" ;;
  liu-psd-hypothesis)         lean=(lean/Liu.lean lean/Liu lean/LiuHead.lean); build="lake build LiuHead Liu" ;;
  frankl-lean)                lean=(lean/Frankl*.lean lean/EntIneq.lean lean/Sharp1.lean lean/Audit*.lean lean/Referee*.lean lean/Sanity.lean)
                              build="lake build $(sed -n 's/^defaultTargets = \[\(.*\)\]/\1/p' lean/lakefile.toml | tr -d '",' | tr ' ' '\n' | grep -E '^(Frankl|EntIneq|Sharp1)' | tr '\n' ' ')" ;;
  *) echo "unknown result directory: $dir" >&2; exit 1 ;;
esac
paths=("$dir" lean/lakefile.toml lean/lake-manifest.json lean/lean-toolchain scripts LICENSE LICENSE-CC-BY-4.0 README.md .github)
for p in "${lean[@]}"; do
  for q in $(git ls-tree -r --name-only "$rev" -- "$p"); do paths+=("$q"); done
done
note="# Archive of $dir at commit $(git rev-parse "$rev")

This archive holds one result of the math-results repository. The top-level README.md describes the
whole repository; only $dir/ and its Lean sources are included here. In lean/, a plain \`lake build\`
would try to build the libraries of every result, whose sources are not here. Build this result's
libraries instead:

    cd lean && lake exe cache get && $build
"
mkdir -p "${OUT:-.}"
out="${OUT:-.}/$dir-$sha.tar.gz"
git archive --format=tar.gz --prefix="$dir-$sha/" --add-virtual-file="$dir-$sha/ARCHIVE.md:$note" -o "$out" "$rev" -- "${paths[@]}"
sha256sum "$out" | tee "$out.sha256"
echo "wrote $out from commit $(git rev-parse "$rev")"
