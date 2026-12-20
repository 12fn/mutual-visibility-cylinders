#!/usr/bin/env bash
set -euo pipefail
if [[ -n ${FC:-} ]]; then FC=$(cd "$FC" && pwd); fi
cd "$(dirname "$0")"
source ./env.sh
# Only read the prebuilt packages under FC. Compile each local module from source.
runner=(taskset -c "${CYL_CPUS:-0-1}" lean)
"${runner[@]}" --version
modules=(Grid Model Upper Order Layout Main Check Small Reject Complete Walk Graph)
for m in "${modules[@]}"; do
  echo "Checking $m.lean"
  if grep -Enw 'sorry|admit|native_decide|axiom|implemented_by|extern' "$m.lean"; then
    exit 1
  fi
  "${runner[@]}" -o "$m.olean" "$m.lean"
done
