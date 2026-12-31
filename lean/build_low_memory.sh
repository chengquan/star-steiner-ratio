#!/usr/bin/env bash
# Builds the files one after the other, in the order of their imports (the order of `roots` in lakefile.toml).
# Never more than one of our files is checked at a time, so 8 GB of free memory are enough.  Plain `lake build` checks
# as many files at once as the processor has cores.
# Use it after `lake exe cache get`.  It can be stopped and started again; finished files are not built twice.
set -eu
cd "$(dirname "$0")"
modules=$(sed -n 's/^roots = \[\(.*\)\].*/\1/p' lakefile.toml | tr -d '",\r')
set -- $modules
i=0
for m in "$@"; do
  i=$((i + 1))
  echo "[$i/$#] $m  $(date +%H:%M)"
  lake build "+$m"
done
lake build
echo "ALL FILES CHECKED"
