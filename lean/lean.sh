#!/bin/sh
# usage: FC=/path/to/project ./lean.sh FILE.lean
# Compiles one file against the prebuilt Mathlib of the Lean project in FC. Nothing is built or changed there.
set -eu
: "${FC:?set FC to a Lean 4.33.1 project directory with a built Mathlib in .lake/packages}"
ELAN_TOOLCHAIN=$(cat "$FC/lean-toolchain")
LEAN_PATH=
for p in "$FC"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH${LEAN_PATH:+:}$p"; done
PATH="$HOME/.elan/bin:$PATH"
export PATH ELAN_TOOLCHAIN LEAN_PATH
exec nice lean "$@"
