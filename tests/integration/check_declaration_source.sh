#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
# Run from the package root under lake env after building subverso-extract-mod
# and VersoBlueprint.Informal.ExternalCode.

set -euo pipefail
fixture="$(mktemp -d)"
trap 'rm -rf "$fixture"' EXIT
fixture="$(cd "$fixture" && pwd -P)"
cp lean-toolchain "$fixture"
export LEAN_SRC_PATH="$fixture:${LEAN_SRC_PATH:-}" LEAN_PATH="$fixture:$LEAN_PATH"
for value in 42 73; do
  cat > "$fixture/Fixture.lean" <<LEAN
namespace Example
def α := $value
structure Box where
  val : Nat
instance : Inhabited Box := ⟨⟨0⟩⟩
end Example
LEAN
  lean -R "$fixture" -o "$fixture/Fixture.olean" "$fixture/Fixture.lean"
  subverso-extract-mod Fixture "$fixture/$value.json"
  cp "$fixture/Fixture.lean" "$fixture/$value.source"
done
# Lake's result and the files it leaves behind can change independently.
cat > "$fixture/lake" <<'LAKE'
#!/bin/sh
[ "$*" = 'build +Fixture:highlighted' ] || exit 2
exit "$(cat result)"
LAKE
chmod +x "$fixture/lake"
for mode in 0 1; do
  LAKE="$fixture/lake" VERSO_BLUEPRINT_PUBLICATION="$mode" \
    lean --run tests/DeclarationSourceMain.lean "$fixture" "$mode"
done
# An evidence request implies strict declaration checks even without the source flag.
export LAKE="$fixture/lake" VERSO_BLUEPRINT_EVIDENCE_BUILD=0123456789abcdef0123456789abcdef
unset VERSO_BLUEPRINT_PUBLICATION
lean --run tests/DeclarationSourceMain.lean "$fixture" 1
if VERSO_BLUEPRINT_PUBLICATION=0 lean --run tests/DeclarationSourceMain.lean "$fixture" 0 \
    >"$fixture/conflict" 2>&1; then
  echo "Accepted conflicting publication options" >&2
  exit 1
fi
grep -q 'conflicts with' "$fixture/conflict"
