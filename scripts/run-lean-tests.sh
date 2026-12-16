#!/usr/bin/env bash

set -euo pipefail

package_root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$package_root"

# A kernel replay that accepts records that it did in a file; the tests' own go to a scratch
# folder, never to the user's cache.
replay_record_dir="$(mktemp -d)"
trap 'rm -rf "$replay_record_dir"' EXIT
export VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD="$replay_record_dir/kernel-replay-checkers.json"

./scripts/lean-low-priority lake test
./scripts/lean-low-priority lake build vbp subverso-extract-mod
./scripts/lean-low-priority lake env bash tests/integration/check_declaration_source.sh
python3 tests/integration/check_source_schema.py
python3 tests/integration/check_lean_run_external_markup.py
python3 tests/integration/check_embedded_asset_cache.py
python3 tests/integration/check_vbp_failure_protocol.py
./scripts/lean-low-priority lake env python3 tests/integration/check_resident_requests.py

# A copy of the project template built alone in an empty directory, with the dependency it
# declares: Lake fetches the pinned packages, so this runs on a local machine and not in CI
# (where `CI` is set). `BP_SKIP_TEMPLATE_STANDALONE=1` leaves it out.
if [[ -z "${CI:-}" && "${BP_SKIP_TEMPLATE_STANDALONE:-}" != "1" ]]; then
  python3 scripts/check_project_template_standalone.py
fi
