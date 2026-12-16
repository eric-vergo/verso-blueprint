#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
# Run with lake env bash after building vbp and subverso-extract-mod.
# This project intentionally lacks a highlighted facet.
set -euo pipefail
root=$PWD
vbp=$root/.lake/build/bin/vbp
verifier=$root/scripts/check_replay_evidence.py
export VERSO_BLUEPRINT_MATH_FONTS=$root/.lake/packages/leantex/fonts/newcomputermodern
unset VERSO_BLUEPRINT_PUBLICATION
export VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD=''
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
tmp=$(cd "$tmp" && pwd -P)
fixture=$tmp/project
mkdir "$fixture"
lean_version=$(lean --version | sed -E 's/.*version ([^, ]+).*/\1/')
sha() { python3 -I -c 'import hashlib, sys; print(hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest())' "$1"; }
leche=$(sha "$(command -v con-leche)")
ron=$(sha "$(command -v con-ron)")
cp lean-toolchain "$fixture"
cd "$fixture"
cat > lakefile.toml <<'TOML'
name = "EvidenceProject"
[[lean_lib]]
name = "Helper"
[[lean_lib]]
name = "Comparator"
globs = ["Comparator.+"]
TOML
echo '{"version":"1.3.0","name":"EvidenceProject","packagesDir":".lake/packages","packages":[]}' > lake-manifest.json
echo 'def helper := True' > Helper.lean
expect=()
for section in First Second; do
  folder=Comparator/$section
  mkdir -p "$folder"
  theorem=Example.${section}Result
  if [[ $section == First ]]; then printf 'import Helper\r\n' > "$folder/Challenge.lean"; fi
  printf -- '-- α < & >\r\ntheorem %s : True := by sorry\r\n\r\n' "$theorem" >> "$folder/Challenge.lean"
  printf 'theorem %s : True := by trivial' "$theorem" > "$folder/Solution.lean"
  cat > "$folder/comparator.json" <<JSON
{"challenge_module":"Comparator.$section.Challenge","solution_module":"Comparator.$section.Solution","theorem_names":["$theorem"],"permitted_axioms":["propext","Classical.choice","Quot.sound"]}
JSON
  echo "import Comparator.$section.Solution" >> imports
  cat imports - > Main.lean <<'LEAN'
import VersoBlueprint
import VersoBlueprint.PreviewManifest
open Verso Genre Manual
#docs (Manual) publicationDoc "Example Publication" :=
:::::::
An example.
:::::::
def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMain publicationDoc.toPart
    (extensionImpls := by exact extension_impls%) (options := args ++ ["--without-html-single"])
    (sideBySide := true)
LEAN
  lake build +Comparator.$section.Solution:olean +Comparator.$section.Challenge:olean
  # Seed valid semantic metadata. A failed facet must still yield plain syntax coloring.
  mkdir -p ".lake/build/highlighted/$folder"
  LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH" LEAN_SRC_PATH="$PWD:${LEAN_SRC_PATH:-}" \
    subverso-extract-mod "Comparator.$section.Solution" ".lake/build/highlighted/$folder/Solution.json"
  out=$tmp/$section
  export VERSO_BLUEPRINT_EVIDENCE_BUILD
  VERSO_BLUEPRINT_EVIDENCE_BUILD=$(python3 -I -c 'import secrets;print(secrets.token_hex(16))')
  flags=()
  if [[ $section == Second ]]; then flags+=(--reproducible); fi
  "$vbp" build --output "$out" "${flags[@]}" 2>&1 | tee "$section.log"
  grep -F "Comparator.$section.Solution: Lake could not highlight the source" "$section.log"
  digest=$(sed -n 's/^Replay evidence SHA-256: //p' "$section.log")
  expect+=(--expect "$section" Comparator.$section.Challenge Comparator.$section.Solution "$theorem")
  site=$out/html-multi
  verify() {
    python3 -I -B "$verifier" "$site" --project "$fixture" \
      --build "$VERSO_BLUEPRINT_EVIDENCE_BUILD" --sha256 "$digest" --lean-version "$lean_version" \
      --con-leche "$leche" --con-ron "$ron" "${expect[@]}"
  }
  verify
  # Check display fidelity separately from the authenticated receipt.
  python3 -I - "$site" "$folder" <<'PY'
from html.parser import HTMLParser
from pathlib import Path
import sys

class Code(HTMLParser):
    def __init__(self):
        super().__init__()
        self.sources = []
        self.reading = False
        self.notes = 0

    def handle_starttag(self, tag, attrs):
        classes = (dict(attrs).get("class") or "").split()
        if "bp_comparator_plain_note" in classes:
            self.notes += 1
        if "bp_comparator_source" in classes or "bp_comparator_config" in classes:
            self.sources.append("")
            self.reading = True
        if self.reading:
            assert "data-verso-hover" not in dict(attrs)

    def handle_endtag(self, tag):
        if tag == "code":
            self.reading = False

    def handle_data(self, data):
        if self.reading:
            self.sources[-1] += data

site, folder = map(Path, sys.argv[1:])
parser = Code()
parser.feed((site / folder / "index.html").read_text(encoding="utf8"))
parser.close()
assert parser.notes == 2 and len(parser.sources) == 3
for text, file in zip(parser.sources, ["Challenge.lean", "Solution.lean", "comparator.json"]):
    assert text.encode() == (folder / file).read_bytes(), (file, repr(text))
PY
  for page in Project-Stats Comparator "$folder"; do
    file=$site/$page/index.html
    cp "$file" "$tmp/saved"
    printf 'changed' >> "$file"
    if verify; then exit 1; fi
    mv "$tmp/saved" "$file"
  done
  verify
  if [[ $section == Second ]]; then
    # Keep the successful challenge artifacts and receipt, then break only an import.
    cp "$site/replay-evidence.json" "$tmp/accepted.json"
    mv Helper.lean "$tmp/Helper.lean"
    for mode in evidence publication; do
      cp "$tmp/accepted.json" "$site/replay-evidence.json"
      test "$(sha "$site/replay-evidence.json")" = "$digest"
      (
        if [[ $mode == publication ]]; then
          unset VERSO_BLUEPRINT_EVIDENCE_BUILD
          export VERSO_BLUEPRINT_PUBLICATION=1
        fi
        if "$vbp" build --output "$out" > "$mode.log" 2>&1; then exit 1; fi
        grep -F "Comparator.First.Challenge did not build" "$mode.log"
        if grep -F 'Replay evidence SHA-256:' "$mode.log"; then exit 1; fi
        test ! -e "$site/replay-evidence.json"
      )
    done
    # The local replay worker must keep the unaffected result and reject stale artifacts.
    env -u VERSO_BLUEPRINT_EVIDENCE_BUILD python3 -I - "$vbp" "$(lean --print-prefix)" <<'PYWORKER'
import json
from pathlib import Path
import subprocess
import sys

root = Path.cwd()
modules = []
for name in ("First", "Second"):
    modules.append(dict(name=name, challengeModule=f"Comparator.{name}.Challenge",
                        solutionModule=f"Comparator.{name}.Solution", definitionNames=[],
                        theoremNames=[f"Example.{name}Result"], configFile=f"Comparator/{name}/comparator.json",
                        permittedAxioms=["propext", "Classical.choice", "Quot.sound"]))
request = dict(sysroot=sys.argv[2], searchPath=[str(root / ".lake/build/lib/lean")],
               projectDirs=[str(root)], targets=[], root=str(root), challenges=modules,
               layout=dict(projectRoot=".", libraryDirs=[".lake/build/lib/lean"], sourceDirs=["."]),
               exportFile=str(root / "worker.ndjson"), limitMs=30000)
Path("request.json").write_text(json.dumps(request))
subprocess.run([sys.argv[1], "--kernel-replay-worker", "request.json", "reply.json"], check=True)
first, second = json.loads(Path("reply.json").read_text())["headlines"]
assert first["name"] == "First" and first["unavailable"], first
assert not any(t["conditionsMet"] for t in first["theorems"]), first
assert second["name"] == "Second" and second["theorems"][0]["conditionsMet"], second
PYWORKER
    mv "$tmp/Helper.lean" Helper.lean
    VERSO_BLUEPRINT_EVIDENCE_BUILD=$(python3 -I -c 'import secrets;print(secrets.token_hex(16))')
    "$vbp" build --output "$out" "${flags[@]}" 2>&1 | tee restored.log
    digest=$(sed -n 's/^Replay evidence SHA-256: //p' restored.log)
    verify
  fi
  if "$vbp" build --output "$out" --no-kernel-replay; then exit 1; fi
  test ! -e "$site/replay-evidence.json"
done
