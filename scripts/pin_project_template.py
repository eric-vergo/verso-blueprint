# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude (Anthropic)

"""Move the project template's pin of this package to a commit, and check the pin rule.

The template (`project_template/`) requires this repository at one commit. A project made from
it compiles and serves what that commit holds under `PINNED_PATHS`. The rule
(`check_pin`): the pinned commit is an ancestor of the commit under test, and no path under
`PINNED_PATHS` differs between the two, so a template project never gets code older than the
checkout describes.

A change under `PINNED_PATHS` therefore takes two pull requests, since a commit cannot pin
itself. First the change: its head breaks the rule (the harness test
`test_project_template_pin.py` says so, naming the files), which is expected and the only check
it may fail. Then, once it is merged, a pull request made with this script that moves the pin to
the merge commit, after which the rule holds again:

    python3 scripts/pin_project_template.py <merge commit>

It rewrites the commit in `project_template/lakefile.lean` and the `VersoBlueprint` entry of
`project_template/lake-manifest.json`, and copies into that manifest the revisions the root
manifest pins at that commit for the packages it lists. Then run
`scripts/check_project_template_standalone.py` before opening the pull request.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

PACKAGE_ROOT = Path(__file__).resolve().parents[1]
TEMPLATE_ROOT = PACKAGE_ROOT / "project_template"

# What a project made from the template compiles or serves from this package: the library, the
# page assets and the `vbp` tool (all under `src/`), the static scripts, the package's own
# configuration and dependency pins, and its license.
PINNED_PATHS = (
    "src",
    "static-web",
    "lakefile.lean",
    "lake-manifest.json",
    "lean-toolchain",
    "LICENSE",
    "NOTICE",
)

PREFIX = "[pin-project-template]"
COMMIT = re.compile(r"[0-9a-f]{40}")
REQUIRE = re.compile(
    r'^(?P<head>require\s+VersoBlueprint\s+from\s+git\s+"[^"]+"\s*@\s*")(?P<rev>[^"]+)(?P<tail>"\s*)$',
    re.MULTILINE,
)


def git(*args: str, root: Path = PACKAGE_ROOT) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["git", *args], cwd=root, text=True, capture_output=True)


def pinned_commit(template: Path = TEMPLATE_ROOT) -> str:
    """The commit the template's lakefile pins this package at."""
    text = (template / "lakefile.lean").read_text(encoding="utf-8")
    match = REQUIRE.search(text)
    if match is None or not COMMIT.fullmatch(match.group("rev")):
        raise SystemExit(f"{PREFIX} the template's lakefile does not pin VersoBlueprint at a commit")
    return match.group("rev")


def check_pin(pin: str, head: str = "HEAD", root: Path = PACKAGE_ROOT) -> list[str]:
    """The ways `pin` breaks the rule for the commit `head`; empty when it holds."""
    problems = []
    if git("cat-file", "-e", f"{pin}^{{commit}}", root=root).returncode != 0:
        return [f"the pinned commit {pin} is not in this clone"]
    if git("merge-base", "--is-ancestor", pin, head, root=root).returncode != 0:
        problems.append(f"the pinned commit {pin} is not an ancestor of {head}")
    diff = git("diff", "--name-only", pin, head, "--", *PINNED_PATHS, root=root)
    if diff.returncode != 0:
        problems.append(f"git diff failed: {diff.stderr.strip()}")
    changed = [line for line in diff.stdout.splitlines() if line]
    if changed:
        problems.append(
            f"{len(changed)} file(s) under the pinned paths differ between {pin} and {head}: "
            + ", ".join(changed[:10])
        )
    return problems


def move_pin(commit: str, template: Path = TEMPLATE_ROOT, root: Path = PACKAGE_ROOT) -> None:
    """Pin the template at `commit`: its lakefile, and its manifest's entries for this package
    and for the packages the root manifest pins at `commit`."""
    lakefile = template / "lakefile.lean"
    text = lakefile.read_text(encoding="utf-8")
    if REQUIRE.search(text) is None:
        raise SystemExit(f"{PREFIX} the template's lakefile does not require VersoBlueprint from Git")
    lakefile.write_text(
        REQUIRE.sub(lambda m: m.group("head") + commit + m.group("tail"), text, count=1),
        encoding="utf-8",
    )
    shown = git("show", f"{commit}:lake-manifest.json", root=root)
    if shown.returncode != 0:
        raise SystemExit(f"{PREFIX} no root manifest at {commit}: {shown.stderr.strip()}")
    root_entries = {entry["name"]: entry for entry in json.loads(shown.stdout)["packages"]}
    manifest_path = template / "lake-manifest.json"
    text = manifest_path.read_text(encoding="utf-8")
    # the file keeps Lake's layout: each changed value is replaced in place
    replacements = []
    for entry in json.loads(text)["packages"]:
        wanted = (
            {"rev": commit, "inputRev": commit}
            if entry["name"] == "VersoBlueprint"
            else {key: root_entries[entry["name"]][key] for key in ("url", "rev", "inputRev")
                  if entry["name"] in root_entries and key in root_entries[entry["name"]]}
        )
        for key, value in wanted.items():
            if entry.get(key) != value:
                replacements.append((f'"{key}": {json.dumps(entry.get(key))}', f'"{key}": {json.dumps(value)}'))
    for old, new in replacements:
        if text.count(old) != 1:
            raise SystemExit(f"{PREFIX} cannot place {new} in the manifest: {old} occurs {text.count(old)} times")
        text = text.replace(old, new)
    manifest_path.write_text(text, encoding="utf-8")

def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("commit", nargs="?", help="The commit to pin; without it, check the pin.")
    args = parser.parse_args()
    if args.commit is not None:
        if not COMMIT.fullmatch(args.commit):
            raise SystemExit(f"{PREFIX} give the full 40-digit commit")
        move_pin(args.commit)
        print(f"{PREFIX} pinned the template at {args.commit}")
    problems = check_pin(pinned_commit())
    for problem in problems:
        print(f"{PREFIX} {problem}", file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
