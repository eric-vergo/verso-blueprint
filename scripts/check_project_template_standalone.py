# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude (Anthropic)

"""Build a copy of `project_template` as a new repository would: alone in an empty directory.

Unlike `check_project_template_fresh_repo.py`, the copy keeps the dependency that the template
declares: nothing is rewritten to this checkout, and nothing beside the copy can be found through
a relative path. Lake fetches every package at the revision the template's manifest pins, and the
check then requires the `VersoBlueprint` package it resolved to be that repository at that commit.

`--local-clone NAME=PATH` places a package from a local Git repository instead of fetching it: it
is cloned from `PATH`, checked out at the pinned revision and given the pinned URL as its origin,
which is what Lake would have fetched. The `VersoBlueprint` package itself is always fetched.
"""

from __future__ import annotations

import argparse
import json
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

PACKAGE_ROOT = Path(__file__).resolve().parents[1]
TEMPLATE_ROOT = PACKAGE_ROOT / "project_template"

if str(PACKAGE_ROOT) not in sys.path:
    sys.path.insert(0, str(PACKAGE_ROOT))

from scripts.blueprint_harness_utils import lean_low_priority_command, use_private_replay_record

PREFIX = "[project-template-standalone]"
REQUIRE_PATTERN = re.compile(
    r'^require\s+VersoBlueprint\s+from\s+git\s+"(?P<url>[^"]+)"\s*@\s*"(?P<rev>[^"]+)"\s*$',
    re.MULTILINE,
)


def run(command: list[str], *, cwd: Path, capture: bool = False) -> str:
    print(f"{PREFIX} $ {shlex.join(command)}", flush=True)
    stdout = subprocess.PIPE if capture else None
    return subprocess.run(command, cwd=cwd, check=True, text=True, stdout=stdout).stdout or ""


def template_pin(project_dir: Path) -> tuple[str, str]:
    """The `VersoBlueprint` URL and commit that the project's lakefile and manifest pin.

    Fails unless both name the same Git repository at the same full commit."""
    text = (project_dir / "lakefile.lean").read_text(encoding="utf-8")
    matches = list(REQUIRE_PATTERN.finditer(text))
    if len(matches) != 1:
        raise SystemExit(f"{PREFIX} the lakefile must require VersoBlueprint once, from Git at a commit")
    url, rev = matches[0].group("url"), matches[0].group("rev")
    if not re.fullmatch(r"[0-9a-f]{40}", rev):
        raise SystemExit(f"{PREFIX} the lakefile pins VersoBlueprint at {rev!r}, not at a full commit")
    manifest = json.loads((project_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    entries = [entry for entry in manifest["packages"] if entry["name"] == "VersoBlueprint"]
    if len(entries) != 1:
        raise SystemExit(f"{PREFIX} the manifest must list VersoBlueprint once")
    entry = entries[0]
    if (entry.get("type"), entry.get("url"), entry.get("rev")) != ("git", url, rev):
        raise SystemExit(
            f"{PREFIX} the manifest's VersoBlueprint entry ({entry.get('type')} "
            f"{entry.get('url') or entry.get('dir')} {entry.get('rev')}) is not the lakefile's "
            f"({url} {rev})"
        )
    paths = [entry["name"] for entry in manifest["packages"] if entry.get("type") == "path"]
    if paths:
        raise SystemExit(f"{PREFIX} the manifest takes packages from paths: {', '.join(paths)}")
    return url, rev


def place_local_clone(project_dir: Path, name: str, source: Path) -> None:
    manifest = json.loads((project_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    entry = next((e for e in manifest["packages"] if e["name"] == name), None)
    if entry is None or entry.get("type") != "git":
        raise SystemExit(f"{PREFIX} the manifest has no Git package {name!r}")
    if name == "VersoBlueprint":
        raise SystemExit(f"{PREFIX} VersoBlueprint is always fetched")
    destination = project_dir / manifest.get("packagesDir", ".lake/packages") / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    run(["git", "clone", "--quiet", "--no-checkout", str(source), str(destination)], cwd=project_dir)
    run(["git", "-C", str(destination), "checkout", "--quiet", "--detach", entry["rev"]], cwd=project_dir)
    run(["git", "-C", str(destination), "remote", "set-url", "origin", entry["url"]], cwd=project_dir)


def main() -> int:
    use_private_replay_record()
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--local-clone",
        action="append",
        default=[],
        metavar="NAME=PATH",
        help="Place the package NAME from the local Git repository PATH instead of fetching it.",
    )
    parser.add_argument(
        "--keep",
        default=None,
        help="Build in this new directory, and keep it, instead of a temporary one.",
    )
    args = parser.parse_args()

    with tempfile.TemporaryDirectory(prefix="verso-blueprint-template-standalone-") as tmp:
        parent = Path(args.keep) if args.keep is not None else Path(tmp)
        parent.mkdir(parents=True, exist_ok=True)
        if any(parent.iterdir()):
            raise SystemExit(f"{PREFIX} {parent} is not empty")
        project_dir = parent / "project"
        shutil.copytree(TEMPLATE_ROOT, project_dir, ignore=shutil.ignore_patterns(".lake", "_out"))
        url, rev = template_pin(project_dir)
        print(f"{PREFIX} VersoBlueprint is pinned to {url} at {rev}", flush=True)
        for item in args.local_clone:
            name, _, source = item.partition("=")
            place_local_clone(project_dir, name, Path(source).resolve())

        run(lean_low_priority_command(PACKAGE_ROOT, "lake", "build"), cwd=project_dir)
        run(lean_low_priority_command(PACKAGE_ROOT, "bash", "./scripts/ci-pages.sh"), cwd=project_dir)

        resolved = project_dir / ".lake" / "packages" / "VersoBlueprint"
        origin = run(["git", "-C", str(resolved), "remote", "get-url", "origin"], cwd=project_dir, capture=True).strip()
        head = run(["git", "-C", str(resolved), "rev-parse", "HEAD"], cwd=project_dir, capture=True).strip()
        if origin.removesuffix(".git") != url.removesuffix(".git") or head != rev:
            raise SystemExit(f"{PREFIX} Lake resolved VersoBlueprint to {origin} at {head}, not {url} at {rev}")
        if not (project_dir / "_out" / "site" / "html-multi" / "index.html").is_file():
            raise SystemExit(f"{PREFIX} no site was generated")
        print(f"{PREFIX} built the site with VersoBlueprint from {origin} at {head}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
