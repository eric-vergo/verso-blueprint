# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude (Anthropic), GPT-6.3 Astra (OpenAI)

"""Build a copy of `project_template` as a new repository would: alone in an empty directory.

Unlike `check_project_template_fresh_repo.py`, the copy keeps the dependency that the template
declares: nothing is rewritten to this checkout, and nothing beside the copy can be found through
a relative path. Lake fetches every package at the revision the template's manifest pins, and the
check then requires the `VersoBlueprint` package it resolved to be that repository at that commit.

`--local-clone NAME=PATH` places a package from a local Git repository instead of fetching it: it
is cloned from `PATH`, checked out at the pinned revision and given the pinned URL as its origin,
which is what Lake would have fetched. In build mode Lake always fetches VersoBlueprint.

`--offline-stage --keep DIR` only stages the committed template and Git sources at DIR/project.
Pass --local-clone NAME=PATH for each other package, using Lake folder names without guillemets.
Each repository must already have the pinned commit and matching origin. The template pin must
match this checkout's committed generator inputs. This mode runs no Lake command or native test.
Use a separate network-isolated build to verify native compilation and site generation.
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
from scripts.pin_project_template import check_pin, entries, git, git_env, verify_lock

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


def read_git(root: Path, *args: str) -> str:
    """Run a local Git command and refuse incomplete sources."""
    result = git(*args, root=root)
    if result.returncode:
        raise SystemExit(f"{PREFIX} {root}: {result.stderr.strip()}")
    return result.stdout.strip()


def stage_package(source: Path, destination: Path, entry: dict) -> None:
    """Copy just the pinned commit and tree into an independent shallow repository."""
    url, rev = entry["url"], entry["rev"]
    if not (source / ".git").exists():
        raise SystemExit(f"{PREFIX} missing local repository {source}")
    origin = read_git(source, "config", "--local", "--get-all", "remote.origin.url")
    if (origin.removesuffix(".git") != url.removesuffix(".git")
            or read_git(source, "remote", "get-url", "--all", "origin") != origin):
        raise SystemExit(f"{PREFIX} {source}: origin differs from {url}")
    if read_git(source, "cat-file", "-t", rev) != "commit":
        raise SystemExit(f"{PREFIX} expected commit {rev}")
    # Use an explicit object list. No clone transport, alternate object store, cached worktree,
    # replacement ref, or build directory from the source survives in the staged repository.
    tree = read_git(source, "rev-parse", f"{rev}^{{tree}}")
    objects = read_git(source, "ls-tree", "-rt", "--format=%(objectname)", rev)
    destination.mkdir(parents=True)
    read_git(destination, "init", "-q", "--template=")
    (destination / ".git/shallow").write_text(rev + "\n", encoding="ascii")
    with tempfile.TemporaryFile() as pack:
        subprocess.run(["git", "pack-objects", "--stdout"], cwd=source, env=git_env(),
                       input=f"{rev}\n{tree}\n{objects}\n".encode("ascii"), stdout=pack, check=True)
        pack.seek(0)
        subprocess.run(["git", "index-pack", "--stdin", "--strict"], cwd=destination, env=git_env(),
                       stdin=pack, stdout=subprocess.DEVNULL, check=True)
    read_git(destination, "fsck", "--strict", "--no-dangling", rev)
    read_git(destination, "remote", "add", "origin", url)
    read_git(destination, "checkout", "-q", "--detach", rev)
    if (read_git(destination, "rev-parse", "HEAD") != rev
            or read_git(destination, "remote", "get-url", "origin") != url
            or read_git(destination, "status", "--porcelain", "--ignored")
            or (destination / ".lake").exists()
            or (destination / entry["configFile"]).is_symlink()
            or not (destination / entry["configFile"]).is_file()):
        raise SystemExit(f"{PREFIX} incomplete checkout of {entry['name']} at {rev}")


def offline_stage(root: Path, project: Path, sources: list[str]) -> None:
    """Stage the committed template and its complete Git lock without executing project code."""
    head = read_git(root, "rev-parse", "HEAD")
    # Ignore untracked state, including ignored caches. Refuse local changes to tracked inputs.
    template = root / "project_template"
    files = read_git(root, "ls-tree", "-rz", head, "--", "project_template")
    if not files:
        raise SystemExit(f"{PREFIX} no committed template")
    project.mkdir()
    for record in files.rstrip("\0").split("\0"):
        meta, name = record.split("\t", 1)
        mode, _, oid = meta.split()
        relative = Path(name).relative_to("project_template")
        if mode not in ("100644", "100755") or any(p in (".lake", "_out", ".git") for p in relative.parts):
            raise SystemExit(f"{PREFIX} unsupported template input {name}")
        content = subprocess.check_output(["git", "cat-file", "blob", oid], cwd=root, env=git_env())
        original = template / relative
        if original.is_symlink() or original.read_bytes() != content:
            raise SystemExit(f"{PREFIX} uncommitted template input {name}")
        target = project / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(content)
        target.chmod(int(mode, 8) & 0o777)
    verify_lock(project, root)
    _, pin = template_pin(project)
    problems = check_pin(pin, head=head, root=root)
    if problems:
        raise SystemExit(f"{PREFIX} {'; '.join(problems)}")
    packages = entries((project / "lake-manifest.json").read_text(encoding="utf-8"), "ProjectTemplate")
    folders = {name.strip("«»"): e for name, e in packages.items()}
    locations = {"VersoBlueprint": root}
    for item in sources:
        name, _, path = item.partition("=")
        if name in locations or name not in folders or not path:
            raise SystemExit(f"{PREFIX} duplicate or invalid local source {item!r}")
        locations[name] = Path(path).resolve(strict=True)
    if missing := folders.keys() - locations.keys():
        raise SystemExit(f"{PREFIX} missing local sources: {sorted(missing)}")
    for name, entry in folders.items():
        stage_package(locations[name], project / ".lake/packages" / name, entry)
    print(f"{PREFIX} staged {len(folders)} packages from template {head}, "
          f"VersoBlueprint {pin}. Native build not run.")


def main() -> int:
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
    parser.add_argument("--offline-stage", action="store_true",
                        help="Stage committed sources only. Requires --keep and every dependency "
                             "via --local-clone except VersoBlueprint. Native build not run.")
    args = parser.parse_args()
    if args.offline_stage:
        if not args.keep:
            parser.error("--offline-stage requires --keep DIR")
        parent = Path(args.keep).resolve()
        parent.mkdir(parents=True, exist_ok=True)
        if any(parent.iterdir()):
            parser.error(f"{parent} is not empty")
        with tempfile.TemporaryDirectory(dir=parent) as tmp:
            staged = Path(tmp) / "project"
            offline_stage(PACKAGE_ROOT, staged, args.local_clone)
            staged.rename(parent / "project")
        print(f"{PREFIX} sources available at {parent / 'project'}")
        return 0

    use_private_replay_record()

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
