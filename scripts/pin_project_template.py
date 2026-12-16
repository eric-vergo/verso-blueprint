# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude (Anthropic), GPT-6.3 Astra (OpenAI)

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
import os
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
    r'^(?P<head>require\s+VersoBlueprint\s+from\s+git\s+"(?P<url>[^"]+)"\s*@\s*")(?P<rev>[^"]+)(?P<tail>"\s*)$',
    re.MULTILINE,
)


# The supported lakefiles declare all dependencies in one-line Git requirements before
# the package command. Parse only this limited syntax. Never elaborate a lakefile here.
DIRECT = re.compile(
    r'require[ \t]+(?P<name>[A-Za-z_][A-Za-z0-9_]*|«[A-Za-z0-9_][A-Za-z0-9_-]*»)'
    r'[ \t]+from[ \t]+git[ \t]+"(?P<url>https://[\w.-]+/[\w.-]+/[\w.-]+)"'
    r'[ \t]*@[ \t]*"(?P<rev>[A-Za-z0-9_./-]+)"[ \t]*'
)


def requirements(text: str, project: str) -> dict[str, tuple[str, str]]:
    """Read literal Git dependencies, rejecting unknown syntax in the dependency section."""
    declared = {}
    in_body = False
    for number, line in enumerate(text.split("\n"), 1):
        if not line.strip() or line.lstrip().startswith("--"):
            continue
        if in_body:
            # Accept the target headers used here and reject late requirements.
            # The target bodies themselves are outside this static check.
            target = re.match(r"(?:input_dir|input_file|lean_lib|lean_exe) ", line)
            if (target or line.startswith((" ", "@[default_target"))) and not re.search(
                r"\brequire\b|/-|-/|\bpackage\b", line
            ):
                continue
        elif line == f"package {project} where":
            in_body = True
            continue
        elif not declared and line in ("import Lake", "open Lake DSL"):
            continue
        elif match := DIRECT.fullmatch(line):
            name = match["name"]
            if name in declared:
                raise SystemExit(f"{PREFIX} duplicate {project} requirement {name}")
            declared[name] = (match["url"], match["rev"])
            continue
        raise SystemExit(f"{PREFIX} unsupported {project} lakefile syntax at line {number}")
    return declared


def check_requirements(text: str, project: str, packages: dict[str, dict]) -> None:
    """Compare direct Git declarations with the lock, including the resolved SHA for literal pins."""
    declared = requirements(text, project)
    direct = {name: entry for name, entry in packages.items() if not entry["inherited"]}
    if declared.keys() != direct.keys():
        changed = sorted(declared.keys() ^ direct.keys())
        raise SystemExit(f"{PREFIX} {project} direct requirements differ: {changed}")
    for name, (url, rev) in declared.items():
        entry = direct[name]
        if (url, rev) != (entry["url"], entry["inputRev"]) or (
            COMMIT.fullmatch(rev.lower()) and rev.lower() != entry["rev"]
        ):
            raise SystemExit(f"{PREFIX} {project} requirement {name} differs from its locked URL or revision")


def git_env() -> dict[str, str]:
    """Read local Git objects without lazy downloads, replacement refs or inherited Git overrides."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_NO_LAZY_FETCH="1", GIT_NO_REPLACE_OBJECTS="1", GIT_ALLOW_PROTOCOL="",
               GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
    return env


def git(*args: str, root: Path = PACKAGE_ROOT) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["git", "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false",
                           *args], cwd=root, text=True, capture_output=True, env=git_env())


def pinned_commit(template: Path = TEMPLATE_ROOT) -> str:
    """The commit the template's lakefile pins this package at."""
    text = (template / "lakefile.lean").read_text(encoding="utf-8")
    declared = requirements(text, "ProjectTemplate")
    if set(declared) != {"VersoBlueprint"} or not COMMIT.fullmatch(declared["VersoBlueprint"][1]):
        raise SystemExit(f"{PREFIX} the template must require only VersoBlueprint at a commit")
    return declared["VersoBlueprint"][1]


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


def entries(text: str, project: str) -> dict[str, dict]:
    """Read the supported Lake lock format and require unique portable Git package names."""
    def unique(pairs: list[tuple]) -> dict:
        result = dict(pairs)
        if len(result) != len(pairs):
            raise SystemExit(f"{PREFIX} duplicate manifest field")
        return result

    try:
        data = json.loads(text, object_pairs_hook=unique)
    except ValueError as exc:
        raise SystemExit(f"{PREFIX} invalid manifest: {exc}") from exc
    keys = {"version", "lakeDir", "packagesDir", "name", "packages", "fixedToolchain"}
    if not isinstance(data, dict) or set(data) != keys or any(data.get(k) != v for k, v in {
        "version": "1.3.0", "lakeDir": ".lake", "packagesDir": ".lake/packages", "name": project,
    }.items()) or not isinstance(data.get("packages"), list) or data.get("fixedToolchain") is not False:
        raise SystemExit(f"{PREFIX} unsupported {project} manifest format or layout")
    result = {}
    names = set()
    for entry in data["packages"]:
        if not isinstance(entry, dict) or not isinstance(entry.get("name"), str):
            raise SystemExit(f"{PREFIX} malformed package")
        name = entry["name"]
        folder = name.removeprefix("«").removesuffix("»")
        if (name not in (folder, f"«{folder}»") or not re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_-]*", folder)
                or folder.casefold() in names):
            raise SystemExit(f"{PREFIX} invalid or duplicate package {name!r}")
        names.add(folder.casefold())
        if (set(entry) != {"url", "type", "subDir", "scope", "rev", "name", "manifestFile",
                           "inputRev", "inherited", "configFile"}
                or entry["type"] != "git" or entry["subDir"] is not None or entry["scope"] != ""
                or entry["manifestFile"] != "lake-manifest.json"
                or entry["configFile"] not in ("lakefile.lean", "lakefile.toml")
                or not isinstance(entry["inherited"], bool)
                or not all(isinstance(entry[k], str) and entry[k] for k in ("rev", "url", "inputRev"))
                or not COMMIT.fullmatch(entry["rev"])
                or not re.fullmatch(r"https://[\w.-]+/[\w.-]+/[\w.-]+", entry["url"])):
            raise SystemExit(f"{PREFIX} unsupported Git package {name!r}")
        result[name] = entry
    return result


def expected_entries(commit: str, template: Path, root: Path) -> dict[str, dict]:
    """Derive the template lock from the exact generator commit and the direct requirement."""
    pinned_commit(template)
    source = (template / "lakefile.lean").read_text(encoding="utf-8")
    manifest = entries((template / "lake-manifest.json").read_text(encoding="utf-8"), "ProjectTemplate")
    check_requirements(source, "ProjectTemplate", manifest)
    blueprint = manifest["VersoBlueprint"]
    if not COMMIT.fullmatch(commit) or blueprint["configFile"] != "lakefile.lean":
        raise SystemExit(f"{PREFIX} inconsistent template pin")
    shown = git("show", f"{commit}:lake-manifest.json", root=root)
    if shown.returncode != 0:
        raise SystemExit(f"{PREFIX} no root manifest at {commit}: {shown.stderr.strip()}")
    deps = entries(shown.stdout, "VersoBlueprint")
    generator = git("show", f"{commit}:lakefile.lean", root=root)
    if generator.returncode:
        raise SystemExit(f"{PREFIX} no generator lakefile at {commit}")
    check_requirements(generator.stdout, "VersoBlueprint", deps)
    if "VersoBlueprint" in deps or set(manifest) != set(deps) | {"VersoBlueprint"}:
        raise SystemExit(f"{PREFIX} template package set differs from generator dependencies plus VersoBlueprint")
    expected = {name: dict(entry, inherited=True) for name, entry in deps.items()}
    expected["VersoBlueprint"] = dict(blueprint, rev=commit, inputRev=commit)
    return expected


def verify_lock(template: Path, root: Path) -> None:
    """Require the locked transitive inputs and toolchain of the pinned generator."""
    pin = pinned_commit(template)
    expected = expected_entries(pin, template, root)
    actual = entries((template / "lake-manifest.json").read_text(encoding="utf-8"), "ProjectTemplate")
    if actual != expected:
        raise SystemExit(f"{PREFIX} inconsistent packages: {[k for k in actual if actual[k] != expected[k]]}")
    verify_toolchain(pin, template, root)


def verify_toolchain(pin: str, template: Path, root: Path) -> None:
    """Require the generator and template to select the same Lean toolchain."""
    toolchain = git("show", f"{pin}:lean-toolchain", root=root)
    if toolchain.returncode or toolchain.stdout != (template / "lean-toolchain").read_text(encoding="utf-8"):
        raise SystemExit(f"{PREFIX} template toolchain differs from generator")


def move_pin(commit: str, template: Path = TEMPLATE_ROOT, root: Path = PACKAGE_ROOT) -> None:
    """Validate both files and all replacements before changing either file."""
    if any((template / name).is_symlink() for name in ("lakefile.lean", "lake-manifest.json")):
        raise SystemExit(f"{PREFIX} refusing to update linked template files")
    expected = expected_entries(commit, template, root)
    verify_toolchain(commit, template, root)
    problems = check_pin(commit, root=root)
    if problems:
        raise SystemExit(f"{PREFIX} {'; '.join(problems)}")
    lakefile = template / "lakefile.lean"
    source = lakefile.read_text(encoding="utf-8")
    manifest = template / "lake-manifest.json"
    text = manifest.read_text(encoding="utf-8")
    replacements = {}
    for name, entry in entries(text, "ProjectTemplate").items():
        for key in ("url", "rev", "inputRev"):
            value = expected[name][key]
            if entry[key] != value:
                old = f'"{key}": {json.dumps(entry[key])}'
                if text.count(old) != 1:
                    raise SystemExit(f"{PREFIX} cannot uniquely replace {old}")
                replacements[old] = f'"{key}": {json.dumps(value)}'
    if replacements:
        text = re.sub("|".join(map(re.escape, replacements)), lambda m: replacements[m[0]], text)
    if entries(text, "ProjectTemplate") != expected:
        raise SystemExit(f"{PREFIX} template has incompatible dependency metadata")
    lakefile.write_text(REQUIRE.sub(lambda m: m["head"] + commit + m["tail"], source), encoding="utf-8")
    manifest.write_text(text, encoding="utf-8")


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
    if not problems:
        verify_lock(TEMPLATE_ROOT, PACKAGE_ROOT)
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
