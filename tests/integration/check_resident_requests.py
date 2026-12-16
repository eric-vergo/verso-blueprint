# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
"""Run with lake env python3 tests/integration/check_resident_requests.py after lake build vbp."""

from collections.abc import Callable
from pathlib import Path
import json
import subprocess
import tempfile
from threading import Timer

ROOT = Path(__file__).resolve().parents[2]
VBP = ROOT / ".lake/build/bin/vbp"
GENERATOR = r'''import Chapter
import VersoBlueprint.StaticMath

open Informal.StaticMath

def blueprintMain (_ : List String) : IO UInt32 := do
  let source ← IO.FS.readFile "formula"
  IO.println s!"season={season} initial={(← layoutCache.get).size}"
  let some fs ← fonts? | throw (IO.userError "missing fonts")
  for _ in [:2] do
    unless (← layoutWith fs false source "").isSome do
      throw (IO.userError "formula failed")
    unless (← layoutWith fs true "{" source).isNone do
      throw (IO.userError "invalid formula accepted")
  IO.println s!"entries={(← layoutCache.get).size}"
  if source == "x_2" then throw (IO.userError "planned generator failure")
  return 0

def main := blueprintMain
'''


def check(project: Path, request: str, *, fail: bool = False,
          switch: bool = False, local_config: str | None = None) -> None:
    package = project / "trial" if local_config else project
    package.mkdir(exist_ok=True)
    for season in ("spring", "autumn"):
        (package / season).mkdir(exist_ok=True)
        (package / season / "Chapter.lean").write_text(f'def season := "{season}"\n')
    if local_config:
        (project / "lakefile.toml").write_text(
            'name = "Root"\n[[require]]\nname = "Trial"\npath = "trial"\n')
        # An extensionless path leaves the choice of language to Lake.
        (project / "lake-manifest.json").write_text(
            '{"version":"1.3.0","name":"Root","packagesDir":".lake/packages",'
            '"packages":[{"name":"Trial","type":"path","dir":"trial","inherited":false,'
            f'"configFile":"{local_config}"}}]}}')
    lakefile = package / ("settings.toml" if local_config else "lakefile.toml")
    formula = project / "formula"
    generator = project / "Main.lean"
    generator.write_text(GENERATOR)
    formula.write_text("x_0")
    lakefile.write_text('name = "Trial"\n[[lean_lib]]\nname = "Chapter"\nsrcDir = "spring"\n')

    lean = lakefile.with_suffix(".lean")

    def session(season: str, change: Callable[[], Path] | None = None) -> None:
        with subprocess.Popen(
            [VBP, "build", "--resident"], cwd=project, text=True,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        ) as proc:
            def expect(end: str, *markers: str) -> None:
                output = ""
                for line in proc.stdout:
                    output += line
                    if line.startswith("vbp resident:"):
                        if line.startswith(end):
                            if all(marker in output for marker in markers):
                                return
                            break
                        if line.startswith(("vbp resident: done", "vbp resident: restart")):
                            break
                raise AssertionError(f"Expected {end} and {markers}\n{output}")

            def send(command: str) -> None:
                proc.stdin.write(command + "\n")
                proc.stdin.flush()

            timeout = Timer(120, proc.kill)
            timeout.start()
            try:
                done = "vbp resident: done exit="
                expect(done + "0 mode=full", f"season={season} initial=0", "entries=2")
                if change is None:
                    send("quit")
                    assert proc.wait(timeout=30) == 0
                    return
                if fail:
                    # Exercise reuse, an exception in main and the subsequent reload.
                    modes = ("0 mode=unchanged", "1 mode=full", "0 mode=full")
                    for i, mode in enumerate(modes, 1):
                        formula.write_text(f"x_{i}")
                        send("build")
                        expect(done + mode, "season=spring initial=0", "entries=2")
                    # A failed import reload drops the generator but keeps the workspace.
                    generator.write_text("import Chapter\ndef main := missingName\n")
                    send("build --full")
                    expect(done + "1 mode=full")
                    generator.write_text(GENERATOR)
                changed = change()
                send(request)
                expect("vbp resident: restart (", f"{changed.name} changed")
                assert proc.wait(timeout=30) == 3
            finally:
                timeout.cancel()
                if proc.poll() is None:
                    proc.kill()

    def edit() -> Path:
        lakefile.write_text(lakefile.read_text().replace("spring", "autumn"))
        return lakefile

    def create() -> Path:
        lean.write_text('import Lake\nopen Lake DSL\npackage Trial\nlean_lib Chapter where\n'
                        '  srcDir := "autumn"\n')
        return lean

    def delete() -> Path:
        lean.unlink()
        return lean

    if switch:
        session("spring", create)
        # A sibling change requests a restart even for an explicit TOML path.
        session("spring" if local_config == "settings.toml" else "autumn", delete)
        session("spring")
    else:
        session("spring", edit)
        session("autumn")


def check_sources(project: Path) -> None:
    """Challenge modules are built separately from the generator's imports."""
    project.mkdir()
    (project / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
    (project / "lakefile.toml").write_text(
        'name = "Trial"\n[[lean_lib]]\nname = "Chapter"\n'
        '[[lean_lib]]\nname = "Alternate"\nroots = ["Comparator"]\n'
        'globs = ["Comparator.+"]\nsrcDir = "Alt"\n'
        '[[lean_lib]]\nname = "Helper"\nsrcDir = ".lake/.."\n'
        '[[require]]\nname = "Vendor"\npath = ".lake/packages/Vendor"\n'
        '[[lean_lib]]\nname = "Comparator"\nglobs = ["Comparator.+"]\nsrcDir = ".lake/.."\n')
    vendor = project / ".lake/packages/Vendor"
    vendor.mkdir(parents=True)
    (vendor / "lakefile.toml").write_text('name = "Vendor"\n[[lean_lib]]\nname = "Vendor"\n')
    dependency = vendor / "Vendor.lean"
    dependency.write_text("def vendorValue := 1\n")
    helper = project / "Helper.lean"
    helper.write_text("import Vendor\ndef helperValue := vendorValue\n")
    (project / "Main.lean").write_text(
        'import Chapter\nimport Comparator.Proof.Solution\n'
        'def blueprintMain (_ : List String) : IO UInt32 := do\n'
        '  IO.println s!"season={season}"\n  return 0\ndef main := blueprintMain\n')
    declaration = project / "Chapter.lean"
    declaration.write_text('def season := "spring"\n')

    def add(name: str) -> Path:
        folder = project / "Comparator" / name
        folder.mkdir(parents=True)
        (folder / "Challenge.lean").write_text(f"theorem {name}.result : True := by sorry\n")
        (folder / "Solution.lean").write_text(f"theorem {name}.result : True := by trivial\n")
        (folder / "comparator.json").write_text(json.dumps({
            "challenge_module": f"Comparator.{name}.Challenge",
            "solution_module": f"Comparator.{name}.Solution",
            "theorem_names": [f"{name}.result"],
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        }))
        return folder

    proof = add("Proof")
    challenge = proof / "Challenge.lean"
    challenge.write_text("import Helper\n" + challenge.read_text())
    compiled = project / ".lake/build/lib/lean/Comparator/Proof/Challenge.olean"
    with subprocess.Popen(
        [VBP, "build", "--resident", "--no-kernel-replay"], cwd=project, text=True,
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    ) as proc:
        def request(mode: str, season: str | None = "spring", *, initial: bool = False,
                    diagnostic: str = "") -> None:
            if not initial:
                proc.stdin.write("build\n")
                proc.stdin.flush()
            output = ""
            code = int(season is None)
            for line in proc.stdout:
                output += line
                if line.startswith("vbp resident: done "):
                    if line.startswith(f"vbp resident: done exit={code} mode={mode} "):
                        if season is None and "season=" not in output and diagnostic in output:
                            return
                        if season is not None and f"season={season}\n" in output and diagnostic in output:
                            return
                    break
            raise AssertionError(f"Expected {mode} with season {season}\n{output}")

        timeout = Timer(120, proc.kill)
        timeout.start()
        try:
            request("full", initial=True)
            # Both local source roots pass through .lake. Only the dependency stays there.
            dependency.write_text("def vendorValue := 2\n")
            request("unchanged")
            helper.write_text("import Vendor\ndef helperValue := vendorValue + 1\n")
            request("full")
            text = helper.read_text()
            helper.unlink()
            # A failed challenge is reported separately from generator success.
            request("full", diagnostic="Comparator.Proof.Challenge did not build")
            helper.write_text(text)
            request("full")
            solution = proof / "Solution.lean"
            solution.write_text(solution.read_text() + "-- edited\n")
            request("full")
            before = compiled.read_bytes()
            (project / "notes.txt").write_text("unrelated")
            request("unchanged")
            # The nested project is excluded only while its own lakefile exists.
            nested = project / "Other"
            nested.mkdir()
            marker = nested / "lakefile.toml"
            marker.write_text('name = "Other"\n')
            stray = nested / "comparator.json"
            stray.write_text("{}")
            request("unchanged")
            marker.unlink()
            request("full", None, diagnostic="Other/comparator.json")
            stray.unlink()
            request("full")
            for name in ("Challenge.lean", "Solution.lean", "comparator.json"):
                source = proof / name
                renamed = source.rename(proof / name.upper())
                request("full", None, diagnostic=name.upper())
                renamed.rename(source)
                request("full")
            # A second library with the same module and bytes is still a different source.
            alternate = project / "Alt/Comparator/Proof"
            alternate.mkdir(parents=True)
            for name in ("Challenge.lean", "Solution.lean"):
                duplicate = alternate / name
                duplicate.write_bytes((proof / name).read_bytes())
                diagnostic = f"ambiguous Lake module Comparator.Proof.{duplicate.stem}"
                request("full", None, diagnostic=diagnostic)
                duplicate.unlink()
                request("full")
            challenge.write_text("theorem Proof.result : True ∧ True := by sorry\n")
            request("full")
            if compiled.read_bytes() == before:
                raise AssertionError("Challenge artifact was not refreshed")
            request("unchanged")
            for file in (challenge, proof / "comparator.json", proof / "Solution.lean", declaration):
                text = file.read_text()
                file.unlink()
                request("full", None)
                file.write_text(text)
                request("full")
            extra = add("Extra")
            request("full")
            extra.rename(project / "retired")
            # Keep the config out of the project when removing a challenge.
            (project / "retired/comparator.json").unlink()
            request("full")
            config = proof / "comparator.json"
            config.write_text(config.read_text() + "\n")
            request("full")
            declaration.write_text('def season := "autumn"\n')
            request("full", "autumn")
            request("unchanged", "autumn")
            proc.stdin.write("quit\n")
            proc.stdin.flush()
            if proc.wait(timeout=30) != 0:
                raise AssertionError("Resident session failed to quit")
        finally:
            timeout.cancel()

    # The selected library itself must point at the files checked by the layout.
    for name in ("Challenge.lean", "Solution.lean"):
        (alternate / name).write_bytes((proof / name).read_bytes())
    config = project / "lakefile.toml"
    config.write_text(config.read_text().removesuffix('srcDir = ".lake/.."\n') + 'srcDir = "Alt"\n')
    result = subprocess.run(
        [VBP, "build", "--resident", "--no-kernel-replay"], input="quit\n", cwd=project,
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60, check=True,
    )
    for marker in ("Lake resolves Comparator.Proof.Challenge", "Lake resolves Comparator.Proof.Solution",
                   "vbp resident: done exit=1 mode=full"):
        if marker not in result.stdout:
            raise AssertionError(f"Expected {marker}\n{result.stdout}")


def main() -> None:
    with tempfile.TemporaryDirectory() as folder:
        # Open the package itself while leaving its own Lake dependencies external.
        packages = Path(folder) / ".lake/packages"
        packages.mkdir(parents=True)
        check_sources(packages / "sources")
    with tempfile.TemporaryDirectory() as folder:
        project = Path(folder)
        (project / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
        local = project / ".lake/packages/local"
        local.mkdir(parents=True)
        (local / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
        nested = local.parent / "nested"
        nested.mkdir()
        (nested / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
        check(nested, "build", switch=True)
        for config in ("settings", "settings.toml"):
            check(local, "build", switch=True, local_config=config)
            check(local, "build --full", switch=True, local_config=config)
        check(project, "build --full", switch=True)
        check(project, "build", switch=True)
        check(project, "build")
        check(project, "build --full")
        check(project, "build", fail=True)


if __name__ == "__main__":
    main()
