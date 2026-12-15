# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
"""Run with lake env python3 tests/integration/check_resident_requests.py after lake build vbp."""

from pathlib import Path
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


def check(project: Path, request: str, *, fail: bool = False) -> None:
    lakefile = project / "lakefile.toml"
    formula = project / "formula"
    generator = project / "Main.lean"
    generator.write_text(GENERATOR)
    formula.write_text("x_0")
    lakefile.write_text('name = "Trial"\n[[lean_lib]]\nname = "Chapter"\nsrcDir = "spring"\n')

    def session(reopen: bool) -> None:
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
                season = "autumn" if reopen else "spring"
                expect(done + "0 mode=full", f"season={season} initial=0", "entries=2")
                if reopen:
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
                lakefile.write_text(lakefile.read_text().replace("spring", "autumn"))
                send(request)
                expect("vbp resident: restart (", "lakefile.toml changed")
                assert proc.wait(timeout=30) == 3
            finally:
                timeout.cancel()
                if proc.poll() is None:
                    proc.kill()

    session(False)
    session(True)


def main() -> None:
    with tempfile.TemporaryDirectory() as folder:
        project = Path(folder)
        (project / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
        for season in ("spring", "autumn"):
            (project / season).mkdir()
            (project / season / "Chapter.lean").write_text(f'def season := "{season}"\n')
        check(project, "build")
        check(project, "build --full")
        check(project, "build", fail=True)


if __name__ == "__main__":
    main()
