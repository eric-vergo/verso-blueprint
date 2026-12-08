# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude (Anthropic)

"""A copy of `project_template` depends on this fork at a pinned commit, not on a path."""

from __future__ import annotations

import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from scripts.blueprint_harness_project_commands import FORK_BLUEPRINT_REPOSITORY
from scripts.check_project_template_standalone import template_pin
from scripts.pin_project_template import PINNED_PATHS, check_pin, move_pin, pinned_commit

PACKAGE_ROOT = Path(__file__).resolve().parents[2]
TEMPLATE_ROOT = PACKAGE_ROOT / "project_template"


class ProjectTemplatePinTests(unittest.TestCase):
    def test_template_pins_the_fork_at_a_commit(self) -> None:
        url, rev = template_pin(TEMPLATE_ROOT)
        self.assertEqual(url, f"https://github.com/{FORK_BLUEPRINT_REPOSITORY}")
        self.assertRegex(rev, r"^[0-9a-f]{40}$")

    def test_a_path_entry_or_a_branch_is_refused(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            project = Path(tmp) / "project"
            shutil.copytree(TEMPLATE_ROOT, project, ignore=shutil.ignore_patterns(".lake", "_out"))
            manifest_path = project / "lake-manifest.json"
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            entry = next(e for e in manifest["packages"] if e["name"] == "VersoBlueprint")
            pinned = dict(entry)
            entry.clear()
            entry.update({"type": "path", "name": "VersoBlueprint", "dir": "..", "inherited": False})
            manifest_path.write_text(json.dumps(manifest), encoding="utf-8")
            with self.assertRaises(SystemExit):
                template_pin(project)
            entry.clear()
            entry.update(pinned)
            manifest_path.write_text(json.dumps(manifest), encoding="utf-8")
            template_pin(project)
            lakefile = project / "lakefile.lean"
            lakefile.write_text(
                lakefile.read_text(encoding="utf-8").replace(pinned["rev"], "v4.36.0"), encoding="utf-8"
            )
            with self.assertRaises(SystemExit):
                template_pin(project)

    def test_pin_is_current(self) -> None:
        # The pinned commit is an ancestor of this one and nothing a template project compiles
        # or serves from this package differs between the two.
        pin = pinned_commit()
        problems = check_pin(pin)
        if problems == [f"the pinned commit {pin} is not in this clone"]:
            self.skipTest("the pinned commit is not in this (shallow) clone")
        self.assertEqual(problems, [])

    def test_the_rule_refuses_an_older_or_unrelated_pin(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def git(*args: str) -> str:
                return subprocess.run(
                    ["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args],
                    cwd=root, check=True, capture_output=True, text=True,
                ).stdout.strip()

            git("init", "-q", "-b", "main")
            (root / "src").mkdir()
            (root / "src" / "a.lean").write_text("one\n", encoding="utf-8")
            git("add", "-A")
            git("commit", "-q", "-m", "one")
            first = git("rev-parse", "HEAD")
            (root / "project_template").mkdir()
            (root / "project_template" / "README.md").write_text("pin\n", encoding="utf-8")
            git("add", "-A")
            git("commit", "-q", "-m", "template only")
            self.assertEqual(check_pin(first, root=root), [])
            (root / "src" / "a.lean").write_text("two\n", encoding="utf-8")
            git("add", "-A")
            git("commit", "-q", "-m", "two")
            stale = check_pin(first, root=root)
            self.assertEqual(len(stale), 1)
            self.assertIn("src/a.lean", stale[0])
            git("checkout", "-q", "-b", "side", first)
            (root / "README.md").write_text("side\n", encoding="utf-8")
            git("add", "-A")
            git("commit", "-q", "-m", "side")
            side = git("rev-parse", "HEAD")
            git("checkout", "-q", "main")
            unrelated = check_pin(side, root=root)
            self.assertTrue(any("not an ancestor" in p for p in unrelated), unrelated)
            self.assertIn("src", PINNED_PATHS)

    def test_moving_the_pin_rewrites_only_the_pinned_values(self) -> None:
        head = subprocess.run(
            ["git", "rev-parse", "HEAD"], cwd=PACKAGE_ROOT, check=True, capture_output=True, text=True
        ).stdout.strip()
        with tempfile.TemporaryDirectory() as tmp:
            project = Path(tmp) / "project"
            shutil.copytree(TEMPLATE_ROOT, project, ignore=shutil.ignore_patterns(".lake", "_out"))
            before = (project / "lake-manifest.json").read_text(encoding="utf-8")
            move_pin(head, template=project)
            self.assertEqual(template_pin(project)[1], head)
            after = (project / "lake-manifest.json").read_text(encoding="utf-8")
            changed = [
                (a, b) for a, b in zip(before.splitlines(), after.splitlines()) if a != b
            ]
            self.assertEqual(len(before.splitlines()), len(after.splitlines()))
            self.assertTrue(all('"rev"' in a or '"inputRev"' in a or '"url"' in a for a, _ in changed))


if __name__ == "__main__":
    unittest.main()
