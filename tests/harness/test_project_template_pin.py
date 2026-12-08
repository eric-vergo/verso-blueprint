# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude (Anthropic)

"""A copy of `project_template` depends on this fork at a pinned commit, not on a path."""

from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path

from scripts.blueprint_harness_project_commands import FORK_BLUEPRINT_REPOSITORY
from scripts.check_project_template_standalone import template_pin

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


if __name__ == "__main__":
    unittest.main()
