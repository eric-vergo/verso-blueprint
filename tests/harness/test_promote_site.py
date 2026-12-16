# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
"""Exercise promotion on real directories and require safe native failures."""

import ctypes
import errno
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPT = Path("scripts/promote_site.py").absolute()
PROMOTE = runpy.run_path(str(SCRIPT))["promote"]


class PromotionTest(unittest.TestCase):
    def setUp(self):
        """Record the identity of one private candidate in an isolated parent."""
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name).resolve()
        self.parent = self.root / "output"
        self.stage = self.parent / "private"
        self.site = self.stage / "html-multi"
        self.target = self.parent / "html-multi"
        self.site.mkdir(parents=True)
        (self.site / "index.html").write_text("candidate")
        self.token = self.command("--identify").strip()
        self.assertTrue(self.token)

    def command(self, *args, success=True, stage=None, target=None):
        """Use the same isolated CLI as publication jobs."""
        result = subprocess.run([sys.executable, "-I", "-B", SCRIPT, stage or self.stage,
                                 target or self.target, *args], capture_output=True, text=True)
        self.assertEqual(result.returncode == 0, success, result)
        return result.stdout if success else result.stderr

    def test_checked_candidate(self):
        """A successful rename retains the directory and leaves cleanup to the caller."""
        before = self.site.stat()
        self.command("--expect", self.token)
        self.assertTrue(os.path.samestat(before, self.target.stat()))
        self.assertEqual((self.target / "index.html").read_text(), "candidate")
        self.assertEqual(list(self.stage.iterdir()), [])

    def test_replaced_directories(self):
        """Replace each directory separately, retaining every directory below it."""
        for path in (self.parent, self.stage, self.site):
            with self.subTest(path=path):
                old = path.rename(self.root / "old")
                path.mkdir()
                for child in old.iterdir():
                    child.rename(path / child.name)
                error = self.command("--expect", self.token, success=False)
                self.assertIn("directories changed", error)
                self.assertFalse(self.target.exists())
                self.token = self.command("--identify").strip()
                old.rmdir()

    def test_links_and_layout(self):
        """Even links back to the expected directory and alternate targets fail."""
        for path in (self.parent, self.stage, self.site):
            with self.subTest(path=path):
                old = path.rename(self.root / "old")
                path.symlink_to(old)
                self.command("--expect", self.token, success=False)
                path.unlink()
                old.rename(path)
        for target in (self.parent / "other", self.root / "html-multi"):
            self.command("--expect", self.token, target=target, success=False)
            self.assertFalse(target.exists())
        self.assertTrue(self.site.is_dir())

    def test_existing_preview(self):
        """Preserve both a dangling link and a populated preview."""
        self.target.symlink_to(self.root / "missing")
        self.command("--expect", self.token, success=False)
        self.assertTrue(self.target.is_symlink())
        self.target.unlink()
        self.target.mkdir()
        (self.target / "index.html").write_text("keep")
        self.command("--expect", self.token, success=False)
        self.assertEqual((self.target / "index.html").read_text(), "keep")
        self.assertTrue(self.site.is_dir())

    def test_racing_empty_preview(self):
        """Create a preview immediately before the real exclusive rename."""
        native = ctypes.CDLL(None, use_errno=True)
        symbol = "renameatx_np" if sys.platform == "darwin" else "renameat2"

        def race(*args):
            """Insert an empty directory that ordinary rename would replace."""
            self.target.mkdir()
            return getattr(native, symbol)(*args)

        with patch.object(ctypes, "CDLL") as load:
            getattr(load.return_value, symbol).side_effect = race
            self.invoke_native(FileExistsError)
        self.assertEqual(list(self.target.iterdir()), [])
        self.assertTrue(self.site.is_dir())

    def invoke_native(self, error):
        """Run the promotion primitive with valid descriptors under a fault."""
        stage = os.open(self.stage, os.O_DIRECTORY)
        self.addCleanup(os.close, stage)
        parent = os.open(self.parent, os.O_DIRECTORY)
        self.addCleanup(os.close, parent)
        with self.assertRaises(error) as failure:
            PROMOTE(stage, parent)
        return stage, parent, failure.exception

    def test_native_failure(self):
        """Neither platform may retry with an overwriting rename."""
        for system, symbol, flag in (("linux", "renameat2", 1), ("darwin", "renameatx_np", 4)):
            with self.subTest(system=system), patch.object(sys, "platform", system):
                with patch.object(ctypes, "CDLL") as load:
                    rename = getattr(load.return_value, symbol)
                    rename.return_value = -1
                    ctypes.set_errno(errno.ENOSYS)
                    stage, parent, error = self.invoke_native(OSError)
                    self.assertEqual(error.errno, errno.ENOSYS)
                    rename.assert_called_once_with(stage, b"html-multi", parent, b"html-multi", flag)
                with patch.object(ctypes, "CDLL", return_value=object()):
                    self.invoke_native(SystemExit)
                self.assertTrue(self.site.is_dir())
                self.assertFalse(self.target.exists())


if __name__ == "__main__":
    unittest.main()
