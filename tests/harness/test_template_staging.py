# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)

"""Offline staging of a small project with one inherited dependency."""

import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from scripts import check_project_template_standalone as stage
from scripts.pin_project_template import move_pin

URL = "https://example.org/local/blueprint"
DEP = "https://example.org/local/library"


def git(repo, *args):
    return subprocess.check_output(
        ["git", "-c", "user.name=Fixture", "-c", "user.email=test@example.org", *args],
        cwd=repo, text=True,
    ).strip()


def commit(repo):
    git(repo, "add", "-A")
    git(repo, "commit", "-qm", "fixture")
    return git(repo, "rev-parse", "HEAD")


def package(name, url, rev, inherited=False):
    return dict(name=name, url=url, type="git", scope="", rev=rev, inputRev=rev, inherited=inherited,
                subDir=None, manifestFile="lake-manifest.json", configFile="lakefile.lean")


def lock(name, packages):
    return dict(name=name, version="1.3.0", packagesDir=".lake/packages", lakeDir=".lake",
                packages=packages, fixedToolchain=False)


class TemplateStaging(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.root = self.base / "root"
        self.dep = self.base / "dep"
        self.dest = self.base / "stage"
        self.template = self.root / "project_template"
        self.manifest = self.template / "lake-manifest.json"
        for repo, url in [(self.dep, DEP), (self.root, URL)]:
            repo.mkdir()
            git(repo, "init", "-q")
            git(repo, "remote", "add", "origin", url + ".git")
            (repo / "lakefile.lean").write_text("import Lake\n")
            (repo / "lean-toolchain").write_text("fixture\n")
            commit(repo)
        (self.dep / "library").write_text("locked")
        self.sha = commit(self.dep)
        dep = package("«test-lib»", DEP, self.sha)
        self.require = f'require «test-lib» from git "{DEP}"@"{self.sha}"\n'
        (self.root / "lakefile.lean").write_text("import Lake\nopen Lake DSL\n" + self.require)
        (self.root / "lake-manifest.json").write_text(json.dumps(lock("VersoBlueprint", [dep])))
        self.pin = commit(self.root)
        self.template.mkdir()
        (self.template / "lakefile.lean").write_text(f'require VersoBlueprint from git "{URL}"@"{self.pin}"\n')
        (self.template / "lean-toolchain").write_text("fixture\n")
        self.data = lock("ProjectTemplate", [
            package("VersoBlueprint", URL, self.pin), dict(dep, inherited=True)])
        self.manifest.write_text(json.dumps(self.data))
        commit(self.root)

    def run_stage(self, *sources):
        with patch.object(stage, "PACKAGE_ROOT", self.root), patch.object(stage, "run") as native, patch(
            "sys.argv", ["check", "--offline-stage", "--keep", str(self.dest),
                         *[f"--local-clone={item}" for item in sources]]
        ):
            self.assertEqual(stage.main(), 0)
            native.assert_not_called()

    def test_checkout_uses_objects_only(self):
        (self.dep / "library").write_text("wrong")
        wrong = commit(self.dep)
        git(self.dep, "replace", self.sha, wrong)
        for base in (self.template, self.dep):
            cache = base / ".lake/build"
            cache.mkdir(parents=True)
            (cache / "library.olean").write_text("stale")
        self.run_stage(f"test-lib={self.dep}")
        packages = self.dest / "project/.lake/packages"
        for name, sha, url in [("VersoBlueprint", self.pin, URL), ("test-lib", self.sha, DEP)]:
            repo = packages / name
            self.assertEqual(git(repo, "rev-parse", "HEAD"), sha)
            self.assertEqual(git(repo, "remote", "get-url", "origin"), url)
            self.assertFalse((repo / ".lake").exists())
            self.assertFalse((repo / ".git/objects/info/alternates").exists())
        self.assertEqual((packages / "test-lib/library").read_text(), "locked")
        self.assertFalse((packages.parent / "build").exists())
        with self.assertRaises(SystemExit):
            self.run_stage(f"test-lib={self.dep}")

    def test_no_fallback(self):
        source = f"test-lib={self.dep}"
        for args in [(), (source, source), ("wrong=.",)]:
            with self.assertRaises(SystemExit):
                self.run_stage(*args)
        git(self.dep, "remote", "set-url", "origin", URL)
        with self.assertRaisesRegex(SystemExit, "origin"):
            self.run_stage(source)
        self.assertFalse(any(self.dest.iterdir()))

    def test_refuse_stale_generator(self):
        (self.root / "lakefile.lean").write_text("changed")
        commit(self.root)
        with self.assertRaisesRegex(SystemExit, "differ"):
            self.run_stage(f"test-lib={self.dep}")

    def test_invalid_locks(self):
        for edit in [
            lambda d: d.update(version="9.0"),
            lambda d: d.update(packagesDir=".."),
            lambda d: d["packages"].pop(),
            lambda d: d["packages"].append(d["packages"][1]),
            lambda d: d["packages"][1].update(type="path"),
            lambda d: d["packages"][1].update(rev="0" * 40),
            lambda d: d["packages"][0].update(inputRev="main"),
            lambda d: d["packages"][0].update(rev=self.sha),
        ]:
            data = json.loads(json.dumps(self.data))
            edit(data)
            self.manifest.write_text(json.dumps(data))
            commit(self.root)
            with self.assertRaises(SystemExit):
                self.run_stage(f"test-lib={self.dep}")
            self.assertFalse(any(self.dest.iterdir()))

    def test_bad_update_leaves_both_files_alone(self):
        lakefile = self.template / "lakefile.lean"
        text = lakefile.read_text()
        for duplicate in [True, False]:
            lakefile.write_text(text * (2 if duplicate else 1))
            if not duplicate:
                self.data["packages"].pop()
                self.manifest.write_text(json.dumps(self.data))
            before = lakefile.read_bytes(), self.manifest.read_bytes()
            with self.assertRaises(SystemExit):
                move_pin(git(self.root, "rev-parse", "HEAD"), self.template, self.root)
            self.assertEqual(before, (lakefile.read_bytes(), self.manifest.read_bytes()))

    def test_missing_object_in_matching_repository(self):
        other = self.base / "other"
        other.mkdir()
        git(other, "init", "-q")
        git(other, "remote", "add", "origin", DEP)
        with self.assertRaises(SystemExit):
            self.run_stage(f"test-lib={other}")
        self.assertFalse(any(self.dest.iterdir()))

    def test_move_preserves_layout_and_refuses_ambiguous_replacement(self):
        path = self.template / "lakefile.lean"
        old = self.manifest.read_text()
        (self.template / "example").write_text("new")
        new = commit(self.root)
        self.data["packages"][1]["inputRev"] = self.pin
        self.manifest.write_text(json.dumps(self.data))
        with self.assertRaisesRegex(SystemExit, "uniquely"):
            move_pin(new, self.template, self.root)
        self.assertIn(self.pin, path.read_text())
        self.assertEqual(json.loads(self.manifest.read_text()), self.data)
        self.manifest.write_text(old)
        move_pin(new, self.template, self.root)
        self.assertEqual(self.manifest.read_text(), old.replace(self.pin, new))
        self.assertIn(new, path.read_text())

    def test_stale_toolchain(self):
        (self.template / "lean-toolchain").write_text("other\n")
        commit(self.root)
        with self.assertRaisesRegex(SystemExit, "toolchain"):
            self.run_stage(f"test-lib={self.dep}")

    def test_default_mode_still_requests_native_build(self):
        def fake_run(command, *, cwd, capture=False):
            if capture:
                return self.pin if command[-1] == "HEAD" else URL
            if command[-1] == "./scripts/ci-pages.sh":
                site = cwd / "_out/site/html-multi"
                site.mkdir(parents=True)
                (site / "index.html").touch()
            return ""

        with patch.object(stage, "TEMPLATE_ROOT", self.template), patch.object(
            stage, "run", side_effect=fake_run
        ) as run, patch.object(stage, "use_private_replay_record"), patch.object(
            stage, "lean_low_priority_command", side_effect=lambda root, *args: list(args)
        ), patch("sys.argv", ["check"]):
            self.assertEqual(stage.main(), 0)
        self.assertEqual([c.args[0] for c in run.call_args_list[:2]],
                         [["lake", "build"], ["bash", "./scripts/ci-pages.sh"]])

    def repin_fixture(self, text, **fields):
        """Commit a generator and point the template at it without calling the pin helper."""
        (self.root / "lakefile.lean").write_text("import Lake\nopen Lake DSL\n" + text)
        dep = dict(self.data["packages"][1], inherited=False)
        dep.update(fields)
        (self.root / "lake-manifest.json").write_text(json.dumps(lock("VersoBlueprint", [dep])))
        self.pin = commit(self.root)
        (self.template / "lakefile.lean").write_text(f'require VersoBlueprint from git "{URL}"@"{self.pin}"\n')
        self.data["packages"] = [package("VersoBlueprint", URL, self.pin), dict(dep, inherited=True)]
        self.manifest.write_text(json.dumps(self.data))
        commit(self.root)

    def assert_rejected(self):
        lakefile = self.template / "lakefile.lean"
        before = lakefile.read_bytes(), self.manifest.read_bytes()
        with self.assertRaises(SystemExit):
            self.run_stage(f"test-lib={self.dep}")
        self.assertFalse(any(self.dest.iterdir()))
        with self.assertRaises(SystemExit):
            move_pin(git(self.root, "rev-parse", "HEAD"), self.template, self.root)
        self.assertEqual(before, (lakefile.read_bytes(), self.manifest.read_bytes()))

    def test_unlisted_template_requirement(self):
        lakefile = self.template / "lakefile.lean"
        lakefile.write_text(lakefile.read_text() + f'require Other from git "{DEP}"@"{self.sha}"\n')
        commit(self.root)
        self.assert_rejected()

    def test_generator_declared_origin(self):
        self.repin_fixture(self.require.replace(DEP, URL))
        self.assert_rejected()

    def test_generator_requirement_shape(self):
        for requirement, fields in [
            ("", {}),
            (self.require * 2, {}),
            (self.require + 'require Other from ".."\n', {}),
            (self.require + '  / "extra"\n', {}),
            (self.require + 'package VersoBlueprint where\n  require Other from ".."\n', {}),
            (self.require.replace(" from", "\n  from"), {}),
            (self.require.replace("test-lib", "different"), {}),
            (self.require.replace(self.sha, "v1"), {}),
            (self.require, {"rev": "0" * 40}),
            (self.require, {"inherited": True}),
            ("/-\n" + self.require + "-/\n", {}),
        ]:
            with self.subTest(requirement=requirement, fields=fields):
                self.dest = self.base / ("stage-" + self.pin)
                self.repin_fixture(requirement, **fields)
                self.assert_rejected()

    def test_tagged_generator_requirement(self):
        self.repin_fixture(self.require.replace(self.sha, "v4.36.0"), inputRev="v4.36.0")
        self.run_stage(f"test-lib={self.dep}")
        move_pin(git(self.root, "rev-parse", "HEAD"), self.template, self.root)
