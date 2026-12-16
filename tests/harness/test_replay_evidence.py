# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
"""Publication checks use independent build, program and theorem expectations."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


def digest(data):
    return hashlib.sha256(data).hexdigest()


class PublicationTest(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.site = Path(scratch.name)
        self.build = "a" * 32
        self.args = [sys.executable, "-I", "-B", "scripts/check_replay_evidence.py",
                     str(self.site), "--project", str(self.site / "project"),
                     "--build", self.build, "--lean-version", "4.36.0"]
        self.data = dict(schema=1, build=self.build, reproducible=False, recorded=False,
                         outcome="accepted", sources="as-built", declarations=["one", "two"],
                         records=12, constants=15, exportBytes=1024, exportKey="b" * 64,
                         checkers=[], comparisons=[], pages=[], inputs=[])
        for name in ["con-leche", "con-ron"]:
            sha = digest(name.encode())
            self.args.extend(["--" + name, sha])
            self.data["checkers"].append(dict(name=name, version="4.36.0", sha256=sha,
                                               answer="accepted",
                                               declarations=12, exportKey="b" * 64))
        for folder, name in [("One", "one"), ("Two", "two")]:
            directory = self.site / "project" / "Comparator" / folder
            directory.mkdir(parents=True)
            files = {"name": folder}
            for field, file in [("challenge", "Challenge.lean"), ("solution", "Solution.lean"),
                                ("config", "comparator.json")]:
                text = (folder + file).encode()
                (directory / file).write_bytes(text)
                files[field] = digest(text)
            self.data["inputs"].append(files)
            pair = [f"Comparator.{folder}.{kind}" for kind in ["Challenge", "Solution"]]
            self.args.extend(["--expect", folder, *pair, name])
            target = f"Comparator/{folder}/"
            anchor = "bp-result-" + digest("\n".join([folder, *pair, name]).encode())
            self.data["comparisons"].append(dict(
                challenge=folder, challengeModule=pair[0], solutionModule=pair[1],
                theorem=name, verdict="proved", solution="same", sorryFree=True,
                conditionsMet=True, axiomsPermitted=True, axioms=["propext"],
                permittedAxioms=["propext", "Quot.sound", "Classical.choice"],
                axiomsNotAllowed=[], headline="Project-Stats/#" + anchor.replace("bp-result-", "bp-headline-"),
                index="Comparator/#" + anchor, target=target + "#" + anchor, href=target + "#challenge-file"))
        for path in ["Project-Stats/", "Comparator/", "Comparator/One/", "Comparator/Two/"]:
            page = self.site / path / "index.html"
            page.parent.mkdir(parents=True)
            page.write_text(path, encoding="utf8")
            self.data["pages"].append(dict(path=path, sha256=digest(page.read_bytes())))

    def check(self, data, valid=False, sha=None):
        content = json.dumps(data).encode()
        (self.site / "replay-evidence.json").write_bytes(content)
        run = subprocess.run(self.args + ["--sha256", sha or digest(content)],
                             text=True, capture_output=True)
        self.assertEqual(run.returncode, 0 if valid else 1, run.stderr)

    def test_build(self):
        self.check(self.data, True)
        self.check({**self.data, "reproducible": True}, True)
        self.check({**self.data, "reproducible": True, "recorded": True})
        self.check(self.data, sha="0" * 64)
        self.check({**self.data, "build": "c" * 32})
        self.check({**self.data, "schema": True})
        self.check({**self.data, "recorded": True})
        self.check({**self.data, "declarations": ["one"]})
        self.check({**self.data, "declarations": ["one", "two", "two"]})
        self.check({**self.data, "exportKey": "c" * 64})
        self.check({**self.data, "sources": "unknown"})
        for field in self.data:
            self.check({k: v for k, v in self.data.items() if k != field})
        for field in ("checkers", "comparisons", "pages", "inputs"):
            rows = self.data[field]
            for i, row in enumerate(rows):
                other = rows[(i + 1) % len(rows)]
                for bad in [rows[:i] + rows[i+1:], rows + [row],
                            rows[:i] + [other] + rows[i+1:]]:
                    self.check({**self.data, field: bad})
        (self.site / "Comparator/One/index.html").write_bytes(b"old")
        self.check(self.data)
        (self.site / "Comparator/One/index.html").unlink()
        self.check(self.data)

    def test_single_challenge(self):
        self.args = self.args[:-5]
        self.data["comparisons"].pop()
        self.data["pages"].pop()
        self.data["inputs"].pop()
        self.check(self.data, True)
        self.check({**self.data, "comparisons": []})

    def test_inputs(self):
        for file in ["Challenge.lean", "Solution.lean", "comparator.json"]:
            path = self.site / "project" / "Comparator" / "One" / file
            content = path.read_bytes()
            path.write_bytes(content + b" ")
            self.check(self.data)
            path.unlink()
            self.check(self.data)
            path.write_bytes(content)
        self.check(self.data, True)

    def test_theorems(self):
        a, b = self.data["comparisons"]
        for key, value in dict(theorem="unrelated", challenge=b["challenge"],
                               solutionModule=b["solutionModule"], solution="differs",
                               headline=b["headline"], target=b["target"], href=b["href"],
                               conditionsMet=1, sorryFree=False, verdict="unproved",
                               axioms=["sorryAx"], permittedAxioms=["propext"],
                               axiomsNotAllowed=["x"], axiomsPermitted=False).items():
            self.check({**self.data, "comparisons": [{**a, key: value}, b]})

    def test_checkers(self):
        a, b = self.data["checkers"]
        for key, value in dict(name=b["name"], sha256=b["sha256"], exportKey="0" * 64,
                               answer="rejected", version="other", declarations=11).items():
            self.check({**self.data, "checkers": [{**a, key: value}, b]})


if __name__ == "__main__":
    unittest.main()
