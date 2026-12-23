# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude (Anthropic)

"""The license that the source headers name is in the repository, with its notice, and every
source file this fork adds says so (`fork_source_files.json`)."""

from __future__ import annotations

import hashlib
import json
import subprocess
import unittest
from pathlib import Path

PACKAGE_ROOT = Path(__file__).resolve().parents[2]

# SHA-256 of the text of the Apache License, Version 2.0, as the Apache Software Foundation
# publishes it (https://www.apache.org/licenses/LICENSE-2.0.txt).
APACHE_2_SHA256 = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"

HEADER_LINE = "Released under Apache 2.0 license as described in the file LICENSE."

SOURCE_SUFFIXES = (".lean", ".py", ".css", ".js", ".mjs", ".sh")

# The sentence of NOTICE that covers the files without a header of their own.
NOTICE_COVERS = "has no license\nheader of its own"

# The page assets that are copied into generated sites, where the repository's files are not.
LICENSED_PAGE_ASSETS = [
    "src/VersoBlueprint/Commands/comparator.css",
    "src/VersoBlueprint/Commands/lean-code.css",
    "src/VersoBlueprint/Commands/stats.css",
    "src/VersoBlueprint/Commands/work-queue.css",
    "src/VersoBlueprint/Informal/Block/node-view.css",
    "src/VersoBlueprint/Informal/Block/side-by-side.css",
    "src/VersoBlueprint/Informal/Block/side-by-side.js",
    "src/VersoBlueprint/Motion/motion.css",
    "src/VersoBlueprint/Motion/motion.js",
    "src/VersoBlueprint/Search/section-result.css",
    "src/VersoBlueprint/Search/section-result.js",
    "src/VersoBlueprint/Sidebar/sidebar.css",
    "src/VersoBlueprint/Sidebar/sidebar.js",
]


def tracked_files() -> list[str]:
    out = subprocess.run(
        ["git", "ls-files", "-z"], cwd=PACKAGE_ROOT, check=True, capture_output=True
    ).stdout
    return [name for name in out.decode().split("\0") if name]


def head_of(name: str, lines: int = 6) -> str:
    text = (PACKAGE_ROOT / name).read_text(encoding="utf-8", errors="replace")
    return "\n".join(text.splitlines()[:lines])


def fork_files() -> dict[str, list[str]]:
    path = PACKAGE_ROOT / "tests" / "harness" / "fork_source_files.json"
    return json.loads(path.read_text(encoding="utf-8"))


class LicenseTests(unittest.TestCase):
    def test_license_file_is_apache_2(self) -> None:
        text = (PACKAGE_ROOT / "LICENSE").read_bytes()
        self.assertEqual(hashlib.sha256(text).hexdigest(), APACHE_2_SHA256)

    def test_notice_names_the_upstream_project_and_covers_unheaded_files(self) -> None:
        notice = (PACKAGE_ROOT / "NOTICE").read_text(encoding="utf-8")
        self.assertIn("https://github.com/leanprover/verso-blueprint", notice)
        self.assertIn("Apache License, Version 2.0", notice)
        self.assertIn(NOTICE_COVERS, notice)

    def test_headers_name_the_license_file(self) -> None:
        # Every header that names a license names this one.
        for name in tracked_files():
            if not name.endswith(SOURCE_SUFFIXES) or not (PACKAGE_ROOT / name).is_file():
                continue
            for line in head_of(name).splitlines():
                if "license" in line.lower() and "LICENSE" in line:
                    with self.subTest(path=name):
                        self.assertIn(HEADER_LINE, line)

    def test_every_fork_source_file_is_licensed(self) -> None:
        # A file the fork adds has the header, with its authors and no copyright line, or is one
        # whose line positions a test depends on, which NOTICE covers.
        listed = fork_files()
        tracked = set(tracked_files())
        for name in listed["headed"]:
            with self.subTest(path=name):
                self.assertIn(name, tracked)
                head = head_of(name)
                self.assertIn(HEADER_LINE, head)
                self.assertIn("Authors: ", head)
                self.assertNotIn("Copyright", head)
        for name in listed["covered_by_notice"]:
            with self.subTest(path=name):
                self.assertIn(name, tracked)
                self.assertNotIn(HEADER_LINE, head_of(name))

    def test_the_list_holds_every_file_with_the_fork_header(self) -> None:
        # A new file with the fork's header form must be added to the list.
        listed = set(fork_files()["headed"])
        for name in tracked_files():
            if not name.endswith(SOURCE_SUFFIXES) or not (PACKAGE_ROOT / name).is_file():
                continue
            head = head_of(name)
            if HEADER_LINE in head and "Authors: " in head and "Copyright" not in head:
                with self.subTest(path=name):
                    self.assertIn(name, listed)

    def test_page_assets_carry_the_license(self) -> None:
        listed = set(fork_files()["headed"])
        for name in LICENSED_PAGE_ASSETS:
            with self.subTest(path=name):
                self.assertIn(name, listed)


if __name__ == "__main__":
    unittest.main()
