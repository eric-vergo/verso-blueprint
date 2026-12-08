# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude (Anthropic)

"""The licence that the source headers name is in the repository, with its notice."""

from __future__ import annotations

import hashlib
import subprocess
import unittest
from pathlib import Path

PACKAGE_ROOT = Path(__file__).resolve().parents[2]

# SHA-256 of the text of the Apache License, Version 2.0, as the Apache Software Foundation
# publishes it (https://www.apache.org/licenses/LICENSE-2.0.txt).
APACHE_2_SHA256 = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"

HEADER_LINE = "Released under Apache 2.0 license as described in the file LICENSE."

PAGE_ASSET_SUFFIXES = (".css", ".js", ".mjs")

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
    "src/VersoBlueprint/Sidebar/sidebar.css",
    "src/VersoBlueprint/Sidebar/sidebar.js",
]


def tracked_files() -> list[Path]:
    out = subprocess.run(
        ["git", "ls-files", "-z"], cwd=PACKAGE_ROOT, check=True, capture_output=True
    ).stdout
    return [PACKAGE_ROOT / name for name in out.decode().split("\0") if name]


class LicenceTests(unittest.TestCase):
    def test_licence_file_is_apache_2(self) -> None:
        text = (PACKAGE_ROOT / "LICENSE").read_bytes()
        self.assertEqual(hashlib.sha256(text).hexdigest(), APACHE_2_SHA256)

    def test_notice_names_the_upstream_project(self) -> None:
        notice = (PACKAGE_ROOT / "NOTICE").read_text(encoding="utf-8")
        self.assertIn("https://github.com/leanprover/verso-blueprint", notice)
        self.assertIn("Apache License, Version 2.0", notice)

    def test_headers_name_the_licence_file(self) -> None:
        # Every header that names a licence names this one, and the file exists.
        for path in tracked_files():
            if path.suffix not in (".lean", ".py") + PAGE_ASSET_SUFFIXES or not path.is_file():
                continue
            head = path.read_text(encoding="utf-8", errors="replace").splitlines()[:6]
            for line in head:
                if "license" in line.lower() and "LICENSE" in line:
                    with self.subTest(path=str(path.relative_to(PACKAGE_ROOT))):
                        self.assertIn(HEADER_LINE, line)
                        self.assertTrue((PACKAGE_ROOT / "LICENSE").is_file())

    def test_page_assets_carry_the_licence(self) -> None:
        # These page assets are copied into generated sites, where the repository's files are
        # not: each says under which licence it is released and who wrote it, and claims no
        # copyright.
        for name in LICENSED_PAGE_ASSETS:
            head = "\n".join((PACKAGE_ROOT / name).read_text(encoding="utf-8").splitlines()[:5])
            with self.subTest(path=name):
                self.assertIn(HEADER_LINE, head)
                self.assertIn("Authors: ", head)
                self.assertNotIn("Copyright", head)


if __name__ == "__main__":
    unittest.main()
