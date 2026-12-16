# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo (Two-Circle Solutions), GPT-6.3 Astra (OpenAI)
"""Check a generated chapter with highlighted Lean code under a site prefix."""

from __future__ import annotations

import argparse
from html.parser import HTMLParser
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.parse import unquote, urljoin, urlsplit


SCRIPTS = {"popper.min.js", "tippy.umd.min.js", "verso-highlighted-code.js"}
STYLES = {"tippy.css", "tippy-border.css", "verso-highlighted-code.css"}


class Chapter(HTMLParser):
    # With scripting enabled, markup in noscript is text.
    CDATA_CONTENT_ELEMENTS = HTMLParser.CDATA_CONTENT_ELEMENTS + (
        "noscript", "textarea", "title", "iframe"
    )

    def __init__(self, root: Path, page: Path):
        super().__init__()
        self.root = root.resolve()
        self.base = page.resolve().relative_to(self.root).as_posix()
        self.has_base = False
        self.template_depth = 0
        self.seen: set[str] = set()
        self.order: list[tuple[bool, str]] = []

    def handle_endtag(self, tag):
        if tag == "template" and self.template_depth:
            self.template_depth -= 1

    def handle_starttag(self, tag, attrs):
        if tag == "template":
            self.template_depth += 1
        if self.template_depth:
            return
        fields = dict(attrs)
        if tag == "base" and "href" in fields:
            if self.has_base:
                raise ValueError("Multiple base elements with href")
            self.has_base = True
            self.base = self.local_url(fields["href"] or "")
            return
        if tag == "script":
            ref = fields.get("src")
            required = SCRIPTS
        elif tag == "link" and "stylesheet" in (fields.get("rel") or "").lower().split():
            ref = fields.get("href")
            required = STYLES
        else:
            return
        if not ref:
            return
        path = self.root / unquote(urlsplit(self.local_url(ref)).path)
        if (
            not path.resolve().is_relative_to(self.root)
            or not path.is_file()
            or not path.stat().st_size
        ):
            raise ValueError(f"Missing, empty or out-of-site asset: {ref}")
        name = path.name
        if name in required:
            if name in self.seen:
                raise ValueError(f"Duplicate asset: {name}")
            self.seen.add(name)
            kind = (fields.get("type") or "").strip().lower()
            if name in SCRIPTS:
                if "nomodule" in fields:
                    raise ValueError(f"Inactive script: {name}")
                if "async" in fields or kind not in {"", "text/javascript", "application/javascript"}:
                    raise ValueError(f"Expected an ordered classic script: {name}")
                self.order.append(("defer" in fields, name))
            else:
                # Verso emits unconditional stylesheets for highlighted code.
                media = (fields.get("media") or "").strip().lower()
                if (
                    "disabled" in fields
                    or "alternate" in fields["rel"].lower().split()
                    or kind not in {"", "text/css"}
                    or media not in {"", "all", "screen"}
                ):
                    raise ValueError(f"Expected an active screen stylesheet: {name}")

    def local_url(self, ref: str) -> str:
        url = urlsplit(ref)
        if url.scheme or url.netloc or ref.startswith("/") or "\\" in ref:
            raise ValueError(f"Expected a site-relative asset URL: {ref}")
        # Resolve at a non-root mount so that climbing above the site fails.
        prefix = "https://example.invalid/book/"
        resolved = urljoin(prefix + self.base, ref)
        if not resolved.startswith(prefix):
            raise ValueError(f"Asset outside the site: {ref}")
        return resolved[len(prefix):]


def check(root: Path, page: Path) -> None:
    chapter = Chapter(root, page)
    chapter.feed(page.read_text(encoding="utf-8"))
    chapter.close()
    missing = (SCRIPTS | STYLES) - chapter.seen
    if missing:
        raise ValueError(f"Missing chapter assets: {', '.join(sorted(missing))}")
    # Deferred scripts execute after parser-blocking scripts, in document order.
    scripts = [name for _, name in sorted(chapter.order, key=lambda item: item[0])]
    if scripts.index("popper.min.js") > scripts.index("tippy.umd.min.js"):
        raise ValueError("Popper must load before Tippy")


def self_test() -> None:
    with TemporaryDirectory() as folder:
        root = Path(folder)
        page = root / "Introduction" / "Examples" / "index.html"
        page.parent.mkdir(parents=True)
        for name in SCRIPTS | STYLES:
            (root / name).write_text("/* fixture */", encoding="utf-8")
        popper = '<script src="popper.min.js"></script>'
        tippy = '<script src="tippy.umd.min.js"></script>'
        html = (
            '<head><base href="../../">' + popper + tippy
            + '<script src="verso-highlighted-code.js"></script>'
            + '<link rel="stylesheet" href="tippy.css">'
            + '<link rel="stylesheet" href="tippy-border.css">'
            + '<link rel="stylesheet" href="verso-highlighted-code.css"></head>'
        )
        page.write_text(html, encoding="utf-8")
        check(root, page)

        inert = (
            '<template><template><base href="./"></template>' + tippy + '</template>'
            + '<noscript><link rel="stylesheet" href="tippy.css"></noscript>'
        )
        page.write_text(html.replace(popper, inert + popper), encoding="utf-8")
        check(root, page)

        def reject(markup: str, expected: str) -> None:
            page.write_text(markup, encoding="utf-8")
            try:
                check(root, page)
            except ValueError as error:
                if expected in str(error):
                    return
                raise
            raise AssertionError(f"Expected failure containing {expected!r}")

        reject(html.replace(popper + tippy, tippy + popper), "Popper must load before")
        reject(html.replace(popper, popper.replace("src", "defer src")), "Popper must load before")
        reject(html.replace("tippy.css", "/tippy.css"), "site-relative")
        reject(html.replace(tippy, ""), "Missing chapter assets: tippy.umd.min.js")
        reject(html.replace(popper, popper.replace("src", "async src")), "ordered classic")
        reject(html.replace("tippy.css", "https://example.org/tippy.css"), "site-relative")
        reject(html.replace("../../", "../../../"), "outside the site")
        reject(html.replace(tippy, tippy + tippy), "Duplicate asset")
        reject(html.replace("<head>", '<head><base href="./">'), "Multiple base")
        reject(html.replace(popper, popper + '<base href="./">'), "Multiple base")
        reject(html.replace(tippy, tippy.replace("src", "nomodule src")), "Inactive script")
        for wrapper in ("template", "noscript"):
            wrapped = f"<{wrapper}>{tippy}</{wrapper}>"
            reject(html.replace(tippy, wrapped), "Missing chapter assets: tippy.umd.min.js")
        css = 'href="tippy.css"'
        for attr in ("disabled", 'media="print"', 'type="text/plain"'):
            reject(html.replace(css, f"{attr} {css}"), "active screen stylesheet")
        reject(html.replace('rel="stylesheet"', 'rel="alternate stylesheet"'), "active screen")
        (root / "tippy.css").write_bytes(b"")
        reject(html, "out-of-site asset: tippy.css")
        (root / "tippy.css").unlink()
        reject(html, "out-of-site asset: tippy.css")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--self-test", action="store_true")
    mode.add_argument("--chapter", nargs=2, type=Path, metavar=("SITE_ROOT", "HTML_FILE"))
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        check(*args.chapter)
