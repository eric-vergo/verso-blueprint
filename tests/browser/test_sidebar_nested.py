# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude Opus 5.5

"""The sidebar of a page below a chapter, where Verso closes the list of the book."""

from pathlib import Path
import re

from playwright.sync_api import Page
import pytest

ROOT = Path(__file__).resolve().parents[2]
SIDEBAR = ROOT / "src/VersoBlueprint/Sidebar"
VERSO = ROOT / ".lake/packages/verso/src/verso-manual/VersoManual/Html/Style.lean"


def toc(identifier: str, book: str, title: str, rows: str, checked: str = "") -> str:
    """One list of Verso's table of contents, closed unless `checked`."""
    return f"""<div class="split-toc {book}"><div class="title">
      <label for="{identifier}" class="toggle-split-toc">
        <input type="checkbox" id="{identifier}" {checked}></label>
      <span>{title}</span></div><table><tbody>{rows}</tbody></table></div>"""


@pytest.mark.parametrize("width", [1280, 390])
@pytest.mark.parametrize("scheme", ["light", "dark"])
@pytest.mark.parametrize("script", [True, False])
def test_book_list_on_a_nested_page(page: Page, width: int, scheme: str, script: bool):
    """The list of the book and the current entry are visible, with the sidebar script and
    without it."""
    style = re.search(r'basePageStyle : String := r(#+)"(.*?)"\1', VERSO.read_text(encoding="utf-8"), re.S)
    assert style and ".toggle-split-toc" in style.group(2)
    page.set_viewport_size({"width": width, "height": 900})
    page.emulate_media(color_scheme=scheme)
    chapter = '<tr class="numbered current"><td class="num">1.</td><td><a href="#c">One</a></td></tr>'
    section = '<tr class="numbered current"><td class="num">1.1.</td><td><a href="#s">Deep</a></td></tr>'
    # The checkbox `toggle-toc` opens the sidebar on a narrow screen.
    page.set_content(f"""<!DOCTYPE html><html data-theme="{scheme}"><head>
      <meta name="verso-blueprint-sidebar" content="1"><style>{style.group(2)}</style></head><body>
      <script id="verso-blueprint-sidebar-config" type="application/json">{{}}</script>
      <input type="checkbox" id="toggle-toc" checked>
      <div class="with-toc"><nav id="toc"><div class="split-tocs">
      {toc("book", "book", "The book", chapter)}{toc("chapter", "", "One", section, "checked")}
      </div></nav><main></main></div></body></html>""")
    page.add_style_tag(path=SIDEBAR / "sidebar.css")
    if script:
        page.evaluate("""() => { window.versoBlueprintSidebarOutline = {entries: [
          {title: 'One', href: '#c', number: '1.', children: [{title: 'Deep', href: '#s', number: '1.1.'}]}]};
          location.hash = '#s'; }""")
        page.add_script_tag(path=SIDEBAR / "sidebar.js")
        current = page.locator(".bp_tree_link[aria-current=page]")
        current.wait_for()
        assert "Deep" in current.inner_text()
    else:
        current = page.locator(".split-toc:not(.book) tr.current a")
        assert page.locator(".split-toc.book tr.current a").is_visible()
    assert page.locator(".split-toc.book > table").is_visible()
    assert current.is_visible()
