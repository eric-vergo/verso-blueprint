# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude Opus 5.5

"""The site title and Verso's search in the sidebar, with Verso's stylesheets: the result list is
inside the window and above the page, and every text of the search is readable. In Chromium and in
WebKit, the engine of Safari."""

from pathlib import Path
import re

import pytest

ROOT = Path(__file__).resolve().parents[2]
VERSO = ROOT / ".lake/packages/verso"
RESULT = """<li role="option" class="search-result" %s><a class="search-result-link" href="#r">
  <p>A <em>result</em> with a long name in this chapter</p><p class="domain">Section</p></a></li>"""
SEARCH = """<div id="search-wrapper" class="verso-search-results"><div class="combobox combobox-list">
  <div class="group"><div class="cb_edit" contenteditable="true" role="searchbox"
    placeholder="Search..."></div></div>
  <ul role="listbox">%s%s<li class="more-results">Showing 2/2 results</li></ul></div></div>""" % (
    RESULT % "", RESULT % "")
STATUS = '<span role="status">Search unavailable. Try reloading.</span>'

# The contrast of the text of `e` (or of its pseudo-element) with the colours painted behind it.
CONTRAST = """(e, pseudo) => {
  const pen = document.createElement('canvas').getContext('2d');
  const rgba = colour => { pen.clearRect(0, 0, 1, 1); pen.fillStyle = colour;
    pen.fillRect(0, 0, 1, 1); return [...pen.getImageData(0, 0, 1, 1).data]; };
  const over = (top, under) => under.map((v, i) => top[i] * top[3] / 255 + v * (1 - top[3] / 255));
  const layers = [];
  for (let p = e; p; p = p.parentElement) layers.unshift(rgba(getComputedStyle(p).backgroundColor));
  const back = layers.reduce((under, top) => over(top, under), [255, 255, 255]);
  const light = c => c.reduce((sum, v, i) => { v /= 255;
    return sum + [0.2126, 0.7152, 0.0722][i] * (v <= 0.04045 ? v / 12.92 : ((v + 0.055) / 1.055) ** 2.4);
  }, 0);
  const text = over(rgba(getComputedStyle(e, pseudo).color), back);
  const [a, b] = [light(text), light(back)].sort((x, y) => y - x);
  return (a + 0.05) / (b + 0.05);
}"""


@pytest.fixture(scope="module", params=["chromium", "webkit"])
def engine(request, playwright_instance):
    try:
        browser = getattr(playwright_instance, request.param).launch()
    except Exception as err:
        pytest.skip(f"Playwright's {request.param} is not available: {err}")
    yield browser
    browser.close()


def styles(scheme: str) -> str:
    """Verso's page and search styles and, in the dark theme, the blueprint's colours."""
    page = (VERSO / "src/verso-manual/VersoManual/Html/Style.lean").read_text(encoding="utf-8")
    base = re.search(r'basePageStyle : String := r(#+)"(.*?)"\1', page, re.S)
    assert base and ".header-title" in base.group(2)
    out = base.group(2) + (VERSO / "static-web/search/search-box.css").read_text(encoding="utf-8")
    if scheme == "dark":
        common = (ROOT / "src/VersoBlueprint/Commands/Common.lean").read_text(encoding="utf-8")
        colours = dict(re.findall(r'\("(--verso-[a-z-]+-color)", "(#[0-9a-f]+)"\)', common))
        assert {"--verso-background-color", "--verso-selected-color"} <= colours.keys()
        out += "html[data-theme] {" + "".join(f"{k}: {v};" for k, v in colours.items()) + "}"
    return out


@pytest.fixture
def blueprint(engine):
    """Opens a page with the sidebar, whose header holds the title and `search`."""
    pages = []

    def opened(width: int, scheme: str, search: str = SEARCH):
        page = engine.new_page(viewport={"width": width, "height": 900}, color_scheme=scheme)
        pages.append(page)
        page.set_content(f"""<!DOCTYPE html><html data-theme="{scheme}"><head>
          <meta name="verso-blueprint-sidebar" content="1"><style>{styles(scheme)}</style></head><body>
          <header><div class="header-logo-wrapper"></div><div class="header-title-wrapper">
            <a href="#" class="header-title"><h1>A site title that needs two lines</h1></a></div>
            {search}</header>
          <div class="with-toc"><nav id="toc"></nav><main><p>{"The page. " * 900}</p></main></div>
          </body></html>""")
        page.add_style_tag(path=ROOT / "src/VersoBlueprint/Sidebar/sidebar.css")
        return page

    yield opened
    for page in pages:
        page.close()


def readable(locator, pseudo=None):
    for k in range(locator.count()):
        ratio = locator.nth(k).evaluate(CONTRAST, pseudo)
        assert ratio >= 4.5, f"{locator.nth(k).evaluate('e => e.outerHTML')}: {ratio:.2f}"


WIDTHS = [1440, 900, 700, 390]


@pytest.mark.parametrize("scheme", ["light", "dark"])
@pytest.mark.parametrize("width", WIDTHS)
def test_result_list_is_inside_the_window(blueprint, width: int, scheme: str):
    page = blueprint(width, scheme)
    page.locator("[role=listbox]").evaluate("e => { e.style.display = 'block'; }")
    place = page.evaluate("""() => {
      const list = document.querySelector('[role=listbox]'), r = list.getBoundingClientRect();
      const corners = [[r.left + 4, r.top + 4], [r.right - 4, r.top + 4], [r.left + 4, r.bottom - 4],
        [r.right - 4, r.bottom - 4]];
      return {left: r.left, right: r.right, width: document.documentElement.clientWidth,
        box: document.querySelector('[role=searchbox]').getBoundingClientRect().left,
        above: corners.every(([x, y]) => list.contains(document.elementFromPoint(x, y)))}; }""")
    assert 0 <= place["left"] and place["right"] <= place["width"], place
    assert place["above"], place
    if width > 700:
        assert place["left"] == place["box"], place


@pytest.mark.parametrize("scheme", ["light", "dark"])
@pytest.mark.parametrize("width", WIDTHS)
def test_search_is_readable(blueprint, width: int, scheme: str):
    page = blueprint(width, scheme)
    box = page.get_by_role("searchbox")
    readable(box, "::before")
    box.hover()
    readable(box, "::before")
    # The classes and the attribute that Verso's script sets.
    page.locator(".group").evaluate("e => e.classList.add('focus')")
    readable(box, "::before")
    box.evaluate("e => { e.textContent = 'result'; }")
    readable(box)
    page.locator("[role=listbox]").evaluate("""e => { e.style.display = 'block';
      e.classList.add('focus'); e.firstElementChild.setAttribute('aria-selected', 'true'); }""")
    readable(page.locator("[role=listbox] p, [role=listbox] em, .more-results"))


@pytest.mark.parametrize("scheme", ["light", "dark"])
@pytest.mark.parametrize("width", WIDTHS)
@pytest.mark.parametrize("search", [SEARCH, STATUS], ids=["box", "status"])
def test_title_stands_beside_or_above_the_search(blueprint, width: int, scheme: str, search: str):
    page = blueprint(width, scheme, search)
    title = page.locator(".header-title h1").bounding_box()
    other = page.locator("#search-wrapper, [role=status]").bounding_box()
    assert title and other and title["width"] >= 80
    # The link clips the title it holds.
    assert page.locator(".header-title").evaluate("e => e.scrollWidth <= e.clientWidth")
    if width > 700:
        assert title["x"] + title["width"] <= 288 and title["y"] + title["height"] <= other["y"]
    else:
        assert title["x"] + title["width"] <= other["x"]
    if search is STATUS:
        readable(page.get_by_role("status"))
