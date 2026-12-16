# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI), Claude Opus 5.5

"""Exercise the chapter stylesheet and proof toggles on isolated, local markup."""

from pathlib import Path

BLOCK = Path(__file__).resolve().parents[2] / "src/VersoBlueprint/Informal/Block"


def figure(name):
    return f"""<figure id="{name}" class="pilean-figure">
      <div class="pilean-figure-frame"><div class="pilean-inline-frame">
        <svg viewBox="0 0 160 90" role="img" aria-label="Triangle with a bisector">
          <path d="M4 84 80 6 156 84Z M80 6V84" fill="none" stroke="currentColor"/>
        </svg>
      </div></div>
      <figcaption class="pilean-figure-caption">The bisector meets the base.
        <div class="pilean-figure-source"><span class="pilean-source-item">
          <span>Illustration</span> <span style="width: 100%">of a long name</span></span></div>
      </figcaption>
    </figure>"""


def chapter(page):
    css = (BLOCK / "side-by-side.css").read_text(encoding="utf-8")
    js = (BLOCK / "side-by-side.js").read_text(encoding="utf-8")
    math = (BLOCK.parents[3] / "static-web/math.js").read_text(encoding="utf-8")
    page.emulate_media(reduced_motion="reduce")
    page.set_content("""<!doctype html>
<meta name="verso-blueprint-default-style" content="sbs">
<style>
:root { --verso-structure-font-family: system-ui; --bp-code-text-size: 1rem }
html { color: rgb(17, 24, 39); background: rgb(250, 248, 243) }
html[data-theme="dark"] { color-scheme: dark; color: rgb(223, 226, 231); background: rgb(25, 31, 32) }
body { margin: 0 }
.pilean-figure { margin: 1.75rem 0; max-width: 100% }
.pilean-inline-frame svg { display: block; width: 100% }
.pilean-figure-caption { text-align: center; margin: .7rem auto 0; max-width: 20rem; font: .9rem system-ui }
.pilean-figure-source, .pilean-source-item { display: flex; flex-wrap: wrap; justify-content: center }
.bp_math.display { display: block; text-align: center; overflow-x: auto }
</style><style>""" + css + """</style>
<main><section>
<div class="bp_sbs_run"><div class="bp_sbs" data-bp-node="triangle">
<div class="bp_sbs_grid">
<div class="bp_sbs_informal">
  <div class="bp_wrapper"><div class="bp_heading">
    <div class="bp_heading_title_row_statement"><span class="bp_caption">Proposition</span>
    <span class="bp_label">1.</span></div></div>
    <div class="bp_content"><p>Let the two legs have equal length.</p></div>
  </div>
  <details class="bp_wrapper bp_kind_proof_wrapper" data-bp-facet="proof">
    <summary class="bp_heading"><div class="bp_heading_title_row">
      <span class="bp_caption">Proof</span></div></summary>
    <div class="bp_content bp_kind_proof_content">""" + figure("paired") + """
      <p id="reason">Reflection in the perpendicular bisector exchanges the two endpoints.
      The apex is fixed because it is equidistant from both endpoints.</p>
      <span class="bp_math display bp_math_static"><svg width="900" height="24"
        viewBox="0 0 900 24" role="img" aria-label="Equal lengths"></svg></span>
    </div>
  </details>
</div>
<div class="bp_sbs_formal"><div class="bp_decl_source">
  <div class="bp_decl_source_meta"><a href="#reason" class="bp_decl_source_path">""" + (
        "Long.Name." * 22
    ) + """lean</a></div>
  <code class="hl lean block"><span class="bp_code_line">theorem reflection := by</span></code>
  <details class="bp_decl_source_proof"><summary>Lean proof</summary>
    <code class="hl lean block"><span class="bp_code_line" style="--bp-indent:80">exact """ + (
        "many_names_" * 22
    ) + """</span></code>
  </details>
</div></div>
</div></div></div>""" + figure("standalone") + """
<figure class="pilean-figure" id="motion"><div class="pilean-figure-frame">
  <picture class="pilean-figure-motion">
    <img src="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg'/%3E"
         alt="A rotating shape" width="140" height="80">
  </picture>
</div><figcaption class="pilean-figure-caption">A turn</figcaption></figure>
</section></main><script>""" + js + "</script><script>" + math + "</script>")


def test_proposition_text_face(page):
    """Statements, proofs and captions have the face and the size of the prose; headings do not."""
    chapter(page)
    page.locator(".bp_kind_proof_wrapper summary").press("Enter")
    faces = page.evaluate("""() => {
        const prose = document.createElement('p');
        document.querySelector('main section').prepend(prose);
        return [prose, ...document.querySelectorAll('.bp_content > p, #paired figcaption')].map(e =>
            [getComputedStyle(e).fontFamily, getComputedStyle(e).fontSize]);
    }""")
    assert len(faces) == 4 and "KaTeX_Main" in faces[0][0]
    assert all(face == faces[0] for face in faces)
    for control in (".bp_caption", ".pilean-figure-source"):
        assert page.evaluate("s => getComputedStyle(document.querySelector(s)).fontFamily", control) == "system-ui"
    page.evaluate("document.documentElement.style.setProperty('--bp-sbs-text-font-family', 'Georgia')")
    assert page.evaluate("getComputedStyle(document.querySelector('#reason')).fontFamily") == "Georgia"


def test_proposition_geometry(page):
    chapter(page)
    page.set_viewport_size({"width": 1440, "height": 900})
    page.locator(".bp_kind_proof_wrapper summary").press("Enter")
    assert page.evaluate("""() => {
        const bounds = s => document.querySelector(s).getBoundingClientRect();
        const column = bounds('.bp_sbs_informal'), same = (a, b) => Math.abs(a - b) < 1;
        return same(bounds('#paired .pilean-figure-frame').width, column.width) &&
          bounds('#paired .pilean-figure-frame').bottom <= bounds('#paired figcaption').top &&
          bounds('#paired').bottom <= bounds('#reason').top &&
          same(bounds('#reason').width, column.width) &&
          column.right < bounds('.bp_sbs_formal').left &&
          same(bounds('#standalone .pilean-figure-frame').width, 768) &&
          same(bounds('#standalone figcaption').left, bounds('#standalone .pilean-figure-frame').left) &&
          bounds('#standalone .pilean-figure-frame').bottom <= bounds('#standalone figcaption').top;
    }""")
    assert page.evaluate("""() => [...document.querySelectorAll('figcaption, .pilean-figure-source')]
        .every(e => getComputedStyle(e).textAlign === 'start')""")
    assert page.evaluate("""() => [...document.querySelectorAll('.pilean-source-item > span')]
        .every(e => { const text = document.createRange(); text.selectNodeContents(e);
          return Math.abs(text.getBoundingClientRect().left - 
            e.closest('.pilean-figure-source').getBoundingClientRect().left) < 1; })""")
    for width, size in [(320, 16), (800, 24), (1440, 32)]:
        page.set_viewport_size({"width": width, "height": 900})
        page.evaluate("size => document.documentElement.style.fontSize = size + 'px'", size)
        assert page.evaluate("""() => {
            const bounds = s => document.querySelector(s).getBoundingClientRect();
            return bounds('.bp_sbs_informal').bottom <= bounds('.bp_sbs_formal').top &&
                document.documentElement.scrollWidth <= innerWidth &&
                bounds('#motion img').width === 140 &&
                bounds('#motion figcaption').top >= bounds('#motion img').bottom;
        }""")
        if width == 320:
            assert page.evaluate("""() =>
                document.querySelector('#paired').getBoundingClientRect().bottom <=
                document.querySelector('#reason').getBoundingClientRect().top""")
    page.set_viewport_size({"width": 1440, "height": 900})
    page.evaluate("document.querySelector('main').style.width = '300px'")
    assert page.evaluate("document.querySelector('main').scrollWidth <= 300")


def test_proposition_controls(page):
    chapter(page)
    page.keyboard.press("Tab")
    assert page.evaluate("""() => document.activeElement.matches('summary:focus-visible') &&
        parseFloat(getComputedStyle(document.activeElement).outlineWidth) >= 2""")
    page.keyboard.press("Enter")
    assert page.evaluate("""() => document.querySelectorAll('details[open]').length === 2 &&
        !document.getAnimations().length && document.activeElement.ariaExpanded === 'true'""")
    page.keyboard.press("Space")
    assert page.evaluate("document.querySelectorAll('details[open]').length === 0")
    page.emulate_media(media="print")
    assert page.evaluate("""() => [...document.querySelectorAll('#reason, .bp_decl_source_proof code')]
        .every(el => el.checkVisibility() && el.getBoundingClientRect().height > 0)""")
    for theme, paper in (("light", "rgba(0, 0, 0, 0)"), ("dark", "rgb(255, 255, 255)")):
        assert page.evaluate("""theme => {
            document.documentElement.dataset.theme = theme;
            const style = getComputedStyle(document.querySelector('.bp_sbs_grid'));
            return [style.color, style.backgroundColor];
        }""", theme) == ["rgb(0, 0, 0)", paper]
    page.emulate_media(media="screen")
    assert page.evaluate("document.querySelectorAll('details[open]').length === 0")


def test_equation_keyboard_scroll(page):
    chapter(page)
    page.set_viewport_size({"width": 360, "height": 900})
    page.locator(".bp_kind_proof_wrapper summary").press("Enter")
    page.wait_for_function("document.querySelector('.bp_math').tabIndex === 0")
    page.keyboard.press("Tab")
    assert page.evaluate("document.activeElement.matches('.bp_math')")
    page.keyboard.press("ArrowRight")
    page.wait_for_function("document.activeElement.scrollLeft > 0")
    page.keyboard.press("Tab")
    assert page.evaluate("document.activeElement.matches('.bp_decl_source_path')")
    page.set_viewport_size({"width": 2300, "height": 900})
    page.wait_for_function("!document.querySelector('.bp_math').hasAttribute('tabindex')")


def test_proposition_palette(page):
    """Nodes and equations have no surface of their own and take the page's text colour."""
    chapter(page)
    page.locator(".bp_kind_proof_wrapper summary").press("Enter")
    for theme in ("light", "dark"):
        paper, ink, surfaces, colors = page.evaluate("""theme => {
            document.documentElement.dataset.theme = theme;
            const style = s => getComputedStyle(document.querySelector(s));
            return [style('html').backgroundColor, style('html').color,
              ['.bp_sbs_grid', '.bp_math'].map(s => [style(s).backgroundColor, style(s).borderInlineStartWidth]),
              ['#reason', '.bp_math', '.bp_label', '.bp_decl_source_meta', '.bp_decl_source_path']
                .map(s => style(s).color)];
        }""", theme)
        assert surfaces == [["rgba(0, 0, 0, 0)", "0px"]] * 2
        assert colors[:2] == [ink, ink]
        for text in colors:
            lighter, darker = sorted((luminance(text), luminance(paper)), reverse=True)
            assert (lighter + 0.05) / (darker + 0.05) >= 4.5, (theme, text, paper)


def luminance(rgb):
    def linear(c):
        v = int(c) / 255
        return v / 12.92 if v <= 0.04045 else ((v + 0.055) / 1.055) ** 2.4

    r, g, b = map(linear, rgb.removeprefix("rgb(").removesuffix(")").split(","))
    return 0.2126 * r + 0.7152 * g + 0.0722 * b


def test_source_path_style_switch(page):
    chapter(page)
    page.locator(".bp_kind_proof_wrapper summary").press("Enter")
    for width, size in [(360, 16), (1440, 32)]:
        page.set_viewport_size({"width": width, "height": 900})
        page.evaluate("size => document.documentElement.style.fontSize = size + 'px'", size)
        for style in ("sbs", "plain", "sbs"):
            page.evaluate("style => document.documentElement.dataset.bpStyle = style", style)
            assert page.evaluate("document.documentElement.scrollWidth") <= width
            assert page.evaluate("""() => {
                const path = document.querySelector('.bp_decl_source_path');
                return path.getBoundingClientRect().right <= innerWidth &&
                    path.textContent === 'Long.Name.'.repeat(22) + 'lean';
            }""")


def resize_text(page, size):
    return page.evaluate("""size => {
        document.documentElement.style.fontSize = size + 'px';
        return new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(() => {
            const box = document.querySelector('.bp_math');
            resolve([box.scrollWidth > box.clientWidth, box.getAttribute('tabindex')]);
        })));
    }""", size)


def open_equation(page, size):
    chapter(page)
    page.set_viewport_size({"width": 360, "height": 900})
    page.evaluate("""size => {
        document.documentElement.style.fontSize = size + 'px';
        document.querySelector('.bp_math svg').setAttribute('width', '20em');
        window.loopErrors = [];
        window.addEventListener('error', e => loopErrors.push(e.message));
    }""", size)
    page.locator(".bp_kind_proof_wrapper summary").press("Enter")
    page.wait_for_function("document.querySelector('.bp_math').clientWidth > 0")


def test_equation_text_enlargement(page):
    open_equation(page, 16)
    assert resize_text(page, 16) == [False, None]
    assert resize_text(page, 32) == [True, "0"]
    page.keyboard.press("Tab")
    assert page.evaluate("document.activeElement.matches('.bp_math')")
    page.keyboard.press("ArrowRight")
    page.wait_for_function("document.activeElement.scrollLeft > 0")
    for _ in range(3):
        assert resize_text(page, 16) == [False, "-1"]
        assert page.evaluate("document.activeElement.matches('.bp_math')")
        assert resize_text(page, 32) == [True, "0"]
    assert resize_text(page, 16) == [False, "-1"]
    assert page.evaluate("document.activeElement.matches('.bp_math')")
    page.keyboard.press("Tab")
    assert page.evaluate("document.activeElement.matches('.bp_decl_source_path')")
    assert page.evaluate("!document.querySelector('.bp_math').hasAttribute('tabindex')")
    assert page.evaluate("loopErrors") == []


def test_equation_text_reduction(page):
    open_equation(page, 32)
    assert resize_text(page, 32) == [True, "0"]
    assert resize_text(page, 16) == [False, None]
    page.keyboard.press("Tab")
    assert page.evaluate("document.activeElement.matches('.bp_decl_source_path')")
    page.evaluate("document.querySelector('.bp_math').tabIndex = -1")
    assert resize_text(page, 32) == [True, "-1"]
    assert resize_text(page, 16) == [False, "-1"]
    assert page.evaluate("loopErrors") == []

def test_equation_resize_stability(page):
    open_equation(page, 32)
    assert resize_text(page, 32) == [True, "0"]
    page.evaluate("""() => {
        window.changes = 0;
        const box = document.querySelector('.bp_math');
        const observer = new MutationObserver(records => changes += records.length);
        observer.observe(box, {attributeFilter: ['tabindex']});
    }""")
    for size in (24, 28, 32, 24):
        assert resize_text(page, size) == [True, "0"]
    assert page.evaluate("changes") == 0
    assert page.evaluate("loopErrors") == []
