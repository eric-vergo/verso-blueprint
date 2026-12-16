# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)

"""Fragment navigation on a synthetic outline and nested proof, without a site build."""

from pathlib import Path

ROOT = Path(__file__).resolve().parents[2] / "src" / "VersoBlueprint"
HOME = "https://fixture.invalid/index.html"
PAGE = "https://fixture.invalid/chapter/index.html"
BAD = "#%E0%A4%A"


def fixture():
    sidebar = (ROOT / "Sidebar/sidebar.js").read_text(encoding="utf-8")
    details = (ROOT / "Commands/open-target-details.mjs").read_text(encoding="utf-8")
    return """<!doctype html><meta charset="utf-8"><base href="/">
<script type="application/json" id="verso-blueprint-sidebar-config">{}</script>
<nav id="toc">
  <a class="toc-title" href="index.html">Title</a>
  <div class="split-toc book"><table><tbody></tbody></table></div>
</nav>
<h2 id="a" tabindex="-1">First</h2><h2 id="b" tabindex="-1">Second</h2>
<a href="index.html#%CE%B2" id="jump">Go to proof</a>
<a id="repeat" href="index.html#outer"><span>Read proof</span></a>
<details id="outer"><summary>Proof</summary>
  <details id="inner"><summary>Step</summary><p id="β">Done</p></details>
</details>
<script>
window.versoBlueprintSidebarOutline = {entries: [
  {title:"First", href:"index.html#a"},
  {title:"Second", href:"https://fixture.invalid/index.html#b"},
  {title:"Closed", href:"index.html#part", children:[
    {title:"Proof", href:"index.html#β"}]},
  {title:"Other", href:"index.html#other", children:[
    {title:"Aside", href:"index.html#aside"}]},
  {title:"Chapter", page:"chapter/", href:"chapter/index.html", children:[
    {title:"Part", href:"chapter/index.html#part"}]}
]};
window.hashListeners = 0;
window.clickListeners = 0;
const listen = window.addEventListener;
window.addEventListener = function(type, ...args) {
  if (type === "hashchange") ++hashListeners;
  if (type === "click") ++clickListeners;
  listen.call(this, type, ...args);
};
</script>
<script>""" + sidebar + """</script>
<script type="module">""" + details + """
installOpenTargetDetails();
installOpenTargetDetails();
window.installForTest = installOpenTargetDetails;
</script>"""


def pages():
    html = fixture()
    result = {HOME: html, PAGE: html}
    for site in ("a", "b"):
        for path, base in (("index.html", "./"), ("spare/index.html", "../")):
            url = f"https://fixture.invalid/{site}/{path}"
            book = html.replace('<base href="/">', f'<base href="{base}">')
            if base == "../":
                book = book.replace('class="toc-title" href="index.html"', 'class="toc-title" href="./"')
            result[url] = book.replace("<nav", """
              <style>#toc {height: 100px; overflow: auto} #toc table {margin-bottom: 600px}</style>
              <nav""")
    proof = """<a href="#proof" id="read">Read proof</a>
      <div class="bp_sbs" data-bp-node="node"><div class="bp_sbs_grid">
        <div class="bp_sbs_informal">
          <details id="proof" class="bp_kind_proof_wrapper"><summary>Proof</summary>Text</details>
        </div>
        <div class="bp_sbs_formal">
          <details class="bp_decl_source_proof"><summary>Lean proof</summary>Code</details>
        </div>
      </div></div>"""
    script = (ROOT / "Informal/Block/side-by-side.js").read_text(encoding="utf-8")
    chapter = html.replace('<base href="/">', '').replace('<h2 id="a"', proof + '<h2 id="a"')
    combined = chapter.replace(
        '<script type="module">', '<script>' + script + '</script><script type="module">')
    result[HOME + "?paired"] = combined
    result[HOME + "?alone"] = combined.split('<script type="module">')[0]
    return result


def load(page, url):
    errors = []
    page.on("pageerror", lambda error: errors.append(str(error)))
    documents = pages()

    def route_request(route):
        html = documents.get(route.request.url.split("#")[0])
        if html is not None:
            route.fulfill(content_type="text/html", body=html)
        else:
            route.abort()

    page.route("**/*", route_request)
    page.goto(url)
    return errors


def current(page, name):
    page.wait_for_function("""name => {
        const links = document.querySelectorAll('#toc [aria-current="page"]');
        return links.length === 1 && links[0].textContent === name &&
          !links[0].closest('[hidden]') && links[0].closest('.bp_tree_current,.bp_sidebar_current');
    }""", arg=name)
    assert page.evaluate("hashListeners") == 2


def test_reading_history(page):
    errors = load(page, HOME)
    current(page, "Blueprint Home")
    page.locator('[aria-label="Other"]').click()
    page.evaluate("""() => {
        window.before = document.querySelector('.bp_tree');
        window.saved = JSON.stringify(sessionStorage);
    }""")
    page.locator('.bp_tree_link[href="index.html#a"]').press("Enter")
    current(page, "First")
    assert page.evaluate("document.activeElement.id") == "a"
    page.locator('.bp_tree_link[href$="#b"]').press("Enter")
    current(page, "Second")
    assert page.evaluate("document.activeElement.id") == "b"
    page.go_back()
    current(page, "First")
    page.locator("#jump").press("Enter")
    current(page, "Proof")
    assert page.evaluate("""before === document.querySelector('.bp_tree') &&
        saved === JSON.stringify(sessionStorage) &&
        document.querySelector('[aria-label="Other"]').ariaExpanded === 'true' &&
        document.querySelector('[aria-label="Closed"]').ariaExpanded === 'true'""")
    page.reload()
    current(page, "Proof")
    page.wait_for_function("document.querySelectorAll('details[open]').length === 2")
    page.locator(".bp_sidebar_home a").press("Enter")
    current(page, "Blueprint Home")
    page.goto(PAGE + "#part")
    current(page, "Chapter")
    assert not errors


def test_proof_links(page):
    errors = load(page, HOME + BAD)
    current(page, "Blueprint Home")
    for link in ("#inner", "#%CE%B2"):
        page.evaluate("hash => location.hash = hash", link)
        page.wait_for_function("document.querySelectorAll('details[open]').length === 2")
        page.evaluate("document.querySelectorAll('details').forEach(d => d.open = false)")
        page.evaluate("""hash => new Promise(resolve => {
            window.onhashchange = () => { window.onhashchange = null; resolve(); };
            location.hash = hash;
        })""", BAD)
        current(page, "Blueprint Home")
    page.locator("#jump").press("Enter")
    current(page, "Proof")
    page.wait_for_function("document.querySelectorAll('details[open]').length === 2")
    assert not errors


def test_loading_proof_links(page):
    errors = load(page, HOME)
    assert page.evaluate("""() => {
        const events = new EventTarget();
        const doc = {
            readyState: 'loading',
            getElementById: id => document.getElementById(id),
            addEventListener: events.addEventListener.bind(events)
        };
        const scope = {document: doc, location: {hash: '#%E0%A4%A'},
            addEventListener: events.addEventListener.bind(events)};
        installForTest(scope);
        events.dispatchEvent(new Event('DOMContentLoaded'));
        scope.location.hash = '#%CE%B2';
        events.dispatchEvent(new Event('hashchange'));
        return document.querySelectorAll('details[open]').length === 2;
    }""")
    assert not errors


def test_repeat_proof_link(page):
    errors = load(page, HOME)
    page.evaluate("document.querySelector('base').href = location.href")
    page.locator("#repeat").press("Enter")
    page.wait_for_function("document.querySelector('#outer').open")
    before = page.evaluate("history.length")
    for href in ("#outer", "index.html#outer", HOME + "#outer"):
        page.locator("#outer > summary").press("Enter")
        assert not page.evaluate("document.querySelector('#outer').open")
        page.evaluate("href => document.querySelector('#repeat').href = href", href)
        if href.startswith("#"):
            page.locator("#repeat").press("Enter")
        else:
            page.locator("#repeat span").click()
        assert page.evaluate("document.querySelector('#outer').open")
        assert not page.evaluate("document.querySelector('#inner').open")
        assert page.evaluate("history.length") == before
    page.go_back()
    assert page.evaluate("location.hash") == ""
    assert not errors


def test_sidebar_book_state(page):
    first = "https://fixture.invalid/a/"
    second = "https://fixture.invalid/b/"
    errors = load(page, second + "index.html")
    expanded = "document.querySelector('[aria-label=Other]').ariaExpanded"
    assert page.evaluate(expanded) == "false"
    page.goto(first + "index.html")
    page.locator('a[href="index.html#other"]').press("ArrowRight")
    assert page.evaluate(expanded) == "true"
    page.goto(first + "spare/index.html")
    assert page.evaluate(expanded) == "true"
    page.goto(second + "index.html")
    assert page.evaluate(expanded) == "false"
    page.goto(first + "index.html")
    assert page.evaluate(expanded) == "true"
    assert not errors


def test_sidebar_book_scroll(page):
    first = "https://fixture.invalid/a/spare/index.html"
    second = "https://fixture.invalid/b/spare/index.html"
    errors = load(page, first)
    page.evaluate("document.querySelector('#toc').scrollTop = 150")
    page.reload()
    assert page.evaluate("document.querySelector('#toc').scrollTop") == 150
    page.goto(second)
    assert page.evaluate("document.querySelector('#toc').scrollTop") == 0
    page.goto(first)
    assert page.evaluate("document.querySelector('#toc').scrollTop") == 150
    assert not errors


def test_paired_proof_repeat(page):
    errors = load(page, HOME + "?alone")
    for mode in ("alone", "paired"):
        if mode == "paired":
            page.goto(HOME + "?paired")
        # Count at load, before browser automation installs its own input handlers.
        assert page.evaluate("clickListeners") == 1
        page.locator("#read").press("Enter")
        page.wait_for_function("document.querySelector('.bp_decl_source_proof').open")
        page.locator("#proof summary").press("Enter")
        page.wait_for_function("!document.querySelector('#proof').open")
        page.locator("#read").press("Enter")
        page.wait_for_function("document.querySelectorAll('.bp_sbs details[open]').length === 2")
        page.wait_for_function("document.querySelector('#proof summary').ariaExpanded === 'true'")
    assert not errors


def test_repeat_during_close(page):
    errors = load(page, HOME + "?paired#proof")
    page.wait_for_function("document.querySelector('.bp_decl_source_proof').open")
    assert page.evaluate("""() => {
        const proof = document.querySelector('#proof');
        document.documentElement.style.setProperty('--bp-sbs-proof-duration', '1s');
        proof.querySelector('summary').click();
        document.querySelector('#read').click();
        return [...document.querySelectorAll('.bp_sbs details')].every(d =>
            d.open && !d.hasAttribute('data-bp-closing') &&
            d.querySelector('summary').ariaExpanded === 'true');
    }""")
    assert not errors


def test_repeat_respects_link_behavior(page):
    errors = load(page, HOME + "#outer")
    page.locator("#outer > summary").press("Enter")
    assert page.evaluate('''() => {
        const link = document.querySelector('#repeat');
        const base = document.querySelector('base');
        const proof = document.querySelector('#outer');
        function ignored(options = {}) {
            // Suppress the browser action after the page's delegated listener runs.
            window.addEventListener('click', e => e.preventDefault(), {once:true});
            link.dispatchEvent(new MouseEvent('click', {bubbles:true, cancelable:true, ...options}));
            return !proof.open;
        }
        if (!ignored({button:1})) return false;
        for (const key of ['ctrlKey', 'metaKey', 'altKey', 'shiftKey']) {
            if (!ignored({[key]:true})) return false;
        }
        link.addEventListener('click', e => e.preventDefault(), {once:true});
        if (!ignored()) return false;
        link.download = 'copy';
        if (!ignored()) return false;
        link.removeAttribute('download');
        link.target = '_blank';
        if (!ignored()) return false;
        link.removeAttribute('target');
        base.target = '_blank';
        if (!ignored()) return false;
        base.removeAttribute('target');
        link.href = 'chapter/index.html#outer';
        if (!ignored()) return false;
        link.href = '#outer';
        return ignored();
    }''')
    assert not errors
