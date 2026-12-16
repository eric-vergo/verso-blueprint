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
const listen = window.addEventListener;
window.addEventListener = function(type, ...args) {
  if (type === "hashchange") ++hashListeners;
  listen.call(this, type, ...args);
};
</script>
<script>""" + sidebar + """</script>
<script type="module">""" + details + """
installOpenTargetDetails();
installOpenTargetDetails();
window.installForTest = installOpenTargetDetails;
</script>"""


def load(page, url):
    errors = []
    page.on("pageerror", lambda error: errors.append(str(error)))
    html = fixture()

    def route_request(route):
        if route.request.url.split("#")[0] in (HOME, PAGE):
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
        window.saved = sessionStorage.getItem('verso-blueprint-sidebar-tree');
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
        saved === sessionStorage.getItem('verso-blueprint-sidebar-tree') &&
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
