# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)

"""Keyboard disclosure on a single-page outline."""

from pathlib import Path

from playwright.sync_api import Page

SIDEBAR = Path(__file__).resolve().parents[2] / "src/VersoBlueprint/Sidebar/sidebar.js"


def test_sidebar_keyboard(page: Page):
    page.set_content("""
        <script id="verso-blueprint-sidebar-config" type="application/json">{}</script>
        <div id="toc"><div class="split-toc book"><table><tbody></tbody></table></div></div>
        <script>
          window.versoBlueprintSidebarOutline = {entries: [
            {title: 'Introduction', href: '#intro', children: [
              {title: 'Details', href: '#details'}
            ]},
            {title: 'Examples', href: '#examples'}
          ]};
        </script>
    """)
    page.add_script_tag(path=SIDEBAR)
    link = page.get_by_role("link", name="Introduction")
    button = page.get_by_role("button", name="Introduction")
    child = page.get_by_role("link", name="Details", include_hidden=True)
    group_id = button.get_attribute("aria-controls")
    group = page.locator(".bp_tree_group")
    assert group_id and group.get_attribute("id") == group_id

    def check_state(expanded: bool):
        state = "true" if expanded else "false"
        assert link.get_attribute("aria-expanded") == state
        assert button.get_attribute("aria-expanded") == state
        assert group.is_visible() == expanded

    browser = page.context.browser
    tab = "Alt+Tab" if browser and browser.browser_type.name == "webkit" else "Tab"
    page.locator(".bp_sidebar_home a").focus()
    page.keyboard.press(tab)
    assert link.evaluate("e => e === document.activeElement")
    check_state(False)
    assert link.get_attribute("aria-controls") == group_id
    assert link.get_attribute("aria-keyshortcuts") == "ArrowRight ArrowLeft"
    assert link.get_attribute("aria-description") == "Right arrow to expand, Left arrow to collapse."
    page.keyboard.press("ArrowRight")
    check_state(True)
    assert link.evaluate("e => e === document.activeElement")
    page.keyboard.press("ArrowRight")
    assert child.evaluate("e => e === document.activeElement")
    for attribute in ("aria-controls", "aria-keyshortcuts", "aria-expanded", "aria-description"):
        assert child.get_attribute(attribute) is None
    page.keyboard.press("ArrowLeft")
    assert link.evaluate("e => e === document.activeElement")
    page.keyboard.press("ArrowLeft")
    check_state(False)

    page.keyboard.press(tab)
    assert page.get_by_role("link", name="Examples").evaluate("e => e === document.activeElement")

    # Assistive technology can also focus and activate the disclosure button directly.
    button.focus()
    page.keyboard.press("Space")
    check_state(True)
    page.keyboard.press("Enter")
    check_state(False)

    # Following the link reveals the active path and keeps the row a link.
    link.focus()
    page.keyboard.press("Enter")
    page.locator(".bp_tree_link[aria-current=page]").wait_for()
    assert page.url.endswith("#intro")
    assert link.get_attribute("aria-current") == "page"
    check_state(True)
