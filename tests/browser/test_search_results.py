# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude Opus 5.6

"""Sections found by the site's search say which chapter they are in, in the search box and on the
search page (`Informal.Search`)."""

import json

from playwright.sync_api import Page, expect
import pytest

from support import assert_no_runtime_errors, record_runtime_errors

# Two sections of the showcase in different chapters, shown under one title here.
SAME_TITLE = {
    "Nested External Declaration Panels": "External Declaration Heading Repro",
    "A Numbered Section": "Reading Aids",
}
TITLE = "Side remarks"
# Ends the titles of the chapters here, and is shown as it is written.
MARKUP = "<i>&amp;</i>"


def same_titles(route) -> None:
    """The site's cross-references, with the sections of `SAME_TITLE` titled `TITLE`
    and `MARKUP` in the titles of their chapters."""
    data = route.fetch().json()
    renamed = 0
    for items in data["Verso.Genre.Manual.section"]["contents"].values():
        section = items[0]["data"]
        if section["title"] in SAME_TITLE:
            section["title"] = section["context"][-1]["title"] = TITLE
            chapter = section["context"][1]
            chapter.update(title=f"{chapter['title']} {MARKUP}", shortTitle=None)
            renamed += 1
    assert renamed == len(SAME_TITLE)
    route.fulfill(body=json.dumps(data), content_type="application/json")


def places(page: Page, title: str) -> list[str]:
    """What the results for sections titled `title` say below the title."""
    rows = page.locator(".search-result.section-domain").filter(has_text=title)
    expect(rows.first).to_be_visible()
    return rows.evaluate_all(
        "rows => rows.map(row => row.querySelector('.bp_search_place')?.innerText ?? '')")


@pytest.mark.parametrize("width", [1280, 390])
@pytest.mark.parametrize("view", ["box", "page"])
def test_section_results_name_their_chapter(server: str, page: Page, width: int, view: str):
    errors = record_runtime_errors(page)
    page.set_viewport_size({"width": width, "height": 900})
    page.route("**/xref.json", same_titles)

    def search(text: str) -> None:
        if view == "page":
            page.goto(f"{server}/search/?q={text.replace(' ', '+')}")
            return
        page.goto(server)
        page.get_by_role("searchbox").click()
        page.keyboard.type(text)
        expect(page.locator(".more-results")).to_contain_text("Showing")

    search(TITLE)
    found = places(page, TITLE)
    assert len(found) == len(SAME_TITLE)
    for chapter in SAME_TITLE.values():
        assert [place.endswith(f". {chapter} {MARKUP}") for place in found].count(True) == 1, found

    # Below a section, the result names the chapter and the section.
    search("A Subsection Whose Heading")
    [place] = places(page, "A Subsection Whose Heading")
    assert place.endswith(". Reading Aids » A Numbered Section"), place

    # A chapter is in no other.
    search("Reading Aids")
    assert places(page, "Reading Aids")[0] == ""
    assert_no_runtime_errors(errors)
