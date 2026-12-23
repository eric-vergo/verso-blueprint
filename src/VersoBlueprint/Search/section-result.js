/*
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo, Claude Opus 5.6
 */

/*
 * Shows a section in the results of Verso's search: its number and title, with
 * the matched characters marked, and below them the chapter and the sections
 * that hold it. A `customRender` function of Verso's `DomainMapper`.
 */
(searchable, matchedParts, document) => {
  const result = document.createElement("p");
  for (const { t, v } of matchedParts) {
    if (t === "highlight") {
      const match = document.createElement("em");
      match.textContent = v;
      result.append(match);
    } else {
      result.append(v);
    }
  }
  // From the document down to the section itself, neither of which is named here.
  const holders = searchable.ref[0].data.context.slice(1, -1);
  if (holders.length > 0) {
    const place = document.createElement("span");
    place.className = "bp_search_place";
    place.textContent = holders
      .map(({ title, shortTitle }) => shortTitle ?? title)
      .join(" » ");
    if (holders[0].number != null) {
      place.prepend(holders[0].number + ". ");
    }
    result.append(place);
  }
  return result;
}
