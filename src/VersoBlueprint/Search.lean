/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/

import VersoManual

/-!
Section results of the site's search that say where the section is.

Verso's search box and search page show a section found by its title as the title alone, so sections
of the same title in different chapters look the same. In a Blueprint site such a result also names
the chapter, and the sections of the chapter, that hold the section. Full-text results name them
already.
-/

namespace Informal.Search

open Verso.Genre.Manual
open Verso.Search

/-- The function that shows a section in the search results. -/
def sectionResultJs : String := include_str "Search/section-result.js"

/-- The look of the chapter's name in a section's result. -/
def sectionResultCss : String := include_str "Search/section-result.css"

/-- Verso's search for sections, with results that name the section's chapter. -/
def sectionMapper : DomainMapper :=
  { sectionDomainMapper with
    customRender := some sectionResultJs
    quickJumpCss := some (sectionDomainMapper.quickJumpCss.getD "" ++ "\n" ++ sectionResultCss) }

/-- Name the chapter in the results for sections, unless the document has its own way of searching
for sections. -/
def withSectionPlaces (state : TraverseState) : TraverseState :=
  if state.quickJump[sectionDomain.toString]? == some sectionDomainMapper then
    state.addQuickJumpMapper sectionDomain sectionMapper
  else
    state

end Informal.Search
