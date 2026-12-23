/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/

import VersoBlueprint.PreviewManifest
import VersoBlueprintTests.Blueprint.Support

namespace Verso.VersoBlueprintTests.BlueprintSearch

open Verso Genre Manual
open Verso.VersoBlueprintTests.Blueprint.Support

#docs (Manual) searchDoc "Search" :=
:::::::
# Walls

## Side remarks

Remarks on walls.

# Credits

## Side remarks

{licenseInfo}
:::::::

/-- Generate the site of `searchDoc` and read files of it. -/
private def siteFiles (names : List System.FilePath) : IO (List String) := do
  let out := (← IO.currentDir) / ".lake" / "build" / "tmp" / "verso-blueprint-search-test" /
    toString (← IO.rand 0 1000000000000)
  let code ← Informal.PreviewManifest.blueprintMainWithPreviewData searchDoc.toPart
    (options := ["--output", out.toString, "--without-html-single"])
    (extensionImpls := by exact extension_impls%)
  unless code == 0 do throw <| IO.userError s!"The site was not generated: {code}"
  names.mapM fun name => IO.FS.readFile (out / "html-multi" / name)

-- The site's search shows sections with the function that names their chapter, and styles the name.
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let [mappers, config, css] ← siteFiles ["-verso-search/custom-domain-mappers.js",
    "-verso-search/search-config.json", "-verso-search/domain-display.css"] | return false
  return hasSubstr mappers "\"Verso.Genre.Manual.section\":" &&
    hasSubstr mappers "searchablesOf(\"Verso.Genre.Manual.section\"" &&
    hasSubstr mappers "bp_search_place" &&
    hasSubstr config "\"customDomains\": true" &&
    hasSubstr css ".section-domain" && hasSubstr css ".bp_search_place"

-- A document's own way of searching for sections is kept.
/-- info: true -/
#guard_msgs in
#eval
  let own : Verso.Search.DomainMapper := { sectionDomainMapper with displayName := "Own" }
  let state := TraverseState.initialize {}
  let kept := Informal.Search.withSectionPlaces (state.addQuickJumpMapper sectionDomain own)
  let replaced :=
    Informal.Search.withSectionPlaces (state.addQuickJumpMapper sectionDomain sectionDomainMapper)
  kept.quickJump[sectionDomain.toString]? == some own &&
    replaced.quickJump[sectionDomain.toString]? == some Informal.Search.sectionMapper

-- The license list links to the home of the bundled Popper.js, not to the page that does not exist.
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let [page] ← siteFiles ["Credits/Side-remarks/index.html"] | return false
  return hasSubstr page ">Popper.js</h" &&
    hasSubstr page s!"href=\"{Informal.PreviewManifest.popperLink}\"" &&
    !hasSubstr page "popper.js.org"

end Verso.VersoBlueprintTests.BlueprintSearch
