/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
-/

import VersoBlueprint.PreviewManifest.PublicXref

open Verso Genre Manual Informal.PreviewManifest

private def requireCheck (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw <| IO.userError message

private def checkFinder (dir : System.FilePath) : IO Unit := do
  let state := (TraverseState.initialize {}).setDomainTitle `Public "Public"
  let state := state.setDomainTitle Informal.TraversalIndex.TraversalPreviews.domainName "Private"
  let index := dir / "find" / "index.html"
  let asset := dir / "find.js"
  let data := dir / "xref.json"
  let publish := writePublicXref dir (fun msg => throw (IO.userError msg)) state
  emitFindHtml [] dir state {}
  let original ← IO.FS.readFile data
  let html ← IO.FS.readFile index
  let js ← IO.FS.readFile asset
  requireCheck (original.contains "Private") "expected a runtime domain in the unfiltered data"
  publish
  let filtered ← IO.FS.readFile data
  requireCheck (filtered.contains "Public" && !filtered.contains "Private") "wrong public domains"
  requireCheck (filtered == (buildPublicXrefJson state).compress) "wrong external index"
  requireCheck ((← IO.FS.readFile index) == html) "external finder page changed"
  requireCheck ((← IO.FS.readFile asset) == js) "external finder script changed"

  let title := html.replace "Cross-Reference Redirection" "Using find.js and window.xref"
  IO.FS.writeFile index title
  publish
  requireCheck ((← IO.FS.readFile index) == title) "misread the title as a finder"

  let tag := "<script src=\"find.js\" defer=\"defer\"></script>"
  let embedded := fun json => "<script>window.xref = " ++ json ++ ";\n" ++ js ++ "</script>"
  let legacy := html.replace tag (embedded original)
  let reject := fun (page : String) (reason : String) => do
    IO.FS.writeFile index page
    let errors ← IO.mkRef #[]
    writePublicXref dir (fun msg => errors.modify (·.push msg)) state
    requireCheck ((← errors.get).size == 1) s!"accepted {reason}"
    requireCheck ((← IO.FS.readFile index) == page) s!"rewrote {reason}"
  reject (html.replace "</body></html>" "") "truncated page"
  reject (html.replace tag "") "missing finder"
  reject (html.replace tag (tag ++ tag)) "duplicate script"
  reject (html.replace tag (embedded original ++ tag)) "mixed finder formats"
  reject (html.replace "find.js" "other.js") "unknown script"
  reject (html.replace "./../" "./") "incorrect base"
  reject (html.replace tag (embedded "not JSON")) "malformed embedded data"
  reject (html.replace tag (embedded "[]")) "non-object embedded data"
  reject (legacy.replace js "other script") "unknown inline script"
  reject (legacy.replace "</body></html>" "") "truncated embedded page"
  reject (legacy.replace "</head><body>" "") "missing embedded page body"
  reject (legacy ++ legacy) "duplicate embedded data"
  IO.FS.writeFile asset "other script"
  reject html "wrong external script"
  IO.FS.removeFile asset
  reject html "missing external script"

  IO.FS.writeFile index legacy
  IO.FS.writeFile data original
  publish
  requireCheck ((← IO.FS.readFile index) == html.replace tag (embedded filtered))
    "embedded finder and public index disagree"
  requireCheck ((← IO.FS.readFile data) == filtered) "wrong legacy index"

#eval IO.FS.withTempDir checkFinder
