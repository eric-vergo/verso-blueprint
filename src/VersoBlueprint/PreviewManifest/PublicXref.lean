/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

/-
Public cross-reference output for the Blueprint finder.
Contributors: Eric Vergo, GPT-6.3 Astra (OpenAI)
-/

import VersoBlueprint.TraversalIndex

namespace Informal.PreviewManifest

open Lean Verso Verso.Genre Manual

private def xrefExcludedDomainNames : Array Name :=
  Informal.TraversalIndex.allSpecs.filterMap fun spec =>
    match spec.kind with
    | .semanticDomain => none
    | .internalIndex | .runtimeCache | .accumulator => some spec.name

private def isPublicXrefDomain (name : Name) : Bool :=
  !xrefExcludedDomainNames.any (· == name)

private def publicXrefDomains (state : TraverseState) :
    Verso.NameMap Verso.Multi.Domain := Id.run do
  let mut publicDomains : Verso.NameMap Verso.Multi.Domain := {}
  for (name, domain) in state.domains do
    if isPublicXrefDomain name then
      let domain := if name == Informal.TraversalIndex.Nodes.domainName then
        { domain with objects := domain.objects.filterMap fun _ obj => do
            if obj.ids.isEmpty then none else do
              let node ← (fromJson? (α := Informal.RenderNode) obj.data).toOption
              -- Public links need resolved node metadata, not code rendering payloads.
              let canonical := Informal.TraversalIndex.Nodes.resolveCanonical state node
              let data : Informal.BlockData := { canonical with codeData := none }
              let target ← Informal.TraversalIndex.Nodes.target? state node.label
              some { obj with data := toJson data, ids := { target } } }
        else domain
      publicDomains := publicDomains.insert! name domain
  publicDomains

/-- Return only the domains and node metadata suitable for public cross-references. -/
def buildPublicXrefJson (state : TraverseState) : Json :=
  Verso.Multi.xrefJson (publicXrefDomains state) state.externalTags

private def externalFinderTag : String :=
  "<script src=\"find.js\" defer=\"defer\"></script>"

-- A title or a link may mention the file name without loading a second finder.
private def hasFinderScript (html : String) : Bool :=
  (html.splitOn "<script").drop 1 |>.any fun part =>
    let script := (part.splitOn "</script>").headD ""
    script.contains "window.xref" || script.contains "find.js"

/-- Check the page boundaries around a single finder script in the document head. -/
private def isFinderPage (before after : String) : Bool :=
  before.startsWith "<!DOCTYPE html><html><head>" && !before.contains "</head>" &&
    after.contains "</head><body>" && after.endsWith "</body></html>" &&
    !hasFinderScript before && !hasFinderScript after

/-- The external finder ends the head. The base resolves both assets at the site root. -/
private def hasExternalFinder (html : String) : Bool := Id.run do
  let [before, after] := html.splitOn externalFinderTag | return false
  let [head, assets] := before.splitOn "<base href=\"./../\"/>" | return false
  return isFinderPage before after && after.startsWith "</head><body>" &&
    !head.contains "<base " && !assets.contains "<base "

/-- Replace only a complete, unambiguous embedded assignment, keeping the script intact. -/
private def replaceFindPageXref (html xrefJson : String) : Option String := do
  let marker := "<script>window.xref = "
  let [before, rest] := html.splitOn marker | none
  let body :: tail := rest.splitOn "</script>" | none
  guard (!tail.isEmpty)
  let after := String.intercalate "</script>" tail
  guard (isFinderPage before after)
  let payload :: parts := body.splitOn ";\n" | none
  let script := String.intercalate ";\n" parts
  let json ← (Json.parse payload).toOption
  let _ ← json.getObj?.toOption
  -- The inline finder also ships with Verso's static-web/find.js blob
  -- 7f2f8ce47ab8a03e4e57494a9c0b7e7743e999cd. Match its size and Lean string hash.
  guard (script == Verso.Genre.Manual.find.js ||
    (script.utf8ByteSize == 7863 && hash script == 13495937937928963881))
  return before ++ marker ++ xrefJson ++ ";\n" ++ script ++ "</script>" ++ after

/-- Publish the filtered index and update an embedded finder or verify the external finder. -/
def writePublicXref (outDir : System.FilePath) (logError : String → IO Unit)
    (state : TraverseState) : IO Unit := do
  let json := (buildPublicXrefJson state).compress
  IO.FS.writeFile (outDir / "xref.json") json
  let findIndex := outDir / "find" / "index.html"
  unless ← findIndex.pathExists do return
  let html ← IO.FS.readFile findIndex
  if hasExternalFinder html then
    let script := outDir / "find.js"
    if ← script.pathExists then
      if (← IO.FS.readFile script) == Verso.Genre.Manual.find.js then return
  else if let some updated := replaceFindPageXref html json then
    IO.FS.writeFile findIndex updated
    return
  logError s!"Blueprint xref filter: unrecognized or inconsistent finder in {findIndex}"

end Informal.PreviewManifest
