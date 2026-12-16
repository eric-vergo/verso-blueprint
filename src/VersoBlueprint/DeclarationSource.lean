/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), GPT-6.3 Astra (OpenAI)
-/

import Lean
import SubVerso.Module
import SubVerso.Module.Decl
import VersoBlueprint.BuildRecord
import VersoBlueprint.Data

/-!
Highlighted Lean source of the declarations that Blueprint nodes reference.

The source of a declaration is not part of the imported environment, so it is
read from the per-module highlighted-source JSON that SubVerso's `highlighted`
Lake module facet writes (`.lake/build/highlighted/<Module>.json`). Lake caches
the facet per module, so a module is only re-highlighted when it changes.

Generators call `prepare` once with every referenced module before rendering;
it runs one `lake build +M:highlighted …` for all of them and loads each module
once into a process-local store. Rendering then looks declarations up with
`find?`, which uses the index for that module.
-/

namespace Informal.DeclarationSource

open Lean
open SubVerso.Highlighting
open SubVerso.Module

/-- A module and its lookup index. The raw JSON identifies a reusable decode across builds. -/
structure Loaded where
  index : DeclIndex
  json : String
  text : String
  /-- A name may be absent for commands such as anonymous instances. -/
  starts : Std.HashMap (Nat × Nat) Nat
deriving Inhabited

/-- A source request can only see modules prepared for this build. -/
structure State where
  enabled : Bool := false
  /-- Whether the layout requested SubVerso declaration cards, including in cached views. -/
  cardsRequested : Bool := true
  modules : Std.HashMap Name Loaded := {}
  failures : Std.HashMap Name String := {}
  excluded : NameSet := {}
  records : Std.HashMap Name Stats.BuiltSource := {}
  /-- The elaborator records the name even for a command without a name token. -/
  declarations : Std.HashMap Name (Name × DeclarationRange) := {}
  publication : Bool := false
  standalone : Bool := true
  /-- Candidates for reuse, inaccessible to renderers until revalidated. -/
  previous : Std.HashMap Name Loaded := {}
deriving Inhabited

/-- Source state for the current generator. -/
initialize stateRef : IO.Ref State ← IO.mkRef {}

/-- Publication jobs that require a receipt also require strict source checks. -/
def evidenceBuildVar : String := "VERSO_BLUEPRINT_EVIDENCE_BUILD"

/-- Whether strict checks apply, with conflicting publication options rejected. -/
def publicationMode : IO Bool := do
  let evidence := (← IO.getEnv evidenceBuildVar).isSome
  match ← IO.getEnv "VERSO_BLUEPRINT_PUBLICATION" with
  | none => return evidence
  | some "1" => return true
  | some "0" =>
    if evidence then
      throw <| IO.userError s!"VERSO_BLUEPRINT_PUBLICATION=0 conflicts with {evidenceBuildVar}"
    return false
  | _ => throw <| IO.userError "VERSO_BLUEPRINT_PUBLICATION must be 0 or 1"

/-- Start a generator request with the source records captured during elaboration. -/
def beginBuild (records : Array Stats.BuiltSource) (decls : Array Data.ExternalRef := #[]) :
    IO Unit := do
  let publication ← publicationMode
  let mut declarations := {}
  for d in decls do
    let .inWorkspace m _ := d.provenance | continue
    let some r := d.range? | continue
    if d.present then declarations := Std.HashMap.insert declarations d.canonical (m, r)
  stateRef.modify fun st => {
    declarations
    standalone := false
    previous := st.modules
    records := records.foldl (fun acc r => acc.insert r.module r) {}
    publication }

/-- Whether this request must verify every declaration source before emission. -/
def publishing : IO Bool :=
  return (← stateRef.get).publication

/-- Forget every loaded module and disable source rendering. -/
def clear : IO Unit :=
  stateRef.set {}

/-- Turn rendering of declaration sources (the side-by-side node layout) on or off. A site
generator turns it on for the traversal and the emission of its pages. -/
def setEnabled (enabled : Bool) : IO Unit :=
  stateRef.modify fun st => { st with enabled }

/-- Record the layout independently of whether a page is currently being rendered. -/
def requestCards (requested : Bool) : IO Unit :=
  stateRef.modify fun st => { st with cardsRequested := requested }

/-- Whether cached views should include SubVerso declaration cards. -/
def cardsRequested : IO Bool :=
  return (← stateRef.get).cardsRequested

/-- Whether pages currently render declaration sources. -/
def enabled : IO Bool :=
  return (← stateRef.get).enabled

/-- Run `act` with source rendering switched to `enabled`, restoring the previous setting. -/
def withEnabled {α : Type} (enabled : Bool) (act : IO α) : IO α := do
  let before ← DeclarationSource.enabled
  setEnabled enabled
  try act finally setEnabled before

/-- Show no source of `modules` (`State.excluded`): their files are not what was built. -/
def excludeModules (modules : Array Name) : IO Unit :=
  stateRef.modify fun st => { st with excluded := modules.foldl (·.insert ·) st.excluded }

private def indexed (mod : SubVerso.Module.Module) (json : String) : Loaded := Id.run do
  let mut starts := {}
  let mut text := ""
  for h : i in [:mod.items.size] do
    let item := mod.items[i]
    text := text ++ item.code.toString
    if let some p := item.start then
      starts := Std.HashMap.insert starts (p.line, p.column) i
  return { index := mod.declIndex, json, text, starts }

/-- Register a caller-supplied module for standalone preview rendering. -/
def insert (moduleName : Name) (mod : SubVerso.Module.Module) : IO Unit :=
  stateRef.modify fun st =>
    { st with modules := st.modules.insert moduleName (indexed mod "") }

/-- Whether any module has been registered. -/
def isEmpty : IO Bool :=
  return (← stateRef.get).modules.isEmpty

/-- The JSON file that the `highlighted` facet writes for a module of the workspace at `root`. -/
def highlightedJsonPath (root : System.FilePath) (moduleName : Name) : System.FilePath :=
  let dir := root / ".lake" / "build" / "highlighted"
  (moduleName.components.foldl (init := dir) fun path c => path / c.toString (escape := false))
    |>.addExtension "json"

/--
Whether a declaration's module should get its source shown: the declaration is
present and its module is part of the workspace (not a dependency checked out
under `.lake/packages`; the path is relative to the workspace root).
-/
def wantsSource (decl : Data.ExternalRef) : Option Name := do
  guard decl.present
  match decl.provenance with
  | .inWorkspace moduleName sourcePath =>
    if Data.isPackageSource sourcePath then none else some moduleName
  | _ => none

private def loadModule (path : System.FilePath) (prior : Option Loaded) :
    IO (Except String Loaded) := do
  let raw ← IO.FS.readFile path
  if let some old := prior then
    if old.json == raw && !raw.isEmpty then return .ok old
  return do
    let json ← (Json.parse raw).mapError fun _ => "the highlighted JSON is invalid"
    let mod ← (SubVerso.Module.Module.fromJson? json).mapError fun _ =>
      "the highlighted JSON could not be decoded"
    if mod.items.any (·.code.hasError) then throw "the highlighted module contains errors"
    let loaded := indexed mod raw
    -- Each command includes the comments and whitespace before it. Its end must agree
    -- with the accumulated text. This also catches code attached to the wrong range.
    let map := FileMap.ofString loaded.text
    let mut offset := 0
    for item in mod.items do
      let start := offset
      offset := offset + item.code.toString.utf8ByteSize
      if let some (first, last) := item.range then
        if first.lt (map.toPosition ⟨start⟩) || last != map.toPosition ⟨offset⟩ then
          throw "the highlighted command ranges do not match the text"
      if item.defines != item.code.definedNames.toArray then
        throw "the highlighted declaration names do not match the tokens"
    return loaded

private def lakeCommand : IO String := do
  match ← IO.getEnv "LAKE" with
  | some lake => if lake.isEmpty then pure "lake" else pure lake
  | none => pure "lake"

private def prepareOne (root : System.FilePath) (st : State) (m : Name) :
    IO (Except String Loaded) := do
  let old := st.modules[m]? <|> st.previous[m]?
  let loaded ← match ← loadModule (highlightedJsonPath root m) old with
    | .ok loaded => pure loaded
    | .error why => return .error why
  if let some record := st.records[m]? then
    let text ← IO.FS.readFile (root / record.file)
    if (record.check (some text)).isSome then
      return .error "the file does not match the source recorded at build time"
    if loaded.text.crlfToLf != text.crlfToLf then
      return .error "the highlighted text does not match the current file"
  return .ok loaded

/--
Ask Lake for the requested facets on every build. A nonzero exit gives no evidence
about any target in the batch. Discard them all and retry on the next request.
-/
def prepare (root : System.FilePath) (modules : Array Name)
    (logWarning : String → IO Unit) (logProgress : String → IO Unit := fun _ => pure ()) :
    IO Unit := do
  let st ← stateRef.get
  let mut seen := st.excluded
  let mut todo := #[]
  for m in modules do
    unless seen.contains m do
      seen := seen.insert m
      todo := todo.push m
  if todo.isEmpty then return
  stateRef.modify fun s => { s with
    modules := todo.foldl (·.erase ·) s.modules
    previous := todo.foldl (·.erase ·) s.previous
    failures := todo.foldl (·.erase ·) s.failures }
  logProgress s!"highlighting {todo.size} Lean modules for declaration sources"
  let failure? ← try
    let out ← IO.Process.output {
      cmd := ← lakeCommand
      args := #["build"] ++ todo.map fun m => s!"+{m}:highlighted"
      cwd := root
      env := #[("LAKE_RESTORE_ARTIFACTS", some "true")]
    }
    if out.exitCode == 0 then pure none else
      let tail := ((out.stdout ++ out.stderr).splitOn "\n").reverse.take 20 |>.reverse
      let detail := String.intercalate "\n" tail
      logWarning s!"Blueprint highlighting failed (exit {out.exitCode})\n{detail}"
      pure (some "Lake could not highlight the source")
  catch e =>
    logWarning s!"Blueprint highlighting failed: {e}"
    pure (some "Lake could not run the highlighter")
  let tasks ← todo.mapM fun m => IO.asTask do
    if let some why := failure? then return .error why
    try prepareOne root st m catch e =>
      logWarning s!"Blueprint declaration sources: {m}: {e}"
      return .error "the highlighted source or the Lean file could not be read"
  for (m, task) in todo.zip tasks do
    match ← IO.ofExcept task.get with
    | .ok loaded => stateRef.modify fun s => { s with modules := s.modules.insert m loaded }
    | .error why =>
      logWarning s!"Blueprint declaration sources: {m}: {why}"
      stateRef.modify fun s => { s with failures := s.failures.insert m why }

private def resolve (st : State) (m : Name) (decl : Data.ExternalRef) :
    Except String DeclSource := do
  if st.excluded.contains m || decl.sourceChange?.isSome then
    throw "the source changed or could not be verified against the build"
  let some loaded := st.modules[m]?
    | throw (st.failures[m]?.getD "the highlighted module is unavailable")
  let idx := loaded.index
  let n := decl.canonical
  if loaded.json.isEmpty then
    unless st.standalone do
      throw "the supplied source has no build record"
    let some src := idx.findDecl? n (decl.range?.map (·.pos))
      | throw "the declaration was not found"
    return src
  let some record := st.records[m]? | throw "the module has no source record"
  let .inWorkspace _ path := decl.provenance | throw "the source path is missing"
  if record.file != path then throw "the source path differs from the recorded file"
  let some r := decl.range? | throw "the declaration has no recorded range"
  -- For an auxiliary declaration or an anonymous instance, require the original
  -- elaborator snapshot as well as the position. Never scan all commands on a miss.
  let direct := idx.definingItem? n
  if direct.isNone && st.declarations[n]? != some (m, r) then
    throw "the highlighted command does not identify this declaration"
  let (i, owner?) ← match idx.findDecl? n with
    | some src => pure (src.index, src.owner?)
    | none =>
      let some i := loaded.starts[(r.pos.line, r.pos.column)]?
        | throw "the declaration name is absent from the highlighted source"
      let item := idx.module.items[i]!
      unless item.defines.isEmpty && item.range == some (r.pos, r.endPos) do
        throw "the highlighted command defines a different declaration"
      pure (i, none)
  let some item := idx.module.items[i]? | throw "the command is missing"
  if direct.isSome && !item.defines.contains n &&
      !item.defines.any (fun d => privateToUserName? d == some n) then
    throw "the highlighted declaration name differs from the recorded name"
  let some (_, last) := item.range | throw "the command has no source range"
  unless item.contains r.pos && !last.lt r.endPos && r.pos.lt r.endPos do
    throw "the declaration range differs from the highlighted command"
  let some src := idx.module.declSourceAt? n i owner?
    | throw "the declaration was not found"
  return src

/-- A workspace source or the reason it cannot be shown. Dependencies have no source card.
In publication mode a missing workspace source fails the build. -/
def lookup (decl : Data.ExternalRef) : IO (Option DeclSource × Option String) := do
  let st ← stateRef.get
  if !decl.present || (match decl.provenance with | .unknown => true | _ => false) then
    let why := "the declaration or its module could not be identified"
    if st.publication then throw <| IO.userError s!"Cannot publish {decl.canonical}: {why}"
    return (none, some why)
  let some m := wantsSource decl | return (none, none)
  match resolve st m decl with
  | .ok src => return (some src, none)
  | .error why =>
    if st.publication then
      throw <| IO.userError s!"Cannot publish {decl.canonical} from {m}: {why}"
    return (none, some why)

/-- Find a declaration's highlighted source in the current build. -/
def find? (decl : Data.ExternalRef) : IO (Option DeclSource) := do
  return (← lookup decl).1

/-- The whole highlighted module for comparison with a supplied source file. -/
def moduleCode? (moduleName : Name) : IO (Option Highlighted) := do
  let st ← stateRef.get
  if st.excluded.contains moduleName then return none
  let some loaded := st.modules[moduleName]? | return none
  return some (.seq (loaded.index.module.items.map (·.code)))

/-! ## Presentation helpers -/

/--
Drop proof states, message spans and points, keeping tokens and text. Blueprint
pages show declaration source as reading material; per-tactic proof states would
multiply the page size.
-/
partial def leaves : Highlighted → Array Highlighted
  | .seq hls => hls.foldl (init := #[]) fun acc hl => acc ++ leaves hl
  | .span _ hl => leaves hl
  | .tactics _ _ _ hl => leaves hl
  | .point .. => #[]
  | hl@(.text s) => if s.isEmpty then #[] else #[hl]
  | hl => #[hl]

private def tokenText? : Highlighted → Option String
  | .token tok => some tok.content
  | _ => none

private def opens : List String := ["(", "[", "{", "⦃", "⟨", "⟦", "⦋", "%["]

private def closes : List String := [")", "]", "}", "⦄", "⟩", "⟧", "⦌"]

private def isBlank : Highlighted → Bool
  | .text s => s.all Char.isWhitespace
  | _ => false

/-- Drop trailing whitespace from a list of leaves. -/
def trimEnd (hls : Array Highlighted) : Array Highlighted := Id.run do
  let mut hls := hls
  while hls.size > 0 do
    match hls.back? with
    | some (Highlighted.text s) =>
      let t := s.trimAsciiEnd.toString
      hls := hls.pop
      if !t.isEmpty then
        return hls.push (.text t)
    | _ => return hls
  return hls

private def isDocComment : Highlighted → Bool
  | .token ⟨.docComment, _⟩ => true
  | _ => false

/-- Drop leading whitespace, and a leading doc comment with the line break after it. -/
def trimStart (hls : Array Highlighted) : Array Highlighted := Id.run do
  let mut i := 0
  while i < hls.size && isBlank hls[i]! do i := i + 1
  if i < hls.size && isDocComment hls[i]! then
    i := i + 1
    while i < hls.size && isBlank hls[i]! do i := i + 1
  return hls.extract i hls.size

/--
The code of a command as shown next to a Blueprint node: its leaves, without
the surrounding whitespace and without its doc comment (the declaration's hover
shows the docstring).
-/
def presentation (hl : Highlighted) : Array Highlighted :=
  trimEnd (trimStart (leaves hl))

/--
Split the presented code of a theorem-like command after its top-level `:=`
(and a directly following `by`): the statement first, then the proof. Returns
`none` when there is no top-level `:=` (pattern-matching definitions,
structures) or nothing follows it.
-/
def splitStatement? (ls : Array Highlighted) : Option (Array Highlighted × Array Highlighted) := Id.run do
  let mut depth : Nat := 0
  for i in [0:ls.size] do
    if let some t := tokenText? ls[i]! then
      if opens.contains t then depth := depth + 1
      else if closes.contains t then depth := depth - 1
      else if t == ":=" && depth == 0 then
        -- include a following `by`
        let mut j := i + 1
        while j < ls.size && isBlank ls[j]! do j := j + 1
        let cut := if j < ls.size && tokenText? ls[j]! == some "by" then j + 1 else i + 1
        let rest := trimEnd (ls.extract cut ls.size)
        if rest.all isBlank then return none
        -- Drop the separator before the proof: spaces, then one line break.
        let rest : Array Highlighted := match rest[0]? with
          | some (Highlighted.text s) =>
            let s' := (s.dropWhile (· == ' ')).toString
            let s' := if s'.startsWith "\n" then (s'.drop 1).toString else s'
            if s'.isEmpty then rest.extract 1 rest.size else rest.set! 0 (Highlighted.text s')
          | _ => rest
        return some (ls.extract 0 cut, rest)
  return none

/--
The part of highlighted code whose text is exactly `text`: the first run of leaves, starting at a
leaf, that reads as `text`, with the white space at its end cut to fit. `none` when no such run
exists, or when `text` would end inside a token. Tokens keep their hovers.
-/
def sliceByText? (code : Highlighted) (text : String) : Option Highlighted := Id.run do
  if text.isEmpty then return none
  let ls := leaves code
  let textOf : Highlighted → String
    | .token tok => tok.content
    | .text s => s
    | other => other.toString
  for i in [0:ls.size] do
    let mut acc := ""
    let mut out : Array Highlighted := #[]
    let mut j := i
    while j < ls.size && acc.length < text.length && text.startsWith acc do
      let leaf := ls[j]!
      let s := textOf leaf
      if acc.length + s.length ≤ text.length then
        acc := acc ++ s
        out := out.push leaf
      else
        match leaf with
        | .text s =>
          let part := (s.take (text.length - acc.length)).toString
          acc := acc ++ part
          out := out.push (.text part)
        | _ => break
      j := j + 1
    if acc == text then return some (.seq out)
  return none

/-- The indentation of a source line: its number of leading spaces. -/
def lineIndent (line : Array Highlighted) : Nat :=
  ((Highlighted.seq line).toString.toList.takeWhile (· == ' ')).length

/--
Split presented code into source lines (without the line breaks), so that each
line can be laid out on its own, e.g. with a hanging indent when it wraps.
-/
def lines (hls : Array Highlighted) : Array (Array Highlighted) := Id.run do
  let mut out : Array (Array Highlighted) := #[]
  let mut current : Array Highlighted := #[]
  for hl in hls do
    match hl with
    | .text s | .unparsed s =>
      let pieces := s.splitOn "\n"
      for h : i in [0:pieces.length] do
        if i > 0 then
          out := out.push current
          current := #[]
        let piece := pieces[i]
        if !piece.isEmpty then current := current.push (.text piece)
    | other => current := current.push other
  return out.push current

end Informal.DeclarationSource
