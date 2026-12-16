/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/

import VersoBlueprint
import VersoBlueprint.CodeSite.Build
import VersoBlueprint.PreviewManifest

/-!
`vbp code-site`: generate a Blueprint site from compiled-code data (`Informal.CodeSite.Project`).

```
vbp code-site --data <file> [--root <dir>] [--output <dir>] [--title <text>]
              [--no-comparator | --challenge-not-built <reason>]
              [--no-kernel-replay] [--no-stats-page] [--graph-routing bundled|spline]
              [--reproducible] [--verbose]
```

`--root` is the project the data describes (default: the working directory): the source
excerpts and the Project Stats page read its files. The dependency graph's views are laid out
and drawn while the site is built (`Informal.GraphLayout`), with bundled lanes unless
`--graph-routing spline` asks for curves. When the project has a
Comparator challenge, the Project Stats page's headline compares it with its solution as a
Blueprint site does; the solution's modules are imported from the project's build for that
(`--no-comparator` leaves the comparison out; `--challenge-not-built <reason>` leaves it out and
the headline says the challenge module was not built, with the reason, for a caller that tried to
build it first). The declarations of the site and the theorems the headline judges are checked
again in Lean's kernel while the site is generated, with everything they depend on
(`Informal.Replay`; `--no-kernel-replay` leaves that out, and no page then says "proved"); the
comparison is then made in the environment the replay exports from. The site is written as a
generator writes
it (`<output>/html-multi`, default `_out/site`), with the left navigation bar and side-by-side
node cards.
-/

namespace Informal.CodeSite

open _root_.Informal.Lean System

/-- Options of `vbp code-site`. -/
structure Options where
  data : Option FilePath := none
  root : Option FilePath := none
  title : Option String := none
  /-- Compare the project's Comparator challenge for the headline (it imports the solution). -/
  compare : Bool := true
  /-- The caller could not build the challenge (why): the headline says so, nothing is compared. -/
  challengeNotBuilt : Option String := none
  /-- Check the site's declarations, and what they depend on, again in a kernel. -/
  kernelReplay : Bool := true
  /-- How the dependency graph's edges are drawn. -/
  graphRouting : Informal.Graph.GraphRouting := .bundled
  /-- Everything else, passed on to the generator (`--output`, `--no-stats-page`, …). -/
  rest : Array String := #[]
deriving Inhabited

/-- The usage line. -/
def usage : String :=
  "vbp code-site --data <file> [--root <dir>] [--output <dir>] [--title <text>] " ++
  "[--no-comparator | --challenge-not-built <reason>] [--no-kernel-replay] [--no-stats-page] " ++
  "[--graph-routing bundled|spline] " ++
  "[--reproducible] [--verbose]"

/-- Parse the command line. -/
partial def parseOptions : List String → Options → Except String Options
  | [], opts => .ok opts
  | "--data" :: file :: args, opts => parseOptions args { opts with data := some file }
  | "--root" :: dir :: args, opts => parseOptions args { opts with root := some dir }
  | "--title" :: text :: args, opts => parseOptions args { opts with title := some text }
  | "--no-comparator" :: args, opts => parseOptions args { opts with compare := false }
  | "--no-kernel-replay" :: args, opts => parseOptions args { opts with kernelReplay := false }
  | "--challenge-not-built" :: why :: args, opts =>
    parseOptions args { opts with challengeNotBuilt := some why }
  | "--graph-routing" :: token :: args, opts =>
    match Informal.Graph.GraphRouting.parse? token with
    | some routing => parseOptions args { opts with graphRouting := routing }
    | none => .error s!"--graph-routing takes bundled or spline, not '{token}'"
  | "--output" :: dir :: args, opts =>
    parseOptions args { opts with rest := opts.rest ++ #["--output", dir] }
  | flag :: args, opts =>
    if flag ∈ ["--data", "--root", "--title", "--output", "--challenge-not-built",
        "--graph-routing"] then
      .error s!"missing value after {flag}"
    else if flag ∈ [Informal.Commands.noStatsPageFlag, Informal.PreviewManifest.reproducibleFlag,
        "--verbose"] then
      parseOptions args { opts with rest := opts.rest.push flag }
    else .error s!"unknown code-site option '{flag}'"

/-- The largest source file a site reads, in bytes. -/
def sourceLimit : Nat := 16 * 1024 * 1024

/-- Whether `source` is written as a path inside a project root: relative, without a `..` or
an empty component, and without a NUL character. -/
def isProjectRelative (source : String) : Bool :=
  let parts := source.splitOn "/"
  !source.isEmpty && !(FilePath.mk source).isAbsolute && !source.startsWith "/" &&
    !source.startsWith "\\" && !source.contains '\x00' && !source.contains '\\' &&
    parts.all fun part => part != ".." && part != ""

/-- The file a module's `source` names under `root`, when it is one the site may read: written
as a path inside the project (`isProjectRelative`), a regular file whose real path (every
symbolic link resolved) lies under the real path of `root`, of at most `sourceLimit` bytes.
`none` otherwise, with the reason. -/
def projectSourceFile (root : FilePath) (source : String) : IO (Except String FilePath) := do
  unless isProjectRelative source do
    return .error "it is not a relative path inside the project"
  let some realRoot ← (try some <$> IO.FS.realPath root catch _ => pure none)
    | return .error "the project root cannot be resolved"
  let some real ← (try some <$> IO.FS.realPath (realRoot / source) catch _ => pure none)
    | return .error "it does not exist"
  let rootText := realRoot.toString
  let prefix_ := if rootText.endsWith "/" then rootText else rootText ++ "/"
  unless real.toString.startsWith prefix_ do
    return .error "it resolves to a file outside the project"
  let some md ← (try some <$> real.metadata catch _ => pure none)
    | return .error "it cannot be read"
  unless md.type == .file do return .error "it is not a regular file"
  if md.byteSize.toNat > sourceLimit then
    return .error s!"it is larger than {sourceLimit / (1024 * 1024)} MiB"
  return .ok real

/-- Read the data and each module's source file under `root`. A module whose `source` is not a
file inside the project (`projectSourceFile`) keeps no source: nothing of it is read, the site
links to no file for it, and a warning names the module. -/
def load (data root : FilePath) : IO (Project × Std.HashMap Lean.Name String) := do
  let project ← match Project.parse (← IO.FS.readFile data) with
    | .ok p => pure p
    | .error e => throw <| IO.userError s!"{data}: {e}"
  let mut sources : Std.HashMap Lean.Name String := {}
  let mut modules := #[]
  for m in project.modules do
    if m.source.isEmpty then
      modules := modules.push m
      continue
    match ← projectSourceFile root m.source with
    | .error why =>
      IO.eprintln s!"warning: the source of module {m.module} ({m.source}) is not read: {why}"
      modules := modules.push { m with source := "" }
    | .ok file =>
      modules := modules.push m
      if let some text ← (try some <$> IO.FS.readFile file catch _ => pure none) then
        sources := sources.insert m.module text
  return ({ project with modules }, sources)

/-- Recheck the files used for compiled-code excerpts at the explicit project root.
The producer of the declaration names, ranges and occurrences is trusted. -/
def validateExcerpts (root : FilePath) (project : Project)
    (sources : Std.HashMap Lean.Name String) : IO Unit := do
  for m in project.modules do
    if m.declarations.isEmpty then continue
    let some text := sources[m.module]?
      | throw <| IO.userError s!"Missing source for {m.module}"
    let file ← IO.ofExcept (← projectSourceFile root m.source)
    unless (← IO.FS.readFile file) == text do
      throw <| IO.userError s!"Source changed during publication for {m.module}"
    for decl in m.declarations do
      if (excerpt? (some text) decl).isNone then
        throw <| IO.userError s!"Missing source excerpt for {decl.name}"
  for change in ← sourceChangesOf root project sources.get? do
    throw <| IO.userError s!"Cannot publish {change.place}: {change.text}"

private def outputPath : List String → FilePath → FilePath
  | "--output" :: path :: rest, _ => outputPath rest path
  | _ :: rest, path => outputPath rest path
  | [], path => path

/-- Generate the site of the data at `data` for the project at `root`; `args` are the
generator's own flags. Without `compare` the headline's comparison is left out; with
`challengeNotBuilt?` too, and every headline says why (`headlinesOf`). With `kernelReplay` the
site's declarations and the judged theorems are checked again in a kernel with everything they
depend on (`Informal.Replay`), and the comparison is made in the environment that is exported
for it (`Stats.ProjectStats.withKernelReplayAt`). -/
def generate (data root : FilePath) (title? : Option String) (args : List String)
    (compare : Bool := true)
    (challengeNotBuilt? : Option String := none) (kernelReplay : Bool := true)
    (graphRouting : Informal.Graph.GraphRouting := .bundled) : IO UInt32 := do
  let root ← try IO.FS.realPath root catch _ => pure root
  Commands.challengeCodeRef.set #[]
  ReplayEvidence.clear (outputPath args "_out" / "html-multi")
  let strict ← DeclarationSource.publicationMode
  if let some build ← IO.getEnv Commands.evidenceBuildVar then ReplayEvidence.validateBuild build
  let (project, sources) ← load data root
  let validate := validateExcerpts root project sources
  if strict then validate
  let project := { project with title := title? <|> project.title }
  let hovers : Lean.NameMap Hover := project.hovers.foldl (init := {}) fun acc h => acc.insert h.name h
  let ctx : RenderContext := { hovers, sourceBase? := ← sourceBaseOf? root }
  -- the source excerpts are read from the disk now, the statuses come from the build: a module
  -- whose source is not the one it was compiled from gets no positive mark
  let changes ← sourceChangesOf root project sources.get?
  let state := stateOf project sources.get? ctx changes
  let known : Lean.NameSet := project.modules.foldl (init := {}) fun acc m =>
    m.declarations.foldl (fun acc d => acc.insert d.name) acc
  let compare := compare && challengeNotBuilt?.isNone
  let headlines ← match challengeNotBuilt? with
    | some why => headlinesOf root project known (notBuilt? := some why)
    -- with a replay the comparison is made in the replay's environment, below
    | none => if compare && !kernelReplay then headlinesOf root project known else pure #[]
  let model ← modelOf root project state headlines
  let model := { model with stats := { model.stats with sourceChanged := changes } }
  -- the replay is of the project at `root`, which need not be the working directory
  let accepted ← IO.mkRef (none : Option Stats.AcceptedReplay)
  let model ← if kernelReplay then
      let config ← replayConfigOf root model.stats.layout
      let nodeOf (name : Lean.Name) := if known.contains name then some name else none
      let stats ← model.stats.withKernelReplayAt root model.replayTargets
        (config? := some config) (compare := compare) (nodeOf := nodeOf)
        (accepted := fun replay => accepted.set (some replay))
      pure { model with stats }
    else pure model
  -- a headline is about the compiled modules: checked against the sources the site shows once
  -- more, after the comparison and the replay, which take time
  let finder ← moduleFinderOf root project sources.get?
  let stats ← model.stats.withHeadlineSources finder
  let model := { model with stats }
  let title := titleOf root project model.stats.identity
  Informal.PreviewManifest.blueprintMainWithPreviewData (documentOf title project sources.get? graphRouting) args
    (extensionImpls := by exact extension_impls%) (model := model)
    -- side-by-side cards without highlighted declaration sources: the excerpts come from the data
    (config := Informal.PreviewManifest.withSideBySideDefaultStyle {})
    (sidebar? := some { homeLabel := "Home" })
    -- the Comparator pages' files highlighted as the cards are, from the data's occurrences
    (comparatorCode? := some fun mod text =>
      let occurrences := (project.modules.find? (·.module == mod)).map
        (·.declarations.flatMap (·.occurrences))
      some (Highlight.highlight text ⟨0, 0⟩ (occurrences.getD #[]) hovers))
    (projectRoot? := some root) (compiled? := some (← accepted.get, validate))

/-- `vbp code-site` (see the module docstring). -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] => IO.println usage; return 0
  | _ =>
  match parseOptions args {} with
  | .error e => IO.eprintln e; IO.eprintln usage; return 2
  | .ok { data := none, .. } => IO.eprintln "missing --data <file>"; IO.eprintln usage; return 2
  | .ok { data := some data, root, title, compare, challengeNotBuilt, kernelReplay,
          graphRouting, rest } =>
    let root := root.getD (← IO.currentDir)
    try generate data root title rest.toList compare challengeNotBuilt kernelReplay graphRouting
    catch e => IO.eprintln s!"vbp code-site: {e}"; return 1

end Informal.CodeSite
