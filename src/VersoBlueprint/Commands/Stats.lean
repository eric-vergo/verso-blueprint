/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/

import Lean
import Verso
import VersoManual
import VersoBlueprint.Axioms
import VersoBlueprint.CodeSite.Highlight
import VersoBlueprint.Commands.Common
import VersoBlueprint.Commands.SerializedExtension
import VersoBlueprint.Commands.SiteSections
import VersoBlueprint.Commands.WorkQueue
import VersoBlueprint.DeclarationSource
import VersoBlueprint.Git
import VersoBlueprint.Graph
import VersoBlueprint.Informal.Block.Store
import VersoBlueprint.Informal.ExternalCode
import VersoBlueprint.Lib.ExtensionDecode
import VersoBlueprint.Lib.Sha256
import VersoBlueprint.Meaning
import VersoBlueprint.RepoFile
import VersoBlueprint.ReplayView
import VersoBlueprint.Stats.Claims
import VersoBlueprint.Stats.Collect
import VersoBlueprint.Stats.Data
import VersoBlueprint.StatusColors
import VersoBlueprint.TraversalIndex

/-!
The "Project Stats" page: what a first-time reader of a project wants to know, on one page.

The page shows the project's identity (name, description, license, toolchain, key dependency
revisions, links), its headline result (the theorems of its Comparator challenge, when it has one),
how far along it is (nodes by progress status, overall and per chapter), how big it is, whether it
builds, and a short ledger of what the Lean code rests on (`sorry`, extra axioms, compiled code).
Every number comes from the project statistics captured with the render model
(`Informal.Stats`); the page needs no script. Each fact of the identity, each standard axiom
and each verdict is a link when it has a known address (`packageTreeHref?`, `leanReleaseHref?`,
`axiomDocHref?`, `verdictPill`), and a plain chip otherwise; the license file's address at the
commit the site is built from is the only version-control data the page uses
(`StatsPageView.resolveLinks`).

Each sentence on the page says what was looked at and no more. A status is about Lean code: its
words are "Lean complete" (a Lean statement, and no `sorry` in a node's declarations or in what
they use), never
"proved" for a definition and never a word about an informal statement. The headline's verdict
is about the Lean statement, in the build the site was generated from; it says "proved" only
when a kernel replay accepted the theorem with everything it depends on (`Informal.Replay`), and
the page has a band that says what was checked, by which checker, and what that leaves trusted.
Informal text (a
challenge's docstring, an author's claim about a manuscript) is shown with a caption naming its
source and the sentence that no tool compared it with the Lean statement
(`Informal.Meaning`); the page ends with a short explanation of the marks
(`Informal.Meaning.anchor`), which the notes link to.

Generators add the page to every site (`withStatsPage`), as an unnumbered page at the end of the
table of contents, unless the document places it itself with `{blueprint_stats}` or the generator
turns it off (`statsPage := false`, or the `--no-stats-page` flag).

The page is drawn in three steps: `StatsPageView.build` gathers what the page shows from the
statistics and the traversal (chapter titles, node links, the addresses of the summary and
work-queue pages), `StatsPageView.resolveLinks` adds the license file's address and the
highlighted statements, and `statsPageHtml` renders a view as a pure function.
-/

namespace Informal.Commands

open Lean
open Informal Data
open Informal.Stats
open Verso Doc Html Genre Manual
open Verso.Output.Html
open Verso.Multi (AllRemotes)

/-! ## The page's data -/

/-- An external link shown with the project's identity, such as its repository. -/
structure StatsLink where
  label : String
  href : String
deriving Inhabited, Repr, BEq, ToJson, FromJson

/-- The data of the stats page block: what the generator knows that the statistics do not. -/
structure StatsPageData where
  /-- The document's title, shown when the README has no heading. -/
  documentTitle : Option String := none
  /-- External links shown with the identity (generators pass their sidebar links). -/
  links : Array StatsLink := #[]
  /-- The address of the explanation of the marks (`meaningHref?`); the page fills it in from the
  site when it is drawn. -/
  meaningHref : Option String := Option.none
deriving Inhabited, Repr, BEq, ToJson, FromJson

/-- A Blueprint node as the page links to it. -/
structure StatsNodeRef where
  label : Name
  /-- The node's numbered title ("Theorem 6.1"), or its label. -/
  title : String
  href : Option String := none
deriving Inhabited, Repr

/-- A row of the per-chapter table. -/
structure StatsChapterRow where
  /-- The chapter's title, or the directory that names it in the site. -/
  title : String
  /-- The chapter's number, when it is numbered. -/
  number : Option String := none
  href : Option String := none
  progress : ProgressCounts := {}
deriving Inhabited, Repr

/-- Everything the page shows. -/
structure StatsPageView where
  stats : ProjectStats
  page : StatsPageData := {}
  /-- Per-chapter progress, in the order chapters first appear in the graph. -/
  chapters : Array StatsChapterRow := #[]
  /-- The nodes the ledger and the headline name. -/
  nodes : Array StatsNodeRef := #[]
  /-- Entries of the work queue (`workQueue`). -/
  workQueueSize : Nat := 0
  summaryHref : Option String := none
  workQueueHref : Option String := none
  /-- What the site as a whole may show in the success colour (`Replay.siteState`): without an
  accepted replay that covers every node, counts, bars and legends are neutral and say why. -/
  site : Replay.SiteState := .none Replay.noReplayText
  /-- The nodes with Lean code that an accepted replay does not cover, sorted. -/
  notReplayed : Array Name := #[]
  /-- The nodes whose Lean code an accepted replay covers, under which it found an axiom outside
  Lean's standard three, sorted (`ReplayView.Index.resting`). -/
  resting : Array Name := #[]
  /-- The nodes whose Lean source is not known to be the text that was compiled, sorted
  (`ReplayView.Index.sourceChanged`). -/
  sourceChanged : Array Name := #[]
  /-- The address of each challenge's page, by the challenge's name. -/
  challengeHrefs : Array (String × String) := #[]
  /-- Publication builds mark each rendered judgment with a fresh build identifier. -/
  evidenceBuild : Option String := none
  /-- The license file in the project's repository at the commit the site is built from, when the
  repository is on GitHub and tracks the file (`resolveLinks`). -/
  licenseHref : Option String := none
  /-- The highlighted Lean statement of each judged theorem, by challenge and theorem
  (`resolveLinks`); a theorem without one shows its statement as plain text. -/
  statementCode : Array ((String × Name) × Output.Html) := #[]
deriving Inhabited

/-- The id of the challenge file's section on a challenge's page. -/
def challengeFileId : String := "challenge-file"

/-- The id of the solution file's section on a challenge's page. -/
def solutionFileId : String := "solution-file"

/-- The title of the page `{blueprint_summary}` adds. -/
def summaryPageTitle : String := "Blueprint Summary"

/-- The title of the page `{blueprint_work_queue}` adds. -/
def workQueuePageTitle : String := "Ready to Prove"

/-- Generator flag that turns the automatic stats page off. -/
def noStatsPageFlag : String := "--no-stats-page"

/-- The folder of the automatic stats page in a multi-page site: its title as a page slug. -/
def statsPageFolder : String := (Verso.Multi.Slug.ofString statsPageTitle).toString

/-! ## Formatting -/

/-- A natural number with thousands separators: `13616` gives `"13,616"`. -/
def formatCount (n : Nat) : String := Id.run do
  let digits := (toString n).toList
  let len := digits.length
  let mut out := ""
  let mut i := 0
  for c in digits do
    if i > 0 && (len - i) % 3 == 0 then
      out := out.push ','
    out := out.push c
    i := i + 1
  return out

/-- `part` as a whole percentage of `total`, rounded down, so that 100% means all of it. -/
def percentOf (part total : Nat) : Nat :=
  if total == 0 then 0 else part * 100 / total

/-- The plural of an English noun as the page uses them (`proof`, `lemma`, `corollary`). -/
def pluralNoun (noun : String) : String :=
  if noun.endsWith "y" then (noun.dropEnd 1).copy ++ "ies" else noun ++ "s"

/-- A count with its noun: `1 theorem`, `2,133 lines`. -/
def countOf (n : Nat) (noun : String) : String :=
  s!"{formatCount n} {if n == 1 then noun else pluralNoun noun}"

/-- The part of `lean-toolchain` after the repository: `leanprover/lean4:v4.35.0` gives
`v4.35.0`. -/
def toolchainVersion (toolchain : String) : String :=
  let t := toolchain.trimAscii.copy
  match t.splitOn ":" with
  | [_, version] => version
  | _ => t

/-- The first seven characters of a commit. -/
def shortRev (rev : String) : String := (rev.take 7).copy

/-! ## Progress statuses -/

/-- A progress status as the page names and draws it. -/
structure ProgressBucket where
  /-- The class modifier and `data-bp-status` value. -/
  token : String
  label : String
  count : Nat
deriving Inhabited, Repr

/-- The words for a node whose Lean declarations, with everything they use, contain no `sorry`.
It is said of theorems and definitions alike, and says nothing about an informal statement. -/
def leanCompleteLabel : String := "Lean complete"

/-- The words of the bucket of nodes whose Lean source is not known to be the text that was
compiled: nothing is shown as known of their code. -/
def sourceChangedBucketLabel : String :=
  "Lean source changed since the build, in its module or a project module it imports, or not \
    known to match it, not shown as checked"

/-- The progress counts as buckets, most complete first, then the nodes whose Lean source is not
known to be the text that was compiled, when there are any. The tokens are the status tokens of
the stylesheet; the labels say what was looked at: the node's Lean code and the nodes it depends
on. The two buckets of `sorry`-free code are drawn in a success colour only under an accepted
kernel replay; in any other `site` state their labels say what the count rests on. -/
def progressBuckets (c : ProgressCounts)
    (site : Replay.SiteState := .none Replay.noReplayText) : Array ProgressBucket :=
  let note := (site.note?.map (s!" ({·})")).getD ""
  #[
  { token := "fully-proved", label := s!"Lean complete, dependencies too{note}",
    count := c.formalizedWithAncestors },
  { token := "open-ancestors", label := s!"Lean complete, a dependency is not{note}",
    count := c.formalized },
  { token := "incomplete", label := "Lean code incomplete", count := c.incomplete },
  { token := "ready", label := "ready to formalize", count := c.ready },
  { token := "not-ready", label := "not ready", count := c.notReady }
] ++ (if c.sourceChanged == 0 then #[] else #[
  { token := "source-changed", label := sourceChangedBucketLabel, count := c.sourceChanged }])

/-! ## HTML helpers -/

private def txt (s : String) : Output.Html := .text s

private def el (tag cls : String) (content : Output.Html)
    (attrs : Array (String × String) := #[]) : Output.Html :=
  .element tag (#[("class", cls)] ++ attrs) content

private def link (href? : Option String) (content : Output.Html) : Output.Html :=
  match href? with
  | some href => .element "a" #[("href", href)] content
  | Option.none => content

private def code (s : String) : Output.Html := .element "code" #[] (txt s)

/-- Items separated by `", "`. -/
private def commaList (items : Array Output.Html) : Output.Html :=
  .seq <| items.foldl (init := #[]) fun acc item =>
    if acc.isEmpty then #[item] else acc ++ #[txt ", ", item]

/-- A band: its title, then its content in a body of its own, so that the rules a site sets for the
paragraphs and lists of a page's sections (a reading measure, list-item spacing) stay out of it. -/
private def band (cls title : String) (content : Array Output.Html)
    (attrs : Array (String × String) := #[]) : Output.Html :=
  el "section" s!"bp_stats_band {cls}" (.seq #[el "h2" "bp_stats_band_title" (txt title),
    el "div" "bp_stats_band_body" (.seq content)]) attrs

/-- The host of an `https://` address: `https://github.com/o/r` gives `github.com`. -/
def hostOf (href : String) : String :=
  ((href.drop "https://".length).toString.splitOn "/").head!

/-- A link that leaves the site, marked as such for the stylesheet and named by its host when it
has no title of its own. -/
private def externalLink (cls href : String) (content : Output.Html)
    (attrs : Array (String × String) := #[]) : Output.Html :=
  let title := if attrs.any (·.1 == "title") then #[] else #[("title", hostOf href)]
  .element "a" (#[("class", s!"{cls} bp_stats_external"), ("href", href)] ++ title ++ attrs) content

/-- A Lean name as code that, when it cannot fit on its line, breaks only after one of its dots. -/
def theoremNameHtml (n : Name) : Output.Html :=
  let parts := (n.toString.splitOn ".").toArray
  el "code" "bp_stats_theorem_name" (.seq <| parts.mapIdx fun i part =>
    if i == 0 then txt part else .seq #[txt ".", .element "wbr" #[] .empty, txt part])

/-! ## Addresses of the identity's facts and the axioms -/

/-- A GitHub repository's address, `https://github.com/<owner>/<name>`, from a remote URL in any of
the spellings `Git.githubRepositoryUrl?` knows, when the path is exactly an owner and a name of
letters, digits, `-`, `_` and `.`; otherwise `none`. -/
def githubRepository? (url : String) : Option String := do
  let repo ← Git.githubRepositoryUrl? url
  let path := (repo.drop "https://github.com/".length).toString
  let path := if path.endsWith "/" then (path.dropEnd 1).toString else path
  let path := if path.endsWith ".git" then (path.dropEnd 4).toString else path
  let parts := path.splitOn "/"
  let ok (p : String) := !p.isEmpty && p != "." && p != ".." &&
    p.all fun c => c.isAlphanum || c == '-' || c == '_' || c == '.'
  guard (parts.length == 2 && parts.all ok)
  return s!"https://github.com/{path}"

/-- Whether `rev` is a full Git commit hash: forty hexadecimal digits. -/
def isFullCommit (rev : String) : Bool :=
  rev.length == 40 && rev.all Char.isHexDigit

/-- The tree of a locked package at its locked commit, `https://github.com/<owner>/<name>/tree/<rev>`,
and in it the package's folder when the package is not the repository's root (`subDir`): only for
a `git` package from GitHub locked to a full commit, with a folder of plain path segments. A
`path` package, a repository on another host and a revision that is not a commit have no
address. -/
def packageTreeHref? (pkg : ManifestPackage) : Option String := do
  guard (pkg.source == "git")
  let repo ← githubRepository? (← pkg.url)
  let rev ← pkg.rev
  guard (isFullCommit rev)
  match pkg.subDir with
  | Option.none => return s!"{repo}/tree/{rev}"
  | some dir =>
    let segments := (dir.splitOn "/").filter (!·.isEmpty)
    guard (!segments.isEmpty && segments.all fun s => s != "." && s != ".." &&
      s.all fun c => c.isAlphanum || c == '-' || c == '_' || c == '.')
    return s!"{repo}/tree/{rev}/{"/".intercalate segments}"

/-- Whether `v` is a Lean release or release candidate tag: `v4.36.0`, `v4.36.0-rc1`. -/
def isLeanReleaseTag (v : String) : Bool :=
  let number (p : String) := !p.isEmpty && p.all Char.isDigit
  let (core, rcOk) := match v.splitOn "-rc" with
    | [core] => (core, true)
    | [core, n] => (core, number n)
    | _ => ("", false)
  rcOk && core.startsWith "v" &&
    match (core.drop 1).toString.splitOn "." with
    | [a, b, c] => number a && number b && number c
    | _ => false

/-- The release page of the Lean version a `lean-toolchain` names
(`https://github.com/leanprover/lean4/releases/tag/<version>`): only for `leanprover/lean4` (named,
or implied by a bare version) and a release or release candidate tag. A nightly, a custom
toolchain or a channel such as `stable` has no address. -/
def leanReleaseHref? (toolchain : String) : Option String :=
  let t := toolchain.trimAscii.toString
  let version? := match t.splitOn ":" with
    | ["leanprover/lean4", v] => some v
    | [v] => some v
    | _ => none
  version?.bind fun v =>
    if isLeanReleaseTag v then some s!"https://github.com/leanprover/lean4/releases/tag/{v}" else none

/-- The Lean releases whose Language Reference is published under its version
(`https://lean-lang.org/doc/reference/4.<minor>.0`) with the sections `axiomDocHref?` links to:
4.19.0 to 4.36.0, each checked. -/
def versionedReferenceMinors : List Nat := (List.range 18).map (· + 19)

/-- The Lean Language Reference of the version a `lean-toolchain` names, when it is a release of
`versionedReferenceMinors`, and the latest reference otherwise (a release candidate, a nightly, a
custom toolchain, an unknown version or no toolchain). Decided from the toolchain's form alone. -/
def leanReferenceBase (toolchain : Option String) : String :=
  let latest := "https://lean-lang.org/doc/reference/latest"
  match toolchain with
  | some t =>
    if (leanReleaseHref? t).isNone then latest else
    match (toolchainVersion t).splitOn "." with
    | ["v4", minor, "0"] =>
      if (minor.toNat?.any fun n => versionedReferenceMinors.contains n && toString n == minor) then
        s!"https://lean-lang.org/doc/reference/4.{minor}.0"
      else latest
    | _ => latest
  | Option.none => latest

/-- The Lean Language Reference's account of one of Lean's standard axioms, in the reference at
`reference` (`leanReferenceBase`): `propext` and `Quot.sound` where they are documented,
`Classical.choice` in the section on the standard axioms, which states it. Any other axiom has no
address here. -/
def axiomDocHref? (reference : String) (a : Name) : Option String :=
  if a == ``propext then some s!"{reference}/The-Type-System/Propositions/#propext"
  else if a == ``Quot.sound then some s!"{reference}/The-Type-System/Quotients/#Quot___sound"
  else if a == ``Classical.choice then some s!"{reference}/Axioms/#standard-axioms"
  else none

/-! ## Identity -/

/-- A package's name as a reader writes it: without the `«»` that quote it in a manifest. -/
def shownPackageName (name : String) : String :=
  if name.startsWith "«" && name.endsWith "»" && name.length > 2 then
    ((name.drop 1).dropEnd 1).toString
  else name

/-- What the page's reports are reports of: one build. A site of a port, or of a project built
with other revisions than its release names, must not read as a check of that release. -/
def thisBuildText (identity : ProjectIdentity) : String :=
  let lean := identity.toolchain.map fun t => s!"Lean {toolchainVersion t}"
  let packages : Option String :=
    if (identity.packages.filter (!·.inherited)).isEmpty then Option.none
    else some "the package revisions above"
  let made := match lean, packages with
    | some l, some p => s!", made with {l} and {p}"
    | some l, Option.none => s!", made with {l}"
    | Option.none, some p => s!", made with {p}"
    | Option.none, Option.none => ""
  s!"This page reports on one build{made}. No other toolchain or revision was checked."

private def identityHtml (view : StatsPageView) : Output.Html :=
  let identity := view.stats.identity
  let name := identity.shownTitle? <|> view.page.documentTitle <|> identity.name
  -- a chip is a link when its fact has an address, and a plain chip otherwise
  let chip (cls : String) (href? : Option String) (content : Output.Html)
      (attrs : Array (String × String) := #[]) : Output.Html :=
    match href? with
    | some href => externalLink s!"bp_stats_chip {cls}" href content attrs
    | Option.none => el "span" s!"bp_stats_chip {cls}" content attrs
  let fact (key label : String) (values : Array Output.Html) : Output.Html :=
    el "div" "bp_stats_fact" (.seq #[
      el "dt" "bp_stats_fact_label" (txt label),
      el "dd" "bp_stats_fact_value" (el "ul" "bp_stats_chips" (.seq (values.map fun v =>
        .element "li" #[] v)))]) #[("data-bp-fact", key)]
  let license : Output.Html := match identity.license with
    | some info =>
      fact "license" "License" #[chip "bp_stats_chip_license" view.licenseHref
        (txt (info.spdx.getD info.file)) #[("data-bp-license-file", info.file)]]
    | Option.none => fact "license" "License" #[
        chip "bp_stats_chip_license bp_stats_chip_missing" Option.none (txt "No license file")]
  let toolchain : Output.Html := match identity.toolchain with
    | some t => fact "lean" "Lean" #[chip "bp_stats_chip_toolchain" (leanReleaseHref? t)
        (txt (toolchainVersion t)) #[("data-bp-toolchain", t.trimAscii.toString)]]
    | Option.none => .empty
  let packages := identity.packages.filter (!·.inherited) |>.map fun pkg =>
    let version := match pkg.rev with
      | some rev => match pkg.inputRev with
        | some input => if Git.sameRevision input rev then shortRev rev else s!"{input} · {shortRev rev}"
        | Option.none => shortRev rev
      | Option.none => pkg.dir.map (fun _ => "local") |>.getD pkg.source
    chip "bp_stats_chip_package" (packageTreeHref? pkg) (.seq #[
      el "span" "bp_stats_chip_name" (txt (shownPackageName pkg.name)), txt " ",
      el "span" "bp_stats_chip_version" (txt version)]) #[("data-bp-package", pkg.name)]
  let links : Output.Html :=
    if view.page.links.isEmpty then .empty
    else el "div" "bp_stats_fact" (.seq #[
      el "dt" "bp_stats_fact_label" (txt "Links"),
      el "dd" "bp_stats_fact_value" (el "ul" "bp_stats_chips bp_stats_links"
        (.seq <| view.page.links.map fun l =>
          .element "li" #[] (.element "a" #[("href", l.href)] (txt l.label))))])
      #[("data-bp-fact", "links")]
  el "section" "bp_stats_band bp_stats_identity" <| el "div" "bp_stats_band_body" <| .seq #[
    match name with
    | some n => el "p" "bp_stats_name" (txt n)
    | Option.none => .empty,
    match identity.description with
    | some d => el "p" "bp_stats_description" (txt d)
    | Option.none => .empty,
    el "dl" "bp_stats_facts" (.seq #[license, toolchain,
      if packages.isEmpty then .empty else fact "packages" "Packages" packages, links]),
    el "p" "bp_stats_this_build" (txt (thisBuildText identity)) #[("data-bp-build", "this-build")]
  ]

/-! ## Headline -/

/-- The axioms a verdict does not allow, in words: against the challenge's list when it states
one, else against Lean's standard three. -/
private def notAllowedText (t : HeadlineTheorem) : String :=
  let names := ", ".intercalate (t.axiomsNotAllowed.toList.map (·.toString))
  let one := t.axiomsNotAllowed.size == 1
  if t.axiomsPermitted.isSome then
    s!"{if one then "an axiom" else "axioms"} the challenge does not permit ({names})"
  else s!"{if one then "an axiom" else "axioms"} outside Lean's standard three ({names})"

/-- The verdict when the comparison's conditions are met and nothing was replayed for the
theorem: exactly what the compiled files report. -/
def conditionsMetText : String :=
  "Same Lean statement as the challenge; no sorry; permitted axioms: as the compiled files \
    report, not replayed by a kernel"

/-- The verdict when the comparison's conditions are met and a replay stopped without a
verdict. -/
def conditionsMetNoVerdictText : String :=
  "Same Lean statement as the challenge; no sorry; permitted axioms: as the compiled files \
    report, with no verdict of a kernel replay"

/-- The verdict when the comparison's conditions are met and the replay found under the theorem
`axioms` outside Lean's standard three (which the challenge may permit): the theorem was not
exported and not checked, since both checkers decline an export that uses such an axiom. -/
def conditionsMetNotCheckedText (axioms : Array Name) : String :=
  let names := ", ".intercalate (axioms.toList.map (·.toString))
  let one := axioms.size == 1
  s!"Same Lean statement as the challenge; not checked by the kernel replay: it rests on \
    {if one then "an axiom" else "axioms"} outside Lean's standard three ({names}), and a replay \
    checks only what rests on the standard three alone, so it is not shown as proved"

/-- The verdict on a theorem whose comparison's conditions are met when a checker rejected the
build. A checker stops at its first problem, which need not be in this theorem's proof. -/
def rejectedVerdictText : String := "Not accepted: a kernel checker rejected this build"

/-- The verdict when one checker accepted the build and the other rejected it. -/
def disagreedVerdictText : String :=
  "Not accepted: the two kernel checkers disagree on this build"

/-- The verdict on a theorem of the challenge: a token for markup and the words shown. The
words are about the Lean statement. "Proved" is said only of the same Lean statement as the
challenge's, without `sorry`, without an axiom the verdict does not allow, and with the theorem
and everything it depends on accepted by a kernel replay (`standing`). When the replay rejected
the build the verdict says so; without a verdict of a replay it says what the compiled files
report (`conditionsMetText`), or that no verdict was reached; when the replay accepted the
theorem and found an axiom under it the verdict is not allowed, it says so. -/
def headlineVerdict (t : HeadlineTheorem)
    (standing : Replay.Standing := .notReplayed Replay.noReplayText)
    (replay? : Option Replay.Result := none) : String × String :=
  if t.conditionsMet then
    match standing with
    | .accepted => ("proved", "Lean statement proved")
    | .rejected =>
      if replay?.any (·.outcome == .disagreed) then ("rejected", disagreedVerdictText)
      else ("rejected", rejectedVerdictText)
    | .notReplayed _ => ("not-replayed", conditionsMetText)
    | .noVerdict _ => ("not-replayed", conditionsMetNoVerdictText)
    | .notChecked axioms => ("axioms", conditionsMetNotCheckedText axioms)
    | .sourceChanged why =>
      ("not-replayed", s!"Same Lean statement as the challenge; not shown as checked: {why}")
  else match t.solution with
    | .same =>
      if t.sorryFree == some false then
        ("sorry", "Same Lean statement as the challenge; the proof uses sorry")
      else if !t.axiomsNotAllowed.isEmpty then
        ("axioms", s!"Same Lean statement as the challenge; the proof rests on {notAllowedText t}")
      else ("open", "Same Lean statement as the challenge; not proved")
    | .differs =>
      let what := match t.difference, t.differingDeclaration with
        | some d, some decl => s!": {d} ({decl})"
        | some d, Option.none => s!": {d}"
        | Option.none, some decl => s!" ({decl})"
        | Option.none, Option.none => ""
      ("differs", s!"Lean statement differs from the challenge{what}")
    | .missing => ("missing", "Not in the solution")
    | .hole => ("hole", "Definition hole")
    | .notCompared => ("not-compared", "Not compared")
    | .notTheorem =>
      let what := (t.difference.map (s!": {·}")).getD ""
      ("not-theorem", s!"Not a theorem in the challenge{what}; only a theorem is judged as \
        proved")

/-- The id of an entry of the explanation of the marks (`meaningItems`), from its title's first
clause: "Kernel replay, and the check mark on a node" gives `bp-meaning-kernel-replay`. -/
def meaningEntryId (title : String) : String :=
  let clause := (title.splitOn ",").head!.trimAscii.toString.toLower
  let slug := String.ofList (clause.toList.map fun c => if c.isAlphanum then c else '-')
  s!"bp-meaning-{slug}"

/-- The entry of the explanation of the marks that explains a verdict (`headlineVerdict`'s token,
and whether the comparison's conditions were met): the replay's entry for a verdict a kernel replay
decided or did not reach, among them the theorem the replay did not check because it rests on an
axiom outside the standard three; the axioms' entry for a proof that rests on an axiom the verdict
does not allow; and the headline's entry, which says what the comparison requires, for the rest. -/
def verdictMeaningTitle (token : String) (conditionsMet : Bool := false) : String :=
  if token == "rejected" || token == "not-replayed" || (token == "axioms" && conditionsMet) then
    "Kernel replay, and the check mark on a node"
  else if token == "axioms" then "Axioms"
  else "Lean statement proved, in the headline"

/-- A verdict as a pill. With the explanation of the marks on the site (`meaningHref`), the pill is
a link to the entry that explains it, and to nothing else. -/
def verdictPill (meaningHref : Option String) (token words : String) (conditionsMet : Bool) :
    Output.Html :=
  let pill := el "span" s!"bp_stats_verdict bp_stats_verdict_{token}" (txt words)
  match meaningHref with
  | some href =>
    let page := (href.splitOn "#").head!
    .element "a" #[("class", s!"bp_stats_verdict_link bp_stats_verdict_link_{token}"),
      ("href", s!"{page}#{meaningEntryId (verdictMeaningTitle token conditionsMet)}")] pill
  | Option.none => pill

/-- How the solution declares a definition of the challenge, in a few words. -/
def definitionVerdict : Correspondence → String
  | .same => "same in the solution"
  | .hole => "definition hole, supplied by the solution"
  | .differs => "differs in the solution"
  | .missing => "not in the solution"
  | .notCompared => "not compared"
  | .notTheorem => "not a theorem"

/-- Why a challenge was not compared, as a clause, and what to do about it, when there is
something to do. -/
def unavailableReason : Unavailable → String × String
  | .configInvalid => ("comparator.json could not be read or lacks the fields lake comparator \
      needs", "")
  | .challengeNotBuilt => ("the challenge module has not been built", "")
  | .challengeOutOfDate =>
    ("the compiled challenge module does not match its source", "build it again after an edit")
  | .challengeProvenanceUnknown => ("it is not known that the compiled challenge module was \
      compiled from its source as shown", "")
  | .challengeUnreadable => ("the compiled challenge module could not be read", "")
  | .solutionNotImported => ("the Blueprint does not import the solution module", "")
  | .importsNotAvailable => ("the challenge imports a module the Blueprint does not import", "")
  | .modulesNotLoaded => ("the compiled modules were not loaded for the comparison", "")
  | .solutionOutOfDate => ("a module the proof uses changed since the build",
      "build it again after an edit")
  | .solutionProvenanceUnknown => ("a module the proof uses is not known to match the build", "")
  | .moduleAmbiguous => ("a module of the comparison has a compiled file in more than one \
      directory of the search path, so which of them a build means depends on the order of the \
      path", "give the challenges of each project folder names of their own")

/-- The one sentence for a challenge that was not compared, with what lies behind the reason
(`detail?`, a module, a file or a message) in parentheses: "Not compared: the challenge module
has not been built (Comparator.Demo.Challenge)." -/
def notComparedText (u : Unavailable) (detail? : Option String := none) : String :=
  let (reason, advice) := unavailableReason u
  let detail := (detail?.map (s!" ({·})")).getD ""
  let advice := if advice.isEmpty then "" else s!"; {advice}"
  s!"Not compared: {reason}{detail}{advice}."

private def axiomChip (reference : String) (a : Name) : Output.Html :=
  let cls := AxiomClass.ofName a
  let attrs := #[("data-bp-axiom-class", cls.token), ("title", cls.description)]
  -- each of Lean's standard axioms links to the Lean Language Reference; no other axiom does
  .element "li" #[] <| match axiomDocHref? reference a with
    | some href => externalLink s!"bp_stats_axiom bp_stats_axiom_{cls.token}" href (code a.toString) attrs
    | Option.none => el "span" s!"bp_stats_axiom bp_stats_axiom_{cls.token}" (code a.toString) attrs

/-- The caption of the axioms of a judged theorem's proof: what the line is, and, unless the
verdict is that the theorem is proved, that the list is what the build reports, which no kernel
checker confirmed. -/
def axiomsCaption (proved : Bool) : String :=
  if proved then "Axioms of the solution's proof"
  else "Axioms of the solution's proof, as the build reports them, not confirmed by the kernel \
    checkers"

/-- The note after the axioms of a judged theorem's proof: "no axioms" or "the standard axioms of
Lean's logic only" beside a proved verdict; beside any other verdict the same said of the build's
report, so that it does not read as a finding. -/
def axiomsNoteText (axioms : Array Name) (proved : Bool) : String :=
  if axioms.isEmpty then (if proved then "no axioms" else "none reported")
  else if axioms.all (AxiomClass.ofName · == .standard) then
    if proved then "the standard axioms of Lean's logic only"
    else "only the standard axioms of Lean's logic reported"
  else ""

private def axiomsHtml (reference : String) (t : HeadlineTheorem) (proved : Bool) : Output.Html :=
  if t.solution == .missing || t.solution == .notCompared || t.solution == .notTheorem then .empty
  else
  let note := axiomsNoteText t.axioms proved
  let permitted : Output.Html :=
    if t.axiomsNotAllowed.isEmpty then .empty
    else el "span" "bp_stats_axioms_note bp_stats_axioms_not_permitted"
      (txt s!"uses {notAllowedText t}")
  el "div" "bp_stats_axioms" (.seq #[
    el "span" "bp_stats_caption" (txt (axiomsCaption proved)),
    el "ul" "bp_stats_axiom_list" (.seq (t.axioms.map (axiomChip reference))),
    if note.isEmpty then .empty else el "span" "bp_stats_axioms_note" (txt note),
    permitted])

private def nodeRef? (view : StatsPageView) (label : Name) : Option StatsNodeRef :=
  view.nodes.find? (·.label == label)

private def nodeLink (view : StatsPageView) (label : Name) : Output.Html :=
  match nodeRef? view label with
  | some ref => link ref.href (txt ref.title)
  | Option.none => txt label.toString

/-- The address of a section of a challenge's page (`challengeFileId`, `solutionFileId`), when the
site has the page. -/
def challengeSectionHref? (view : StatsPageView) (challenge id : String) : Option String :=
  (view.challengeHrefs.find? (·.1 == challenge)).map fun (_, href) =>
    s!"{(href.splitOn "#").head!}#{id}"

/-- The link to the explanation of the marks, with a space before it. -/
private def meaningLink (view : StatsPageView) : Output.Html :=
  match view.page.meaningHref with
  | some href => .seq #[txt " ", .element "a" #[("href", href), ("class", "bp_meaning_link")]
      (txt Informal.Meaning.linkText)]
  | Option.none => .empty

/-- The caption of a challenge theorem's docstring: whose words they are, and that nothing
compared them with the Lean statement. -/
def challengeDocCaption : String :=
  s!"Docstring in the challenge ({Informal.Meaning.uncheckedTag})"

/-- The link from a judged theorem to its node. The node's title is the site's own: a written
Blueprint numbers its nodes, so the link says that the number is the Blueprint's. -/
private def theoremNodeHtml (view : StatsPageView) (t : HeadlineTheorem) : Output.Html :=
  match t.node with
  | Option.none => .empty
  | some label =>
    let ref? := nodeRef? view label
    let title := (ref?.map (·.title)).getD label.toString
    let text := if title.endsWith t.name.toString || title.endsWith label.toString then
        "Its node on this site"
      else s!"This site's {title}"
    el "span" "bp_stats_theorem_node" (link (ref?.bind (·.href)) (txt text))

/-- Why a rejection stands against every verdict, also that of a challenge whose own proof is
sound: the replay checks one export of the whole build, and a checker stops at its first
problem. -/
def replayCoversBuildText : String :=
  "The replay covers the whole build, and a checker stops at the first declaration it rejects, \
    so a rejection stands against every theorem judged on this site, also one whose proof does \
    not use the rejected declaration."

/-- The line under a verdict that rests on the comparison's conditions: what the kernel replay
did for the judged theorem (`standing`). -/
def replayNoteText (replay? : Option Replay.Result) (standing : Replay.Standing) : String :=
  let checker := (replay?.map (·.checkerName)).getD "the kernel checkers"
  match standing with
  | .accepted =>
    let earlier :=
      if replay?.any (·.reproducible) then
        " (in this run, or in an earlier one for an export identical to this build's)"
      else if replay?.any (·.recorded) then
        " (in an earlier run, for an export identical to this build's)"
      else ""
    s!"Kernel replay: {checker} each checked this theorem and every constant it depends on, \
      in this project, in its dependencies and in Lean's own library, starting from its own \
      built-in prelude, and both accepted it{earlier}."
  | .rejected =>
    let what := (replay?.map (·.rejectionText)).getD "a kernel checker rejected this build"
    let message := ((replay?.bind (·.message)).map (s!": {·}")).getD ""
    s!"Kernel replay: {what}{message}. {replayCoversBuildText}"
  | .notReplayed why => s!"No kernel replay: {why}."
  | .noVerdict why => s!"No verdict of a kernel replay: {why}."
  | .notChecked axioms => s!"Kernel replay: not checked: {Replay.notCheckedClause axioms}."
  | .sourceChanged why => s!"Not shown as checked: {why}."

/-- What the replay establishes for a judged theorem of a headline: whether both checkers
checked the theorem with everything it depends on. A theorem that rests on an axiom outside
Lean's standard three is not checked, whatever the challenge `_headline` permits: both checkers
decline an export that uses such an axiom. -/
def headlineStanding (replay? : Option Replay.Result) (_headline : Headline)
    (t : HeadlineTheorem) : Replay.Standing :=
  Replay.provedStanding replay? #[t.name]

/-- The caller's fresh build identifier for a publication with replay evidence. -/
def evidenceBuildVar : String := DeclarationSource.evidenceBuildVar

/-- A stable anchor for one comparison on the stats page or on its challenge page. -/
def comparisonAnchor (summary : Bool) (h : Headline) (t : HeadlineTheorem) : String :=
  let tag := if summary then "bp-headline-" else "bp-result-"
  tag ++ Sha256.hexOfString ("\n".intercalate
    [h.name, h.challengeModule.toString, h.solutionModule.toString, NameJson.encode t.name])

/-- The link on a theorem's name. In a publication it identifies the exact judgment and build. -/
def comparisonLink (build? : Option String) (summary : Bool) (h : Headline)
    (t : HeadlineTheorem) (token href : String) : Output.Html :=
  let attrs := #[("class", "bp_stats_theorem_name_link"), ("href", href)]
  let extra := match build? with
    | some build => #[("id", comparisonAnchor summary h t), ("data-bp-build", build),
        ("data-bp-result", token)]
    | Option.none => #[]
  .element "a" (attrs ++ extra) (theoremNameHtml t.name)

private def headlineTheoremHtml (view : StatsPageView) (summary : Bool) (h : Headline)
    (t : HeadlineTheorem) :
    Output.Html :=
  let replay? := view.stats.replay
  let standing := headlineStanding replay? h t
  let (token, verdict) := headlineVerdict t standing replay?
  let claim? := view.stats.claims.bind (·.view? t.name)
  let replayNote : Output.Html :=
    if !t.conditionsMet then .empty
    else el "p" s!"bp_stats_replay_note bp_stats_replay_note_{token}"
      (txt (replayNoteText replay? standing)) #[("data-bp-replay", token)]
  -- the card's success colours follow the replay behind this verdict, and only a verdict that
  -- the theorem is proved is in the accepted scope
  let scope := if standing.isAccepted && token != "proved" then StatusColors.replayNoneClass
    else standing.scopeClass
  let statement : Output.Html :=
    match view.statementCode.find? (·.1 == (h.name, t.name)) with
    | some (_, html) => el "div" "bp_stats_statement bp_stats_statement_code" html
    | Option.none => el "pre" "bp_stats_statement" (code t.statement)
  el "div" s!"bp_stats_theorem {scope}" (.seq #[
    el "div" "bp_stats_theorem_head" (.seq #[
      match challengeSectionHref? view h.name challengeFileId with
      | some href => comparisonLink view.evidenceBuild summary h t token href
      | Option.none => theoremNameHtml t.name,
      verdictPill view.page.meaningHref token verdict t.conditionsMet,
      theoremNodeHtml view t]),
    replayNote,
    if t.statement.isEmpty then .empty
    else .seq #[
      el "p" "bp_stats_caption bp_stats_statement_caption" (txt "Lean statement, from the challenge"),
      statement],
    axiomsHtml (leanReferenceBase view.stats.identity.toolchain) t (token == "proved"),
    match t.docstring with
    | some d => el "div" "bp_stats_theorem_informal" (.seq #[
        el "p" "bp_stats_caption bp_stats_doc_caption" (txt challengeDocCaption),
        el "p" "bp_stats_theorem_doc" (txt d)]) #[("data-bp-statement-source", "docstring")]
    | Option.none => .empty,
    match claim? with
    | some c => c.render view.page.meaningHref
    | Option.none => .empty
  ]) #[("data-bp-theorem", t.name.toString), ("data-bp-verdict", token)]

/-- The one line a page without a Comparator challenge shows instead of the card. -/
def headlineHintText : String :=
  "No headline result: a Comparator challenge (a module that states the main theorems with " ++
    "sorry, and a solution module that proves them) would add one here."

/-- What the headline's comparison is and is not, in one sentence after the two file names. The
comparison itself runs no kernel; whether a kernel replay stands behind a verdict is said with
the verdict (`replayNoteText`) and in the replay band. -/
def headlineMethodText : String :=
  "Compared by this site's generator from the compiled modules of this build, which it does not \
    rebuild in a sandbox as lake comparator does. The comparison runs no kernel: a verdict says \
    “proved” only when a kernel replay accepted the theorem with everything it depends on."

/-- The band of one challenge's headline: its verdicts, what was not judged, its definitions, its
files, and a link to its page (`Informal.Commands.Comparator`). With several challenges the band
names its challenge. -/
def challengeBandHtml (view : StatsPageView) (h : Headline) (several : Bool)
    (pageLink : Bool := true) : Output.Html :=
    let source : Output.Html :=
      -- each file links to its text in full on the challenge's page
      let file (path : String) (id : String) : Output.Html :=
        match challengeSectionHref? view h.name id with
        | some href => .element "a" #[("class", "bp_stats_file_link"), ("href", href)] (code path)
        | Option.none => code path
      let challenge := file (h.challengeFile.getD h.challengeModule.toString) challengeFileId
      let solution := file (h.solutionFile.getD h.solutionModule.toString) solutionFileId
      -- what the comparison is and is not, only where one was made
      let method : Output.Html :=
        if h.unavailable.isSome then txt "."
        else .seq #[txt s!". {headlineMethodText}", meaningLink view]
      el "p" "bp_stats_headline_source" (.seq #[txt "Comparator challenge ", challenge,
        txt ", solution ", solution, method])
    let page : Output.Html := match view.challengeHrefs.find? (·.1 == h.name) with
      | some (_, href) => if !pageLink then .empty else el "p" "bp_stats_challenge_page" (.seq #[
          .element "a" #[("href", href), ("class", "bp_stats_challenge_link")]
            (txt s!"Challenge {h.name}: files, configuration and verdict")])
      | Option.none => .empty
    let unavailable : Output.Html := match h.unavailable with
      | some u =>
        el "p" "bp_stats_headline_unavailable" (txt (notComparedText u h.unavailableDetail))
      | Option.none => .empty
    let definitions : Output.Html :=
      if h.definitions.isEmpty then .empty
      else el "p" "bp_stats_headline_definitions" (.seq #[
        el "span" "bp_stats_caption" (txt "Definitions of the challenge"), txt " ",
        commaList (h.definitions.map fun d =>
          .seq #[code d.name.toString, txt s!" ({definitionVerdict d.solution})"])])
    let theorems : Output.Html :=
      if !h.theorems.isEmpty then .seq (h.theorems.map (headlineTheoremHtml view pageLink h))
      -- a challenge that could not be read states nothing either way
      else if h.unavailable.isSome then .empty
      else el "p" "bp_stats_headline_unavailable" (txt "The challenge states no theorem.")
    let unjudged : Output.Html :=
      if h.unjudged.isEmpty then .empty
      else el "details" "bp_stats_more bp_stats_headline_unjudged" (.seq #[
        .element "summary" #[] (txt s!"Theorems of the challenge that are not judged \
          ({formatCount h.unjudged.size})"),
        el "ul" "bp_stats_files" (.seq (h.unjudged.map fun (n, why) =>
          .element "li" #[] (.seq #[code n.toString, txt s!": {why}"])))])
    let title := if several then s!"Headline result: {h.name}" else "Headline result"
    band "bp_stats_headline" title #[unavailable, theorems, unjudged, definitions, source, page]
      #[("data-bp-challenge", h.name)]

/-- The headline results: a band for each Comparator challenge, or the hint that a challenge would
add one. Every band is drawn from that challenge's own headline, so with several challenges each
verdict stays exactly what its own comparison and the replay establish. -/
private def headlineHtml (view : StatsPageView) : Output.Html :=
  if view.stats.challenges.isEmpty then el "p" "bp_stats_headline_hint" (txt headlineHintText)
  else
    let several := view.stats.challenges.size > 1
    .seq (view.stats.challenges.map (challengeBandHtml view · several))

/-! ## Kernel replay -/

/-- The token of a replay for markup: `accepted`, `rejected` or `none`. -/
def replayToken (replay? : Option Replay.Result) : String :=
  match replay?.map (·.outcome) with
  | some Replay.Outcome.accepted => "accepted"
  | some Replay.Outcome.rejected | some Replay.Outcome.disagreed => "rejected"
  | _ => "none"

/-- What one checker answered, in a few words: "accepted 3,402 declaration records", "rejected
it: …", with how long it ran and the most memory it was seen to hold when they are known. -/
def checkerRunText (c : Replay.CheckerRun) : String :=
  let said := c.message.map (s!": {·}") |>.getD ""
  let answer := match c.answer with
    | .accepted =>
      match c.declarations with
      | some n => s!"accepted the export ({Replay.counted n "declaration record"})"
      | Option.none => "accepted the export"
    | .rejected => s!"rejected the export{said}"
    | .declined => s!"declined to check the export{said}"
    | .error => s!"ended with an error{said}"
    | .noAnswer => s!"gave no answer{(c.message.map (s!" ({·})")).getD ""}"
    | .timedOut => "was stopped at the time limit"
    | .overMemory => "was stopped over its memory limit"
    | .notStarted => s!"could not be started{said}"
  let mib (b : Nat) := (b + 1024 * 1024 - 1) / (1024 * 1024)
  let used := match c.ms, c.peakBytes with
    | some ms, some peak => s!" ({(ms + 500) / 1000} s, at most {mib peak} MiB of memory)"
    | some ms, Option.none => s!" ({(ms + 500) / 1000} s)"
    | _, _ => ""
  -- which program it was: the file's SHA-256, also for one a setting named
  let file := (c.sha256.map fun h => s!"; its file's SHA-256 begins {(h.take 12).copy}").getD ""
  s!"{c.label} {answer}{used}{file}"

/-- What the page says when the generator ran no replay. -/
def noReplaySummary : String :=
  s!"Not replayed by a kernel: {Replay.noReplayText}. The marks on this site say what the \
    compiled files report."

/-- At most this many modules and challenges are named in a sentence on sources that are not
known to be the build's; the band lists every module below it. -/
def buildSourcesNamed : Nat := 3

/-- The modules and challenges behind `ProjectStats.buildSources`, for a sentence, separated by
semicolons: a module whose source changed as "Demo.Basic in Demo/Basic.lean", one not known to
match the build with why, and a challenge that was not compared for that reason as its headline
says ("the challenge Main: a module the proof uses changed since the build (Demo.Basic in
Demo/Basic.lean)") unless its detail names one of those modules; at most `buildSourcesNamed`,
then how many more there are. -/
def buildSourcesItems (stats : ProjectStats) : String :=
  let causes := stats.sourceCauses
  let modules := causes.map fun c => if c.changed then c.place else s!"{c.place}, which {c.state}"
  let named (h : Headline) : Bool := causes.any fun c =>
    ((h.unavailableDetail.getD "").splitOn c.module.toString).length > 1
  let challenges := stats.sourceChallenges.filterMap fun h =>
    if named h then none else h.unavailable.map fun u =>
      let detail := (h.unavailableDetail.map (s!" ({·})")).getD ""
      s!"the challenge {h.name}: {(unavailableReason u).1}{detail}"
  let items := modules ++ challenges
  let shown := items.extract 0 buildSourcesNamed
  let more := items.size - shown.size
  "; ".intercalate shown.toList ++ (if more == 0 then "" else s!"; and {more} more")

/-- The replay band's first sentence: `Replay.Result.summary`, except after an acceptance beside
sources that are not known to be the text of the build the checkers accepted
(`ProjectStats.buildSources`). Then it says that the acceptance is the compiled build's, which
modules changed or are not known to match it, and that the project is to be built again. -/
def replaySummaryText (stats : ProjectStats) (r : Replay.Result) : String :=
  if r.outcome != .accepted then r.summary else
  match stats.buildSources with
  | .asBuilt => r.summary
  | .changed =>
    s!"Accepted for the compiled build, not for the sources shown: {r.acceptedText} The sources \
      changed since that build ({buildSourcesItems stats}); build it again after an edit."
  | .unknown =>
    s!"Accepted for the compiled build, which is not known to match the sources shown: \
      {r.acceptedText} The sources shown are not known to be the text that was compiled \
      ({buildSourcesItems stats}); build it again to compare them."

/-- The generator's last line about the replay (after "Kernel replay: ") when both checkers
accepted the build and the sources are not known to be its text (`ProjectStats.buildSources`);
nothing otherwise, the replay's own last line then standing. -/
def replayBuildSourcesLine? (stats : ProjectStats) : Option String := do
  let r ← stats.replay
  guard (r.outcome == .accepted)
  let accepted := s!"both checkers accepted the compiled build \
    ({Replay.counted r.constants "constant"})"
  match stats.buildSources with
  | .asBuilt => none
  | .changed => some s!"{accepted}, not the sources: they changed since that build \
      ({buildSourcesItems stats}); build it again after an edit"
  | .unknown => some s!"{accepted}; the sources are not known to match it \
      ({buildSourcesItems stats}); build it again to compare them"

/-- The sentence above the modules whose source is not known to be the text that was compiled. -/
def sourceChangedLeadText (modules : Nat) : String :=
  let these := if modules == 1 then "this module" else "these modules"
  let imports := if modules == 1 then "it imports" else "they import"
  s!"Not known to be what was built: the source of {these}, or of a project module {imports}, \
    changed since the build, or no build record says which \
    source was compiled. This site shows nothing as checked for their declarations: what the \
    compiled files report, and what a kernel replay checked, is about the compiled modules as \
    they were built, not the sources as they read now."

/-- The modules of the site whose source is not known to be the text that was compiled, each
with why, and the nodes that concern; nothing when there are none. -/
private def sourceChangedHtml (view : StatsPageView) : Output.Html :=
  let changes := view.stats.sourceChanged
  if changes.isEmpty && view.sourceChanged.isEmpty then .empty else
  el "div" "bp_stats_replay_source_changed" (.seq #[
    el "p" "bp_stats_replay_source_changed_lead" (txt (sourceChangedLeadText changes.size)),
    el "ul" "bp_stats_files" (.seq (changes.map fun c =>
      .element "li" #[("data-bp-module", c.module.toString)] (txt c.text))),
    if view.sourceChanged.isEmpty then .empty
    else el "details" "bp_stats_more bp_stats_replay_source_changed_nodes" (.seq #[
      .element "summary" #[] (txt s!"Nodes shown with no verdict \
        ({formatCount view.sourceChanged.size})"),
      el "ul" "bp_stats_files" (.seq (view.sourceChanged.map fun label =>
        .element "li" #[] (nodeLink view label)))])])

/-- The band on the kernel replay: its result, the checker with its version, the checker's
message when it rejected the build or could not run, the declarations checked and those left
out, the axioms found, and what a replay leaves trusted. -/
private def replayHtml (view : StatsPageView) : Output.Html :=
  let replay? := view.stats.replay
  -- an acceptance beside sources that are not known to be the build's text is the build's
  let sources := view.stats.buildSources
  let ofBuild := replay?.any (·.outcome == .accepted) && sources != .asBuilt
  let token := if ofBuild then "changed" else replayToken replay?
  let summary := (replay?.map (replaySummaryText view.stats)).getD noReplaySummary
  -- the checker's message; what kept a replay from a verdict is in the summary already
  let message : Output.Html :=
    match replay?.filter (·.outcome.isRejection) |>.bind (·.message) with
    | some m => el "pre" "bp_stats_replay_message" (txt m)
    | Option.none => .empty
  let listed (cls caption : String) (items : Array Output.Html) : Output.Html :=
    if items.isEmpty then .empty
    else el "details" s!"bp_stats_more {cls}" (.seq #[
      .element "summary" #[] (txt s!"{caption} ({formatCount items.size})"),
      el "ul" "bp_stats_files" (.seq (items.map fun item => .element "li" #[] item))])
  let byName (names : Array Name) := names.qsort (·.toString < ·.toString)
  let modules : Output.Html := match replay? with
    | some r => .seq #[
        if r.checkers.isEmpty then .empty
        else el "ul" "bp_stats_replay_checkers" (.seq (r.checkers.map fun c =>
          el "li" s!"bp_stats_replay_checker bp_stats_replay_checker_{c.name}"
            (txt (checkerRunText c)))),
        listed "bp_stats_replay_declarations"
          (if ofBuild then
            "Declarations checked in the compiled build, each with everything it depends on"
          else if r.outcome == .accepted then
            "Declarations checked, each with everything it depends on"
          else "Declarations to check")
          ((byName r.declarations).map fun d => code d.toString),
        listed "bp_stats_replay_not_covered"
          "Declarations of the site that the replay does not cover"
          (r.notCovered.map fun (d, why) => .seq #[code d.toString, txt s!" {why}"]),
        listed "bp_stats_replay_axioms"
          "Declarations not checked: each rests on an axiom outside Lean's standard three, as \
            the replay found by walking the terms"
          (r.axioms.map fun (d, axioms) => .seq #[code d.toString,
            txt s!": {", ".intercalate (axioms.toList.map (·.toString))}"])]
    | Option.none => .empty
  -- the sentence that the replay accepted the build is itself a positive statement; one about an
  -- older build than the sources is not, also inside a page in the accepted scope
  let scope := if token == "accepted" then s!" {StatusColors.replayAcceptedClass}"
    else if ofBuild then s!" {StatusColors.replayNoneClass}" else ""
  let attrs := #[("data-bp-replay", token)] ++
    (if ofBuild then #[("data-bp-replay-sources", sources.token)] else #[])
  let uncovered : Output.Html :=
    if view.notReplayed.isEmpty then .empty
    else el "details" "bp_stats_more bp_stats_replay_uncovered" (.seq #[
      .element "summary" #[] (txt s!"Nodes with Lean code that is not part of the replay \
        ({formatCount view.notReplayed.size})"),
      el "ul" "bp_stats_files" (.seq (view.notReplayed.map fun label =>
        .element "li" #[] (nodeLink view label)))])
  let resting : Output.Html :=
    if view.resting.isEmpty then .empty
    else el "details" "bp_stats_more bp_stats_replay_resting" (.seq #[
      .element "summary" #[] (txt s!"Nodes without sorry whose Lean code rests on an axiom outside \
        Lean's standard three ({formatCount view.resting.size})"),
      el "ul" "bp_stats_files" (.seq (view.resting.map fun label =>
        .element "li" #[] (nodeLink view label)))])
  band "bp_stats_replay" "Kernel replay" #[
    el "p" s!"bp_stats_lead bp_stats_replay_summary bp_stats_replay_{token}{scope}" (txt summary)
      attrs,
    sourceChangedHtml view,
    message,
    modules,
    uncovered,
    resting,
    el "p" "bp_stats_replay_trusted" (txt Replay.trustedText)]

/-! ## Author's claims -/

/-- The claims the headline does not already show: those about declarations that are not
judged theorems. Each is shown with its declaration and, when a node has it, the node. -/
private def claimsHtml (view : StatsPageView) : Output.Html :=
  match view.stats.claims with
  | Option.none => .empty
  | some claims =>
    let judged : Array Name := view.stats.challenges.flatMap (·.theorems.map (·.name))
    let rest := claims.claims.filter fun c => !judged.contains c.declaration
    let error : Output.Html := match claims.error with
      | some e => el "p" "bp_stats_claims_error" (txt s!"{claimsFile} could not be read: {e}")
      | Option.none => .empty
    if rest.isEmpty && claims.error.isNone then .empty else
    let items := rest.filterMap fun c => (claims.view? c.declaration).map fun v =>
      el "div" "bp_stats_claim_item" (.seq #[
        theoremNameHtml c.declaration,
        v.render view.page.meaningHref]) #[("data-bp-claim-declaration", c.declaration.toString)]
    band "bp_stats_claims" "Author's claims" (#[error] ++ items)

/-! ## Progress -/

private def progressBar (c : ProgressCounts) (site : Replay.SiteState) : Output.Html :=
  let buckets := (progressBuckets c site).filter (·.count > 0)
  let description := ", ".intercalate (buckets.toList.map fun b => s!"{formatCount b.count} {b.label}")
  el "div" "bp_stats_bar" (.seq <| buckets.map fun b =>
    el "span" s!"bp_stats_seg bp_stats_status_{b.token}" .empty
      #[("style", s!"flex-grow: {b.count}"), ("data-bp-status", b.token),
        ("title", s!"{b.label}: {formatCount b.count}")])
    #[("role", "img"), ("aria-label", s!"{countOf c.total "node"}: {description}")]

private def progressLegend (c : ProgressCounts) (site : Replay.SiteState) : Output.Html :=
  el "ul" "bp_stats_legend" (.seq <| (progressBuckets c site).map fun b =>
    el "li" (if b.count == 0 then "bp_stats_legend_item bp_stats_legend_zero" else "bp_stats_legend_item")
      (.seq #[el "span" s!"bp_stats_swatch bp_stats_status_{b.token}" .empty #[("aria-hidden", "true")],
        txt s!"{b.label} ", el "strong" "bp_stats_legend_count" (txt (formatCount b.count))])
      #[("data-bp-status", b.token)])

private def chapterTable (rows : Array StatsChapterRow) (site : Replay.SiteState) : Output.Html :=
  if rows.isEmpty then .empty else
  let body := rows.map fun row =>
    let total := row.progress.total
    let done := row.progress.formalizedWithAncestors + row.progress.formalized
    .element "tr" #[("data-bp-chapter", row.title)] (.seq #[
      el "td" "bp_stats_chapter_title" (.seq #[
        match row.number with
        | some n => el "span" "bp_stats_chapter_number" (txt n)
        | Option.none => .empty,
        link row.href (txt row.title)]),
      el "td" "bp_stats_num" (txt (formatCount total)),
      el "td" "bp_stats_chapter_bar" (progressBar row.progress site),
      el "td" "bp_stats_num" (txt s!"{formatCount done}/{formatCount total}")])
  el "table" "bp_stats_chapters" (.seq #[
    .element "thead" #[] (.element "tr" #[] (.seq #[
      .element "th" #[("scope", "col")] (txt "Chapter"),
      el "th" "bp_stats_num" (txt "Nodes") #[("scope", "col")],
      .element "th" #[("scope", "col")] (txt "Progress"),
      el "th" "bp_stats_num" (txt leanCompleteLabel) #[("scope", "col")]])),
    .element "tbody" #[] (.seq body)])

/-- `n of m theorems` (or definitions), for the progress lines. -/
private def ofKind (n : Nat) (k : KindProgress) (noun : String) : String :=
  s!"{formatCount n} of {countOf k.total noun}"

/-- The sentence that counts nodes with Lean code free of `sorry`, by kind group. A definition
is never said to be proved, and a kind group without nodes is left out. -/
def leanCompleteText (p : LeanProgress) : String :=
  let parts :=
    (if p.theorems.total == 0 then [] else
      [ofKind p.theorems.leanComplete p.theorems "theorem"]) ++
    (if p.definitions.total == 0 then [] else
      [ofKind p.definitions.leanComplete p.definitions "definition"])
  if parts.isEmpty then "No nodes."
  else s!"{leanCompleteLabel} (a Lean statement, and no sorry in a node's Lean code or in what \
    that code uses): {", ".intercalate parts}."

/-- The sentence that counts informal statements. It never calls one checked. -/
def informalText (p : LeanProgress) : String :=
  if p.total == 0 then ""
  else if p.informal == 0 then
    "Informal statements: none. Every node shows its Lean code alone."
  else
    s!"Informal statements: {formatCount p.informal} of {countOf p.total "node"} \
      {if p.informal == 1 then "has" else "have"} one. \
      No tool has checked any of them against the Lean statements."

private def progressHtml (view : StatsPageView) : Output.Html :=
  let c := view.stats.progress
  let p := view.stats.leanProgress
  let kinds := joinKinds p
  let lead := if kinds.isEmpty then countOf c.total "node" else s!"{countOf c.total "node"}: {kinds}"
  let informal := informalText p
  let queue : Output.Html := match view.workQueueHref with
    | some href => el "p" "bp_stats_links_line" (.seq #[
        .element "a" #[("href", href)] (txt s!"{workQueuePageTitle} ({formatCount view.workQueueSize})")])
    | Option.none => .empty
  -- what stands behind the counts, when it is not an accepted replay of every node
  let replayCounts : Output.Html :=
    if view.site.sentence.isEmpty then .empty
    else el "p" s!"bp_stats_progress_line bp_stats_replay_counts bp_stats_replay_counts_{view.site.token}"
      (txt view.site.sentence) #[("data-bp-progress", "replay")]
  band "bp_stats_progress" "How far along" #[
    el "p" "bp_stats_lead" (txt lead),
    el "p" "bp_stats_progress_line" (txt (leanCompleteText p)) #[("data-bp-progress", "lean")],
    if informal.isEmpty then .empty
    else el "p" "bp_stats_progress_line"
      (.seq #[txt informal, if p.informal == 0 then .empty else meaningLink view])
      #[("data-bp-progress", "informal")],
    replayCounts,
    progressBar c view.site,
    progressLegend c view.site,
    queue,
    chapterTable view.chapters view.site]
where
  joinKinds (p : LeanProgress) : String :=
    ", ".intercalate <|
      (if p.theorems.total == 0 then [] else [countOf p.theorems.total "theorem"]) ++
      (if p.definitions.total == 0 then [] else [countOf p.definitions.total "definition"])

/-! ## Size -/

private def tile (key value label : String) (detail : String) : Output.Html :=
  el "div" "bp_stats_tile" (.seq #[
    el "span" "bp_stats_tile_value" (txt value),
    el "span" "bp_stats_tile_label" (txt label),
    if detail.isEmpty then .empty else el "span" "bp_stats_tile_detail" (txt detail)])
    #[("data-bp-stat", key)]

private def joinCounts (items : List (Nat × String)) : String :=
  " · ".intercalate (items.filter (·.1 > 0) |>.map fun (n, noun) => countOf n noun)

private def sizeHtml (view : StatsPageView) : Output.Html :=
  let s := view.stats
  let d := s.declarations
  let lines := s.sources.lines
  band "bp_stats_size" "How big" #[el "div" "bp_stats_tiles" (.seq #[
    tile "files" (formatCount s.sources.files.size) "Lean files"
      (countOf s.modules.size "module" ++ " in the site's build"),
    tile "lines" (formatCount lines.total) "lines"
      (joinCounts [(lines.code, "code line"), (lines.comment, "comment line"), (lines.blank, "blank line")]),
    tile "declarations" (formatCount d.total) "declarations"
      (joinCounts [(d.theorems, "theorem"), (d.definitions, "definition"), (d.instances, "instance"),
        (d.structures, "structure"), (d.classes, "class"), (d.inductives, "inductive"),
        (d.axioms, "axiom"), (d.opaques, "opaque")]),
    tile "nodes" (formatCount s.graph.nodes) "Blueprint nodes"
      (joinCounts (s.graph.byKind.toList.map fun (k, n) => (n, k))),
    tile "chapters" (formatCount view.chapters.size) "chapters" "with Blueprint nodes",
    tile "edges" (formatCount s.graph.edges) "dependencies"
      (joinCounts [(s.graph.statementEdges, "statement use"), (s.graph.proofEdges, "proof use")])
  ])]

/-! ## Build -/

/-- How many of the listed files are shown before the rest are folded away. -/
private def shownFiles : Nat := 8

private def fileList (files : Array SourceFile) : Output.Html :=
  let item (f : SourceFile) : Output.Html := .element "li" #[] (code f.path)
  if files.size ≤ shownFiles then el "ul" "bp_stats_files" (.seq (files.map item))
  else .seq #[
    el "ul" "bp_stats_files" (.seq ((files.extract 0 shownFiles).map item)),
    el "details" "bp_stats_more" (.seq #[
      .element "summary" #[] (txt s!"and {formatCount (files.size - shownFiles)} more"),
      el "ul" "bp_stats_files" (.seq ((files.extract shownFiles files.size).map item))])]

private def sorryDeclarations (t : TrustLedger) : Nat :=
  (t.sorryDirect.map (·.declaration)).foldl (init := (#[] : Array Name))
    (fun acc n => if acc.contains n then acc else acc.push n) |>.size

/-- The sentence after a statement about the compiled modules when the source of some nodes is
not known to be what was compiled: the statement is not said of the text shown. -/
private def compiledOnlyNote (view : StatsPageView) : String :=
  let n := view.sourceChanged.size
  if n == 0 then "" else
    s!" This is said of the compiled modules: the Lean source of {countOf n "node"} changed \
      since the build or is not known to match it (see the kernel replay band)."

private def buildHtml (view : StatsPageView) : Output.Html :=
  let s := view.stats
  let files := s.sources.files
  let imported := (files.filter (·.status == .imported)).size
  let compiled := (files.filter (·.status == .compiled)).size
  let notBuilt := s.sources.notBuilt
  let compiledLine :=
    s!"{formatCount (imported + compiled)} of {countOf files.size "Lean file"} compiled: " ++
      s!"{formatCount imported} imported by the site" ++
      (if compiled > 0 then s!", {formatCount compiled} built by another target." else ".")
  let sorries := sorryDeclarations s.trust
  let sorryLine :=
    if sorries == 0 then "No Lean declaration of a node has a sorry of its own."
    else s!"{countOf sorries "Lean declaration"} of nodes with a sorry of \
      {if sorries == 1 then "its" else "their"} own."
  let sorryLine := sorryLine ++ compiledOnlyNote view
  let notBuiltPart : Output.Html :=
    if notBuilt.isEmpty then el "p" "bp_stats_build_line" (txt "Every Lean file on disk is in a build.")
      #[("data-bp-build", "not-built")]
    else .seq #[
      el "p" "bp_stats_build_line" (txt s!"{countOf notBuilt.size "Lean file"} on disk in no build:")
        #[("data-bp-build", "not-built")],
      fileList notBuilt]
  band "bp_stats_build" "Does it build" #[
    el "p" "bp_stats_build_line" (txt compiledLine) #[("data-bp-build", "compiled")],
    el "p" "bp_stats_build_line" (txt sorryLine) #[("data-bp-build", "sorry")],
    notBuiltPart]

/-! ## Trust -/

/-- How many node links a ledger row shows before it says how many more there are. -/
private def shownEntries : Nat := 12

private def distinctLabels (labels : Array Name) : Array Name :=
  labels.foldl (init := #[]) fun acc l => if acc.contains l then acc else acc.push l

private def trustRow (view : StatsPageView) (key label : String) (labels : Array Name) : Output.Html :=
  let labels := distinctLabels labels
  let shown := (labels.extract 0 shownEntries).map (nodeLink view)
  let more : Output.Html :=
    if labels.size > shownEntries then txt s!", and {formatCount (labels.size - shownEntries)} more"
    else .empty
  .element "tr" #[("class", if labels.isEmpty then "bp_stats_trust_clear" else "bp_stats_trust_open"),
      ("data-bp-trust", key), ("data-bp-count", toString labels.size)] (.seq #[
    .element "th" #[("scope", "row")] (txt label),
    el "td" "bp_stats_num" (txt (formatCount labels.size)),
    .element "td" #[] (.seq #[commaList shown, more])])

private def trustHtml (view : StatsPageView) : Output.Html :=
  let t := view.stats.trust
  let lead :=
    if t.isClear then "No node's Lean code uses sorry, an axiom outside Lean's standard three or " ++
      "the result of compiled code, as Lean reports the axioms of this build."
    else "Nodes whose Lean declarations rest on more than Lean's standard three axioms, as " ++
      "Lean reports the axioms of this build."
  let lead := lead ++ compiledOnlyNote view
  band "bp_stats_trust" "What the Lean code rests on" #[
    el "p" "bp_stats_lead" (txt lead),
    el "table" "bp_stats_ledger" (.seq #[
      .element "thead" #[] (.element "tr" #[] (.seq #[
        .element "th" #[("scope", "col")] (txt "Rests on"),
        el "th" "bp_stats_num" (txt "Nodes") #[("scope", "col")],
        .element "th" #[("scope", "col")] (txt "Where")])),
      .element "tbody" #[] (.seq #[
        trustRow view "sorry-direct" "a sorry of its own" (t.sorryDirect.map (·.label)),
        trustRow view "sorry-dependency" "sorry through a dependency"
          (t.sorryThroughDependency.map (·.label)),
        trustRow view "extra-axioms" "axioms beyond Lean's standard three" (t.extraAxioms.map (·.label)),
        trustRow view "compiler-trusted" "the result of compiled code (native_decide)"
          (t.compilerTrusted.map (·.label)),
        trustRow view "missing-declarations" "Lean names not found"
          (t.missingDeclarations.map (·.label)),
        trustRow view "unknown-references" "references to no node"
          (t.unknownReferences.foldl (init := #[]) fun acc r => acc ++ r.referencedBy)])])]

/-! ## What the marks mean -/

/-- The explanation of the marks: what each statement on a site reports, in the order a reader
meets them, ending with what no tool here checks. One short sentence each. -/
def meaningItems : Array (String × String) := #[
  ("Lean complete",
    "the node has a Lean statement, and its Lean declarations (the statement's and those attached \
      to the proof), and everything they use, contain no sorry. The generator reads \
      this from the compiled modules, which is not a check by a kernel. Code that rests on an \
      axiom beyond Lean's standard three gets the warning mark, with the axiom named."),
  ("Green",
    "a success colour is drawn only where a kernel replay accepted the Lean code concerned: on a \
      node whose declarations the replay checked with everything they depend on, finding no \
      axiom outside Lean's standard three under them, and on counts, bars and legends only when \
      that holds for every node with Lean code that has no sorry. Everywhere else the same \
      statuses are drawn in grey, and after a rejected replay nothing is green."),
  ("Kernel replay, and the check mark on a node",
    "a replay made while a site is generated exports the Lean declarations of its nodes and \
      every constant they depend on, in the project, in its dependencies and in Lean's own \
      library, and checks them again with con-leche and con-ron, two checkers that ship with the \
      Lean toolchain, each starting from its own built-in prelude; the Kernel replay section \
      above says whether one ran \
      for this site and how it ended. A node has the check mark only when its Lean code is \
      complete, rests on no axiom outside Lean's standard three, and the replay accepted it. \
      Otherwise its mark is the diamond when no verdict of a replay stands behind its code, the \
      warning mark when the code rests on such an axiom (whether or not the replay accepted \
      it), and ⊘ when the checker rejected the build. A file can keep Lean's kernel from seeing \
      a declaration, in a project or in something it depends on, and only a replay notices."),
  ("Axioms",
    "the axioms each declaration depends on, as Lean reports them for this build. propext, \
      Classical.choice and Quot.sound are Lean's standard three; a sorry, the result of compiled \
      code (native_decide) and any other axiom are named."),
  ("Lean statement proved, in the headline",
    "the solution states the same Lean terms as the Comparator challenge, without sorry and \
      without an axiom the challenge does not permit, and the kernel replay accepted the \
      solution's theorem with every constant it depends on. The comparison reads the compiled \
      modules of this build; lake comparator also rebuilds the project in a sandbox."),
  ("This build",
    "every report here is about the build the site was generated from, with the Lean version \
      and package revisions shown with the project's name. A port or an update is a different \
      build."),
  ("Not checked by any tool",
    "that a Lean statement says what an informal statement, a docstring or a manuscript says. \
      Informal text is shown with its source so that a reader can compare. An attestation \
      records that a named person says they compared them; it is not a check.")]

/-- The link a viewer that documents the marks itself may show beside the explanation: hidden
unless the viewer opts in with `<html data-lean-links>`, as the source links are. -/
def meaningViewerHref : String := "lean:help/marks"

private def meaningHtml : Output.Html :=
  el "section" "bp_stats_band bp_stats_meaning" (.seq #[
    el "h2" "bp_stats_band_title" (txt "What this page reports, and what it does not"),
    -- a link to an entry lands on its term, and the stylesheet marks the term and its explanation
    el "dl" "bp_stats_meaning_list" (.seq <| meaningItems.map fun item =>
      .seq #[.element "dt" #[("id", meaningEntryId item.1)] (txt item.1),
        .element "dd" #[] (txt item.2)]),
    el "p" "bp_stats_meaning_more" (.element "a" #[("href", meaningViewerHref)]
      (txt "More in the viewer's guide"))])
    #[("id", Informal.Meaning.anchor), ("data-bp-own-target", "")]

/-! ## The page -/

/-- The page body of a view. -/
def statsPageHtml (view : StatsPageView) : Output.Html :=
  let summary : Output.Html := match view.summaryHref with
    | some href => el "p" "bp_stats_summary_link" (.seq #[txt "Detailed breakdown: ",
        .element "a" #[("href", href)] (txt summaryPageTitle)])
    | Option.none => .empty
  el "div" s!"bp_project_stats {view.site.scopeClass}" (.seq #[
    identityHtml view,
    headlineHtml view,
    replayHtml view,
    claimsHtml view,
    progressHtml view,
    sizeHtml view,
    buildHtml view,
    trustHtml view,
    meaningHtml,
    summary])
    #[("data-bp-schema-version", toString view.stats.schemaVersion),
      ("data-bp-replay-state", view.site.token)]

/-! ## Reading the traversal -/

/-- The node's numbered title ("Lemma 4.2"), falling back to the graph's display label. -/
private def nodeTitle (state : TraverseState) (node : Graph.NodeData) : String :=
  match Informal.TraversalIndex.Nodes.display? state node.label with
  | some display => display.title
  | Option.none => node.displayLabel

/-- A section number as numbers: `"4.2"` gives `[4, 2]`. -/
def sectionNumberKey (number : String) : List Nat :=
  (number.splitOn ".").filterMap (·.trimAscii.copy.toNat?)

/-- Chapter rows in the order of their numbers, the unnumbered ones after them, each group in
the order it came in. -/
def sortChapterRows (rows : Array StatsChapterRow) : Array StatsChapterRow :=
  let lt (a b : StatsChapterRow) : Bool :=
    match a.number.map sectionNumberKey, b.number.map sectionNumberKey with
    | some x, some y => x < y
    | some _, Option.none => true
    | _, _ => false
  rows.insertionSort lt

/-- Gather what the page shows. -/
def StatsPageView.build (state : TraverseState) (stats : ProjectStats) (graph : Graph.GraphModel)
    (page : StatsPageData) : StatsPageView :=
  let graphNodes := graph.nodes.filter (!·.warnings.unknownRef) |>.map fun node =>
    { node with href := Informal.TraversalIndex.Nodes.href? state node.label <|> node.href }
  let nodes := graphNodes.map fun node =>
    ({ label := node.label, title := nodeTitle state node, href := node.href } : StatsNodeRef)
  let sections := siteSections state
  let chapters := (chapterProgress graphNodes).map fun c =>
    match chapterSection? sections c.chapter with
    | some s => { title := s.title, number := s.number, href := some s.link.relativeLink,
                  progress := c.progress }
    | Option.none => { title := c.chapter, progress := c.progress }
  let stats := stats.withChapters graphNodes
  let chapters := sortChapterRows chapters
  -- the replay of the statistics the page reports on
  let replays := Informal.ReplayView.Index.buildWith state stats.replay
  {
    stats, page, chapters, nodes
    site := replays.siteState
    notReplayed := replays.uncovered
    resting := replays.resting
    sourceChanged := replays.sourceChanged
    workQueueSize := (workQueue graph).size
    summaryHref := (pageSection? sections summaryPageTitle).map (·.link.relativeLink)
    workQueueHref := (pageSection? sections workQueuePageTitle).map (·.link.relativeLink)
    challengeHrefs := stats.challenges.filterMap fun h =>
      (challengePageSection? sections h.name).map fun s => (h.name, s.link.relativeLink)
  }

/-- The highlighted code of each challenge module of the site being generated, as the Comparator
pages show it (`registerChallengeCode`); the headline cards cut their statements from it. -/
initialize challengeCodeRef : IO.Ref (Array (Name × SubVerso.Highlighting.Highlighted)) ←
  IO.mkRef #[]

/-- Record the highlighted code of a challenge module, the text of its file exactly. -/
def registerChallengeCode (mod : Name) (code : SubVerso.Highlighting.Highlighted) : IO Unit :=
  challengeCodeRef.modify fun codes => (codes.filter (·.1 != mod)).push (mod, code)

/-- The license file's address in the project's repository at the commit the site is built from:
the project being the root the statistics were collected from (`Informal.Stats.projectRoot`,
which the option `verso.blueprint.projectRoot` may set apart from the working directory). -/
def licenseHref? (stats : ProjectStats) : IO (Option String) := do
  let some info := stats.identity.license | return Option.none
  let root ← Informal.Stats.projectRoot stats.layout.projectRoot
  Informal.RepoFile.projectFileHref? root info.file

/-- The view with what the page takes from outside the statistics: the license file's address
(`licenseHref?`), and each judged theorem's highlighted statement, with its hovers in the page's
hover table. A statement is cut from the challenge module's highlighted code
(`registerChallengeCode`) when that code has its text, and is otherwise that text with syntax
colours only. -/
def StatsPageView.resolveLinks {m : Type → Type} [Monad m] [MonadLiftT IO m] (view : StatsPageView) :
    HtmlT Manual m StatsPageView := do
  let licenseHref ← (licenseHref? view.stats : IO _)
  let codes ← (challengeCodeRef.get : IO _)
  let mut statementCode := #[]
  for h in view.stats.challenges do
    for t in h.theorems do
      if t.statement.isEmpty then continue
      let built := (codes.find? (·.1 == h.challengeModule)).bind fun (_, code) =>
        Informal.DeclarationSource.sliceByText? code t.statement
      let code := built.getD (Informal.CodeSite.Highlight.highlightPlain t.statement)
      let rendered ← Informal.ExternalCode.renderSourceWithPageHovers code "bp_stats_statement_source"
      statementCode := statementCode.push ((h.name, t.name), rendered)
  let evidenceBuild ← (IO.getEnv evidenceBuildVar : IO _)
  return { view with licenseHref, statementCode, evidenceBuild }

/-! ## The block and the page -/

def statsCss : String := include_str "stats.css"

def statsAssetBundle : BlueprintAssetBundle :=
  blueprintCssAssetBundle [statsCss]

private def statsToHtml :
    BlockToHtml Manual (ReaderT AllRemotes (ReaderT ExtensionImpls (BuildLogT IO))) :=
  fun _goI _goB _id json _blocks => do
    let some data ← Informal.ExtensionDecode.decode? (α := StatsPageData) json
        (fun err => s!"Malformed data in Block.projectStats.toHtml ({err})")
      | pure .empty
    let s ← HtmlT.state
    let stats ← match Informal.TraversalIndex.RenderOverviews.required (α := ProjectStats) s `stats with
      | .ok stats => pure (some stats)
      | .error message => Verso.reportError message; pure none
    let graph ← match Informal.TraversalIndex.RenderOverviews.required (α := Graph.GraphModel) s `graph with
      | .ok graph => pure (some graph)
      | .error message => Verso.reportError message; pure none
    let (some stats, some graph) := (stats, graph) | pure .empty
    let data := { data with meaningHref := data.meaningHref <|> meaningHref? s }
    pure (statsPageHtml (← (StatsPageView.build s stats graph data).resolveLinks))

block_extension Block.projectStats (data : StatsPageData) where
  data := toJson data
  traverse _id _data _contents := pure none
  toTeX :=
    some <| fun _goI _goB _id _data _blocks =>
      pure <| .text "The project statistics are available in the HTML output."
  toHtml := some statsToHtml
  extraCss := statsAssetBundle.css
  extraJs := statsAssetBundle.js

/-- The unnumbered "Project Stats" page. -/
def statsPart (data : StatsPageData) : Part Manual :=
  { title := #[.text statsPageTitle]
    titleString := statsPageTitle
    metadata := some { number := false }
    content := #[.other (Block.projectStats data) #[]]
    subParts := #[] }

private def isStatsBlock : Doc.Block Manual → Bool
  | .other block _ => block.name == ``Block.projectStats
  | _ => false

/-- Whether the document already has a stats page (`{blueprint_stats}`). -/
partial def hasStatsPage (part : Part Manual) : Bool :=
  part.content.any isStatsBlock || part.subParts.any hasStatsPage

/-- The document with every stats page block given `data`. -/
private partial def fillStatsBlocks (data : StatsPageData) (part : Part Manual) : Part Manual :=
  { part with
    content := part.content.map fun b =>
      if isStatsBlock b then .other (Block.projectStats data) #[] else b
    subParts := part.subParts.map (fillStatsBlocks data) }

/-- The document with the stats page added at the end of its table of contents. A document that
places the page itself (`{blueprint_stats}`) keeps it where it is, with `data` filled in. -/
def withStatsPage (text : Part Manual) (data : StatsPageData := {}) : Part Manual :=
  let data := { data with documentTitle := data.documentTitle <|> some text.titleString }
  if hasStatsPage text then fillStatsBlocks data text
  else { text with subParts := text.subParts.push (statsPart data) }

open Verso Doc Elab Syntax in
def mkStatsPart (stx : Syntax) (endPos : String.Pos.Raw) : PartElabM FinishedPart := do
  let expandedTitle := #[← ``(Verso.Doc.Inline.text "Project Stats")]
  let metadata : Option (TSyntax `term) := some (← `(term| { number := false }))
  let block ← serializedBlockTerm `Informal.Commands.Block.projectStats ({} : StatsPageData)
  pure <| FinishedPart.mk stx stx expandedTitle statsPageTitle metadata #[block] #[] endPos

open Verso Doc Elab Syntax PartElabM in
/-- `{blueprint_stats}` places the Project Stats page; without it, generators add the page at the
end of the document. -/
@[part_command Lean.Doc.Parser.Block.command]
public meta def blueprintStatsCmd : PartCommand
  | .command v => do
    unless v.name.getId == `blueprint_stats do Lean.Elab.throwUnsupportedSyntax
    unless v.args.isEmpty do Lean.Elab.throwUnsupportedSyntax
    let stx : Syntax := v.stx
    let endPos := stx.getTailPos?.get!
    closePartsUntil 1 endPos
    addPart (← mkStatsPart stx endPos)
  | _ => (Lean.Elab.throwUnsupportedSyntax : PartElabM Unit)

end Informal.Commands
