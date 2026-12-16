/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
-/

import VersoBlueprint.Commands.Comparator
import VersoBlueprint.Stats.Comparator

/-! Publication evidence for the compiled comparisons shown on a multi-page site. -/

namespace Informal.ReplayEvidence

open Lean System Informal.Stats Informal.Commands

/-- The receipt is outside the preview data and has its own schema. -/
def filename := "replay-evidence.json"

/-- Invalidate a previous publication before entering a build. -/
def clear (dir : FilePath) : IO Unit := do
  let file := dir / filename
  if ← file.pathExists then IO.FS.removeFile file

private def requireEvidence (ok : Bool) (reason : String) : IO Unit := do
  unless ok do throw <| IO.userError s!"Replay evidence: {reason}"

/-- A build identifier is public, fresh and supplied by the publication job. -/
def validateBuild (build : String) : IO Unit :=
  requireEvidence (build.length >= 32 && build.length <= 64 &&
    build.toList.all fun c => c.isDigit || "abcdef".contains c)
    s!"{evidenceBuildVar} must contain 32 to 64 lowercase hexadecimal digits"

private def checkerData (accepted : AcceptedReplay) : IO (Array Json) := do
  let r := accepted.result
  requireEvidence (r.outcome == .accepted && !r.reproducible &&
    r.records > 0 && r.constants > 0 && accepted.key.bytes > 0 &&
    r.checkers.map (·.name) == Replay.checkerNames) "no complete replay"
  let mut seen := #[]
  let mut runs := #[]
  for c in r.checkers do
    let some sha := c.sha256 | throw <| IO.userError s!"Missing digest for {c.name}"
    requireEvidence (sha.length == 64 && !seen.contains sha && c.answer == .accepted &&
      c.version == r.version && r.version.any (!·.isEmpty) &&
      (if r.recorded then c.declarations.isNone else c.declarations.any (· >= r.records)))
      s!"missing distinct acceptance by {c.name}"
    seen := seen.push sha
    runs := runs.push <| Json.mkObj [
      ("name", toJson c.name), ("version", toJson c.version),
      ("sha256", toJson sha), ("answer", toJson c.answer),
      ("declarations", toJson c.declarations), ("exportKey", toJson accepted.key.hash)]
  return runs

private def page (root : FilePath) (path : String) : IO (Json × String) := do
  let file := root / (path ++ "index.html")
  requireEvidence ((← IO.FS.realPath file) == (← IO.FS.realPath root) / (path ++ "index.html"))
    s!"unexpected location for {path}"
  let bytes ← IO.FS.readBinFile file
  let some html := String.fromUTF8? bytes | throw <| IO.userError s!"Invalid page {path}"
  return (Json.mkObj [("path", toJson path), ("sha256", toJson (Sha256.hex bytes))], html)

/-- Read the same traversal as the renderers. Only the public theorem pages are hashed.
The verdict and the scope come from the accepted replay and the final comparison records. -/
def collect (root : FilePath) (stats : ProjectStats) (sections : Array SiteSection) (build : String)
    (accepted : AcceptedReplay) (files : Array ChallengePageData) : IO Json := do
  validateBuild build
  let r := accepted.result
  let some rendered := stats.replay | throw <| IO.userError "Missing rendered replay"
  let expected := if rendered.reproducible then r.forReproducible else r
  requireEvidence (rendered == expected && stats.challenges == accepted.challenges &&
    stats.buildSources == .asBuilt && !stats.challenges.isEmpty &&
    files.size == stats.challenges.size && accepted.inputs.size == files.size)
    "missing or stale comparison"
  let checkers ← checkerData accepted
  let statsPath := statsPageFolder ++ "/"
  requireEvidence ((pageSection? sections statsPageTitle).any (·.link.path == #[statsPageFolder]))
    "missing Project Stats"
  let (summary, summaryText) ← page root statsPath
  let indexPath := comparatorPageFolder ++ "/"
  let (index, indexText) ← page root indexPath
  let mut pages := #[summary, index]
  let mut comparisons := #[]
  let mut seen := #[]
  for h in stats.challenges do
    requireEvidence (ComparatorLayout.isChallengeName h.name &&
      h.challengeModule == ComparatorLayout.challengeModuleOf h.name &&
      h.solutionModule == ComparatorLayout.solutionModuleOf h.name &&
      h.unavailable.isNone && !h.theorems.isEmpty && h.unjudged.isEmpty &&
      !seen.contains h.name) s!"missing or duplicate challenge {h.name}"
    seen := seen.push h.name
    let some data := files.find? (·.name == h.name)
      | throw <| IO.userError s!"Missing files for {h.name}"
    requireEvidence (data.challengeModule == h.challengeModule &&
      data.solutionModule == h.solutionModule &&
      #[data.challenge, data.solution, data.config].all (·.missing.isNone))
      s!"incomplete files for {h.name}"
    let some sectionFound := challengePageSection? sections h.name
      | throw <| IO.userError s!"Missing page for {h.name}"
    let target := s!"{comparatorPageFolder}/{h.name}/"
    requireEvidence (sectionFound.link.path == #[comparatorPageFolder, h.name] &&
      (sectionFound.link.relativeLink.splitOn "#").head! == target)
      s!"wrong page for {h.name}"
    let (entry, html) ← page root target
    pages := pages.push entry
    let href := target ++ "#" ++ challengeFileId
    let some input := accepted.inputs.find? (·.name == h.name)
      | throw <| IO.userError s!"Missing replay inputs for {h.name}"
    let folder := ComparatorLayout.folderOf h.name
    for (file, id, basename, sha) in
        [(data.challenge, challengeFileId, ComparatorLayout.challengeFileName, input.challenge),
         (data.solution, solutionFileId, ComparatorLayout.solutionFileName, input.solution),
         (data.config, "comparator-config", comparatorConfigFile, input.config)] do
      let marker := s!"id=\"{id}\" data-bp-source-sha256=\"{sha}\""
      requireEvidence (file.path == s!"{folder}/{basename}" &&
        Sha256.hexOfString file.text == sha && (html.splitOn marker).length == 2)
        s!"missing or changed comparison input {file.path}"
    for t in h.theorems do
      let standing := headlineStanding stats.replay h t
      let verdict := (headlineVerdict t standing stats.replay).1
      requireEvidence (verdict == "proved" && t.solution == .same && t.conditionsMet &&
        t.sorryFree == some true && t.axiomsPermitted == some true &&
        t.axiomsNotAllowed.isEmpty && r.covers t.name)
        s!"no accepted comparison for {h.name}, {t.name}"
      -- The renderer supplies the binding. Verify it survived final output on each page.
      for (isSummary, text) in [(true, summaryText), (false, indexText), (false, html)] do
        let link := comparisonLink (some build) isSummary h t verdict href
        let marker := (link.render.splitOn ">").head! ++ ">"
        let id := comparisonAnchor isSummary h t
        requireEvidence (text.contains marker && (text.splitOn s!"id=\"{id}\"").length == 2)
          s!"missing or duplicate rendered comparison for {h.name}, {t.name}"
      comparisons := comparisons.push <| Json.mkObj [
        ("challenge", toJson h.name), ("challengeModule", toJson h.challengeModule),
        ("solutionModule", toJson h.solutionModule), ("theorem", toJson t.name),
        ("solution", toJson t.solution), ("verdict", toJson verdict),
        ("conditionsMet", toJson t.conditionsMet), ("sorryFree", toJson t.sorryFree),
        ("permittedAxioms", toJson h.permittedAxioms), ("axioms", toJson t.axioms),
        ("axiomsPermitted", toJson t.axiomsPermitted),
        ("axiomsNotAllowed", toJson t.axiomsNotAllowed),
        ("headline", toJson (statsPath ++ "#" ++ comparisonAnchor true h t)), ("href", toJson href),
        ("index", toJson (indexPath ++ "#" ++ comparisonAnchor false h t)),
        ("target", toJson (target ++ "#" ++ comparisonAnchor false h t))]
  return Json.mkObj [
    ("schema", toJson 1), ("build", toJson build), ("sources", toJson stats.buildSources.token),
    ("outcome", toJson r.outcome), ("recorded", toJson r.recorded),
    ("reproducible", toJson rendered.reproducible), ("declarations", toJson r.declarations),
    ("records", toJson r.records), ("constants", toJson r.constants),
    ("exportBytes", toJson accepted.key.bytes), ("exportKey", toJson accepted.key.hash),
    ("inputs", toJson accepted.inputs), ("checkers", toJson checkers),
    ("comparisons", toJson comparisons), ("pages", toJson pages)]

/-- Commit the completed evidence in one rename and report its digest outside the site. -/
def publish (root : FilePath) (evidence : Json) : IO Unit := do
  let file := root / filename
  let tmp := file.addExtension s!"tmp{← IO.monoNanosNow}"
  let bytes := evidence.compress.toUTF8
  try
    IO.FS.writeBinFile tmp bytes
    IO.FS.rename tmp file
    IO.eprintln s!"Replay evidence SHA-256: {Sha256.hex bytes}"
  finally
    if ← tmp.pathExists then IO.FS.removeFile tmp

end Informal.ReplayEvidence
