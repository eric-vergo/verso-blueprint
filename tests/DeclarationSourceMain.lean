/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
-/

import VersoBlueprint.Informal.ExternalCode

open Lean Informal DeclarationSource

/-- Exercise a fresh request and repeated requests in one process with real facet output. -/
def main (args : List String) : IO Unit := do
  let [dir, mode] := args | throw <| IO.userError "expected fixture and publication flag"
  let root := System.FilePath.mk dir
  let output := highlightedJsonPath root `Fixture
  IO.FS.createDirAll output.parent.get!
  let decl := { Data.ExternalRef.ofName `Example.α with
    provenance := .inWorkspace `Fixture "Fixture.lean"
    range? := some ⟨⟨2, 0⟩, 0, ⟨2, 11⟩, 11⟩ }
  let instanceEnd := "instance : Inhabited Box := ⟨⟨0⟩⟩".length
  let inst := { decl with canonical := `Example.instInhabitedBox
                          range? := some ⟨⟨5, 0⟩, 0, ⟨5, instanceEnd⟩, instanceEnd⟩ }
  let ctor := { decl with canonical := `Example.Box.mk
                          range? := some ⟨⟨3, 0⟩, 0, ⟨4, 11⟩, 11⟩ }
  let request := fun (value : String) (status : String) => do
    let text ← IO.FS.readFile (root / s!"{value}.source")
    IO.FS.writeFile (root / "Fixture.lean") text
    IO.FS.writeFile (root / "result") status
    beginBuild #[{ module := `Fixture, file := "Fixture.lean",
                   hash := some (Stats.lakeTextHash text) }] #[decl, inst, ctor]
    prepare root #[`Fixture, `Fixture] (fun _ => pure ())
  let expect := fun (value : String) => do
    let some src ← find? decl | throw <| IO.userError "no source after successful highlighting"
    unless src.code.toString.trimAscii == s!"def α := {value}".toSlice do
      throw <| IO.userError "wrong source after successful highlighting"
  let reject := fun (ref : Data.ExternalRef) (reason : String) => do
    let result ← try
      let (source?, why?) ← lookup ref
      pure (false, source?.isNone, why?.getD "")
    catch e => pure (true, true, toString e)
    unless result.1 == (mode == "1") && result.2.1 && result.2.2.contains reason do
      throw <| IO.userError s!"expected {reason} in mode {mode}, got {result}"
  let first ← IO.FS.readFile (root / "42.json")
  IO.FS.writeFile output first
  request "42" "1"
  reject decl "Lake"
  request "42" "0"
  expect "42"
  let some instanceSource ← find? inst | throw <| IO.userError "missing instance"
  let some constructorSource ← find? ctor | throw <| IO.userError "missing constructor"
  unless instanceSource.code.toString.contains "instance : Inhabited" &&
      constructorSource.code.toString.contains "structure Box" do
    throw <| IO.userError "wrong positional or enclosing command"
  reject { inst with canonical := `Example.other } "identify"
  reject { decl with range? := inst.range? } "range"
  reject { decl with present := false } "identified"
  reject { decl with provenance := .unknown } "identified"
  reject { decl with canonical := `Example.other } "identify"
  reject { decl with range? := none } "range"
  reject { decl with provenance := .inWorkspace `Fixture "Other.lean" } "path"
  request "42" "1"
  reject decl "Lake"
  request "73" "0"
  reject decl "highlighted text"
  let mod ← IO.ofExcept <| Json.parse first >>= SubVerso.Module.Module.fromJson?
  let broken := { mod with items := mod.items.map fun (item : SubVerso.Module.ModuleItem) =>
    { item with code := .seq #[.point .error (.text "failed"), item.code] } }
  IO.FS.writeFile output (toJson broken).compress
  request "42" "0"
  reject decl "errors"
  let wrong := { mod with items := mod.items.map fun (item : SubVerso.Module.ModuleItem) =>
    { item with defines := #[`Other] } }
  IO.FS.writeFile output (toJson wrong).compress
  request "42" "0"
  reject decl "tokens"
  IO.FS.writeFile output "{"
  request "73" "0"
  reject decl "JSON"
  IO.FS.removeFile output
  request "73" "0"
  reject decl "read"
  IO.FS.writeFile output (← IO.FS.readFile (root / "73.json"))
  request "73" "0"
  expect "73"
  IO.FS.writeFile (root / "Fixture.lean") (← IO.FS.readFile (root / "42.source"))
  prepare root #[`Fixture] (fun _ => pure ())
  reject decl "recorded"
  beginBuild #[] #[decl]
  prepare root #[`Fixture] (fun _ => pure ())
  reject decl "no source record"
  -- Compiled excerpts and ordinary signature views do not request SubVerso cards.
  let cached := fun () => ExternalCode.renderDeclarationSourcePartsWithCacheHovers #[decl] {}
  requestCards false
  let (rows, _) ← cached ()
  if rows.isEmpty then throw <| IO.userError "missing signature row"
  requestCards true
  let failed ← try
    discard <| cached ()
    pure false
  catch e => pure (toString e |>.contains "no source record")
  unless failed == (mode == "1") do throw <| IO.userError "wrong source card requirement"
  let dependency := { decl with provenance := .outWorkspace `Fixture }
  let (source?, why?) ← lookup dependency
  unless source?.isNone && why?.isNone do throw <| IO.userError "expected a dependency signature"
