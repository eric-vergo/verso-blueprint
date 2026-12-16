/- 
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

import Lean
import VersoManual
import VersoBlueprint.Lib.ExtensionDecode
import VersoBlueprint.MathLint
import VersoBlueprint.Macros
import VersoBlueprint.TeX
import VersoBlueprint.StaticMath

register_option verso.blueprint.math.static : Bool := {
  defValue := true
  descr := "if true, typeset blueprint math with LeAnTeX when the site is built and write it as inline SVG; formulas LeAnTeX does not accept, and every formula when false, are rendered by KaTeX in the browser"
}

open Verso Doc Elab
open Verso.Genre Manual

namespace Informal.Math

open Lean Elab Syntax
open Lean.Doc.Parser

instance : Quote MathMode where
  quote
    | .inline => mkCApp ``Lean.Doc.MathMode.inline #[]
    | .display => mkCApp ``Lean.Doc.MathMode.display #[]

structure BpMathData where
  mode : MathMode
  source : String
  texPrelude : String := ""
  /-- Whether the formula is typeset when the site is built (`verso.blueprint.math.static`). -/
  static : Bool := true
deriving FromJson, ToJson, Repr, Quote

/-- Whether blueprint math is typeset when the site is built. -/
def staticEnabled (opts : Options) : Bool :=
  opts.get verso.blueprint.math.static.name verso.blueprint.math.static.defValue

/-- Whether a formula is written as inline SVG rather than left to the browser. -/
private def isStatic (data : BpMathData) : IO Bool :=
  if data.static then
    Informal.StaticMath.accepted (data.mode matches .display) data.source data.texPrelude
  else pure false

private def mathClasses (mode : MathMode) : String :=
  "bp_math " ++ match mode with
    | .inline => "inline"
    | .display => "display"

-- Without scripts, every display can receive keyboard focus. The page script removes
-- generated stops from displays that fit and leaves authored stops alone.
private def displayStop : MathMode → Array (String × String)
  | .inline => #[]
  | .display => #[("tabindex", "0"), ("data-bp-display-stop", "1")]

private def displayMathEnvironments : List String := [
  "align",
  "align*",
  "alignat",
  "alignat*",
  "equation",
  "equation*",
  "flalign",
  "flalign*",
  "gather",
  "gather*",
  "multline",
  "multline*"
]

private def isDisplayMathSource (source : String) : Bool :=
  let source := source.trimAscii.toString
  source.startsWith "\\[" ||
    displayMathEnvironments.any fun env =>
      source.startsWith ("\\begin{" ++ env ++ "}")

/-- Narrow the warning site from the whole formula down to the offending source slice when possible. -/
private def lintWarningRef? (code : Lean.Doc.VersoCode) (failure : Informal.MathLint.Failure) :
    Option Syntax := do
  let sourceSpan ← match failure.site with
    | .source source _katexInput => some source
    | _ => none
  let lines ← code.getVersoCodeLines.mapM fun line =>
    return ((← line.raw.getPos?), line.getVersoCodeLine)
  let (start, stop) ← Informal.MathLint.codeLinesRangeOfDecodedSpan? lines sourceSpan
  return Syntax.ofRange { start, stop }

/-- Run the KaTeX lint check during elaboration and log a warning immediately instead of waiting for final HTML render. -/
private def lintBpMathTerm [Monad m] [MonadLiftT IO m] [MonadOptions m]
    [MonadRef m] [MonadLog m] [AddMessageContext m]
    (ref : Lean.Doc.VersoCode) (mode : MathMode) (source texPrelude : String) : m Unit := do
  unless Informal.MathLint.enabled (← getOptions) do
    return
  let lintMode :=
    match mode with
    | .inline => Informal.MathLint.Mode.inline
    | .display => Informal.MathLint.Mode.display
  match ← liftM <| Informal.MathLint.lint? { mode := lintMode, source, texPrelude } with
  | some failure =>
    logWarningAt ((lintWarningRef? ref failure).getD ref) failure.toMessageData
  | none => pure ()

private def mathHtmlAssets (texPrelude : String) : HtmlAssets :=
  {
    extraCss := [include_str "../../static-web/math.css"]
    extraJs := [
      Informal.Macros.texPreludeTableJs texPrelude,
      Informal.Macros.blueprintMathJs
    ]
  }

inline_extension Inline.bpMath (data : BpMathData) where
  data := toJson data
  usePackages := Informal.TeX.standardMathUsePackages
  traverse _id data _contents := do
    let some d ← Informal.ExtensionDecode.decode? (α := BpMathData) data
        (fun _ => s!"Malformed blueprint math payload during traversal: {data}")
      | pure none
    -- The prelude table and the browser script go on every page, even when this formula is
    -- typeset at build time: a page can show other formulas later (previews, the graph's node
    -- views, code-site statements), and those that take the browser path need them.
    let assets := mathHtmlAssets d.texPrelude
    let assets ← if ← isStatic d then
        pure (assets.combine { extraCss := [Informal.StaticMath.css] })
      else pure assets
    modify fun st => st.modifyHtmlAssets fun a => a.combine assets
    pure none
  toTeX :=
    open Verso.Output.TeX in
    some <| fun _go _id data _contents => do
      let some { mode, source, .. } ← Informal.ExtensionDecode.decode? (α := BpMathData) data
          (fun _ => s!"Malformed blueprint math payload: {data}")
        | pure .empty
      pure <| match mode with
        | .inline => .raw s!"${source}$"
        | .display =>
            if isDisplayMathSource source then
              .raw s!"\n{source.trimAscii.toString}\n"
            else
              .raw s!"\\[{source}\\]"
  toHtml :=
    open Verso.Doc.Html in
    some <| fun _goI id data _contents => do
      let some d@{ mode, source, texPrelude, .. } ←
          Informal.ExtensionDecode.decode? (α := BpMathData) data
            (fun _ => s!"Malformed blueprint math payload: {data}")
        | pure .empty
      if d.static then
        let svg? ← Informal.StaticMath.render? (mode matches .display) source texPrelude
          s!"bpm{id}-"
        if let some svg := svg? then
          let attrs := #[("class", mathClasses mode ++ " bp_math_static"),
            ("data-bp-math-rendered", "1")]
          return .element "span" (attrs ++ displayStop mode) (.raw svg)
      let attrs :=
        if texPrelude.isEmpty then
          #[("class", mathClasses mode)]
        else
          #[("class", mathClasses mode), ("data-bp-tex-prelude-id", "default")]
      pure <| .element "code" (attrs ++ displayStop mode) (.text source)

/-- Build the serialized inline node shared by both the plain and linted elaboration paths. -/
private def mkBpMathInlineTermCore [Monad m] [MonadQuotation m]
    (mode : MathMode) (source texPrelude : String) (static : Bool) : m (TSyntax `term) := do
  let data : BpMathData := { mode, source, texPrelude, static }
  ``(
    Verso.Doc.Inline.other
      (Informal.Math.Inline.bpMath $(quote data))
      #[]
  )

/-- The math node of a formula outside the blueprint's own text (docstrings), which keeps the
browser path. -/
def mkBpMathInlineTerm [Monad m] [MonadEnv m] [MonadQuotation m]
    (mode : MathMode) (source : String) : m (TSyntax `term) := do
  let texPrelude ← Informal.Macros.getTexPrelude
  mkBpMathInlineTermCore mode source texPrelude false

/-- Same as `mkBpMathInlineTerm`, but emits an immediate warning before packaging the node. -/
def mkBpMathInlineTermLinted [Monad m] [MonadEnv m] [MonadQuotation m]
    [MonadLiftT IO m] [MonadOptions m] [MonadRef m] [MonadLog m] [AddMessageContext m]
    (ref : Lean.Doc.VersoCode) (mode : MathMode) (source : String) : m (TSyntax `term) := do
  let texPrelude ← Informal.Macros.getTexPrelude
  lintBpMathTerm ref mode source texPrelude
  mkBpMathInlineTermCore mode source texPrelude (staticEnabled (← getOptions))

/-- Blueprint math for a formula in the blueprint's own text. -/
meta def mathExpand : InlineExpander
  | .math v => mkBpMathInlineTermLinted v.code.content v.mode v.getVersoCode
  | _ => Lean.Elab.throwUnsupportedSyntax

@[inline_expander Lean.Doc.Parser.Inline.inline_math]
public meta def _root_.Informal.Math.inlineMathExpand : InlineExpander := mathExpand

@[inline_expander Lean.Doc.Parser.Inline.display_math]
public meta def _root_.Informal.Math.displayMathExpand : InlineExpander := mathExpand

end Informal.Math
