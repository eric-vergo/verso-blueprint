/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

import Lean
import Verso
import VersoManual
import VersoBlueprint.DeclarationSource
import VersoBlueprint.DirectiveArgParsing
import VersoBlueprint.ExternalRefSnapshot
import VersoBlueprint.Informal.Block.Common
import VersoBlueprint.Informal.LeanCodeLink
import VersoBlueprint.LeanNameParsing
import VersoBlueprint.LeanSourceAnchor

/-!
Parsing and rendering support for external Lean declarations attached to an
informal block.

Directive authors write names with `(lean := "...")`. This module turns those
names into stable external references during elaboration, then renders the
shared external-code panel and hover-preview rows during HTML generation.
-/

namespace Informal

/--
If enabled, unresolved or ambiguous external Lean names in `(lean := "...")` are treated as
errors instead of warnings.
-/
register_option verso.blueprint.externalCode.strictResolve : Bool := {
  defValue := false
  descr := "Treat unresolved or ambiguous `(lean := ...)` external references as errors"
}

namespace ExternalCode

open Verso Doc Elab
open Lean Elab

/--
Parse and normalize `(lean := "a,b,c")` directive values into canonical external refs.

Returns `(refs, invalidEntries)` where invalid entries keep the original token plus parse error.
-/
def parseExternalCodeList (lean : Option String) :
    Array Data.ExternalRef × Array String :=
  match lean with
  | none => (#[], #[])
  | some s =>
    (DirectiveArgParsing.splitCommaSeparatedList s).foldl (init := (#[], #[])) fun (acc, invalid) ref =>
      match LeanNameParsing.parseE ref with
      | .ok name =>
        let extRef := Data.ExternalRef.ofName name .directiveLean
        (acc.push extRef, invalid)
      | .error err =>
        (acc, invalid.push s!"{ref} ({err})")

private def parsedExternalRef (ref : Data.ExternalRef) : Data.ExternalRef :=
  { ref with canonical := ref.written.eraseMacroScopes }

private def resolvedExternalRef (ref : Data.ExternalRef) (resolved : Name) : Data.ExternalRef :=
  { ref with canonical := resolved.eraseMacroScopes }

section
variable {m : Type → Type} [Monad m]

private def resolveExternalNameCandidates [MonadResolveName m] [MonadOptions m] [MonadEnv m]
    [MonadLog m] [AddMessageContext m]
    (name : Name) : m (Array Name) := do
  let resolved ← Lean.resolveGlobalName name (enableLog := false)
  return resolved.foldl (init := #[]) fun acc (candidate, fieldList) =>
    if fieldList.isEmpty && !acc.contains candidate then
      acc.push candidate
    else
      acc

private def pushExternalRefUnique [MonadError m]
    (label : Name) (labelSyntax : Syntax)
    (acc : Array Data.ExternalRef) (ref : Data.ExternalRef) : m (Array Data.ExternalRef) := do
  match acc.find? (fun entry => entry.canonical == ref.canonical) with
  | some prev =>
    throwErrorAt labelSyntax
      m!"Label {label} has duplicate external Lean reference '{ref.written}' (canonical '{ref.canonical}'); previously declared as '{prev.written}'"
  | none =>
    return acc.push ref

/--
Resolve parsed external refs in the current namespace/open scope.

Resolution keeps provenance snapshots and rejects duplicate canonical names as errors.
When strict mode is disabled, unresolved/ambiguous names are kept as parsed and reported as warnings.
-/
def resolveExternalCodeList [MonadResolveName m] [MonadOptions m] [MonadLiftT CoreM m] [MonadEnv m]
    [MonadLog m] [AddMessageContext m] [MonadError m]
    (label : Name) (labelSyntax : Syntax) (expectedKind : Data.NodeKind)
    (refs : Array Data.ExternalRef) : m (Array Data.ExternalRef) := do
  let strictResolve :=
    (← getOptions).get
      verso.blueprint.externalCode.strictResolve.name
      verso.blueprint.externalCode.strictResolve.defValue
  let resolvedRefs ← refs.foldlM (init := #[]) fun acc ref => do
    let ref := { ref with kind := expectedKind }
    let candidates ← resolveExternalNameCandidates ref.written
    match candidates.toList with
    | [] =>
      let msg := m!"Label {label}: external Lean name '{ref.written}' could not be resolved in current namespace/open declarations"
      if strictResolve then
        throwErrorAt labelSyntax msg
      else
        logWarningAt labelSyntax m!"{msg}; keeping parsed name"
        let ref := parsedExternalRef ref
        pushExternalRefUnique label labelSyntax acc ref
    | [resolved] =>
      let ref := resolvedExternalRef ref resolved
      pushExternalRefUnique label labelSyntax acc ref
    | many =>
      let msg := m!"Label {label}: external Lean name '{ref.written}' is ambiguous ({String.intercalate ", " (many.map toString)})"
      if strictResolve then
        throwErrorAt labelSyntax msg
      else
        logWarningAt labelSyntax m!"{msg}; keeping parsed name"
        let ref := parsedExternalRef ref
        pushExternalRefUnique label labelSyntax acc ref
  liftM <| externalRefSnapshotsAtCurrentDir (← getOptions) resolvedRefs

end

private structure LinkedExternalDecl where
  decl : Data.ExternalRef
  href : Option String := none
  anchorAttrs : Array (String × String) := #[]

/--
Resolve the row link for an external reference.

For present declarations we prefer the canonical Lean name, but fall back to the
written name so older data and unresolved names still produce the best available
link. Missing declarations only have the written name to try.
-/
private def externalRefHref?
    (getDeclHref : Name → Option String) (decl : Data.ExternalRef) : Option String :=
  if decl.present then
    match getDeclHref decl.canonical with
    | some href => some href
    | none => getDeclHref decl.written
  else
    getDeclHref decl.written

/-- Build the small render model used by both preview and panel rows. -/
private def linkedExternalDecl
    (getDeclHref : Name → Option String)
    (getDeclAnchorAttrs : Data.ExternalRef → Array (String × String))
    (decl : Data.ExternalRef) : LinkedExternalDecl :=
  {
    decl
    href := externalRefHref? getDeclHref decl
    anchorAttrs := getDeclAnchorAttrs decl ++ LeanSourceAnchor.declAttrs decl
  }

/--
Status-derived rendering data for one linked external declaration.

The panel badge and rendered footer intentionally share one view so status
wording and CSS classification cannot drift between compact and expanded rows.
-/
private structure ExternalDeclStatusView where
  className : String
  panelText : String

private def externalDeclStatusView (item : LinkedExternalDecl) : ExternalDeclStatusView :=
  let statusView := item.decl.provedStatus.presentation (present := item.decl.present)
  let (className, panelText) :=
    if item.decl.present && (externalRenderFailure? item.decl).isSome then
      ("bp_external_decl_error", "render failed")
    else
      (statusView.externalDeclClass, statusView.externalPanelText)
  { className, panelText }

private def externalDeclNode (item : LinkedExternalDecl) : Output.Html :=
  open Verso.Output.Html in
  let declTxt := html%{<code>{.text s!"{item.decl.written}"}</code>}
  if let some href := item.href then
    Informal.LeanCodeLink.renderResolved
      item.decl.canonical declTxt "" (some href)
      (previewTitle := s!"{item.decl.canonical}")
  else
    declTxt

private def externalDeclSourceRef? (item : LinkedExternalDecl) : Option Output.Html :=
  open Verso.Output.Html in
  if !item.decl.present then
    none
  else
    item.decl.sourceHref?.map fun href =>
      html%{<a class="bp_code_link" href={href}>open source</a>}

private structure ExternalDeclRowData where
  liAttrs : Array (String × String) := #[]
  head : Output.Html := .empty
  body : Output.Html := .empty
  footer : Output.Html := .empty

private def externalDeclHead (item : LinkedExternalDecl) (status : ExternalDeclStatusView) : Output.Html :=
  open Verso.Output.Html in
  html%{
    <div class="bp_external_decl_head">
      {externalDeclNode item}
      <span class={status.className}>{.text status.panelText}</span>
    </div>
  }

private def externalDeclRenderedMeta
    (item : LinkedExternalDecl) (status : ExternalDeclStatusView) : Output.Html :=
  open Verso.Output.Html in
  let metaText := status.panelText
  let statusBadge : Output.Html :=
    if !metaText.isEmpty then
      html%{
        <span
            class={s!"bp_external_status_badge bp_external_decl_footer_status {status.className}"}>
          {.text metaText}
        </span>
      }
    else
      .empty
  let sourceRef? := externalDeclSourceRef? item
  html%{
    <div class="bp_external_decl_meta bp_external_decl_rendered_meta">
      {statusBadge}
      {if let some sourceRef := sourceRef? then
        html%{<span class="bp_external_decl_rendered_source">{sourceRef}</span>}
       else .empty}
    </div>
  }

/--
All external declaration body strategies share the same success wrapper and
render-failure presentation. They differ only in how successful rendered HTML
is adapted to its destination hover table.
-/
private def externalDeclRenderedWith [Monad m]
    (renderHtml : ExternalDeclRenderedHtml → m String)
    (item : LinkedExternalDecl) : m Output.Html := do
  match item.decl.render with
  | .ok renderedHtml =>
    let renderedHtml ← renderHtml renderedHtml
    pure <| .element "div" #[("class", "bp_external_decl_rendered")] (.raw renderedHtml)
  | .error err =>
    pure <| .element "pre"
      #[("class", "bp_external_decl_stmt bp_external_decl_render_error")]
      (.text s!"Render failed: {err.message}")

private def externalDeclRendered (item : LinkedExternalDecl) : Output.Html :=
  Id.run <| externalDeclRenderedWith (fun renderedHtml => pure renderedHtml.selfContained) item

private def registerPageHoverPayload [Monad m]
    (payload : ExternalDeclHoverPayload) :
    Verso.Doc.Html.HtmlT Verso.Genre.Manual m Nat :=
  modifyGet fun st =>
    let (id, dedup) := st.dedup.insert (.raw payload.html)
    (id, { st with dedup })

private def renderedHtmlWithHoverTable [Monad m]
    (registerHoverPayload : ExternalDeclHoverPayload → m Nat)
    (renderedHtml : ExternalDeclRenderedHtml) : m String := do
  -- This is the local version of the future upstream Verso helper described in
  -- doc/ROADMAP.md: register portable fragment hovers, then remap local ids.
  let rewrites ← renderedHtml.hoverPayloads.mapM fun payload => do
    let hoverId ← registerHoverPayload payload
    pure {
      localId := payload.localId
      attrReplacement := s!"data-verso-hover=\"{hoverId}\""
      inlineReplacement := ""
    }
  pure <| renderedHtml.rewriteHovers rewrites

/--
Convert compact external declaration HTML into normal page HTML.

Each snippet-local hover payload is inserted into the real Verso page hover
table. Identical payloads therefore share a page hover id, while preview-only
HTML can still remain self-contained through `externalDeclRendered`.

The template rewrite is deliberately only an id-scope translation:
`data-bp-external-hover-local` means "this id is valid only for the external
declaration snapshot", and `data-verso-hover` means "this id is valid in the
current page's Verso hover table". The payload body is registered through
Verso's normal dedup table before the page id is emitted.
-/
private def renderedHtmlWithPageHovers [Monad m]
    (renderedHtml : ExternalDeclRenderedHtml) :
    Verso.Doc.Html.HtmlT Verso.Genre.Manual m String := do
  renderedHtmlWithHoverTable registerPageHoverPayload renderedHtml

private def externalDeclRenderedWithPageHovers [Monad m]
    (item : LinkedExternalDecl) :
    Verso.Doc.Html.HtmlT Verso.Genre.Manual m Output.Html :=
  externalDeclRenderedWith renderedHtmlWithPageHovers item

private def missingExternalDeclBody : Output.Html :=
  open Verso.Output.Html in
  html%{
    <pre class="bp_external_decl_stmt bp_code_hover_none">
      {.text s!"declaration not found \
        ({Data.ExternalDeclLookupError.message .notPresentAtRegistration})"}
    </pre>
  }

private def externalDeclRowDataWith [Monad m]
    (renderBody : LinkedExternalDecl → m Output.Html)
    (item : LinkedExternalDecl) : m ExternalDeclRowData := do
  let status := externalDeclStatusView item
  if !item.decl.present then
    pure {
      liAttrs := #[("class", "bp_external_decl_item")] ++
        item.anchorAttrs
      head := externalDeclHead item status
      body := missingExternalDeclBody
    }
  else
    let body ← renderBody item
    if (externalRenderFailure? item.decl).isSome then
      pure {
        liAttrs := #[("class", "bp_external_decl_item")] ++
          item.anchorAttrs
        head := externalDeclHead item status
        body
        footer := externalDeclRenderedMeta item status
      }
    else
      pure {
        liAttrs := #[("class", "bp_external_decl_item bp_external_decl_item_rendered")] ++ item.anchorAttrs
        body
      }

private def renderExternalDeclRow (row : ExternalDeclRowData) : Output.Html :=
  open Verso.Output.Html in
  html%{
    <li {...row.liAttrs}>
      {row.head}
      {row.body}
      {row.footer}
    </li>
  }

/--
Render external declaration rows while leaving the declaration body strategy
abstract.

Isolated preview rendering passes the self-contained body renderer. Normal page
rendering and generated-cache rendering pass hover-table body renderers, but all
paths share the row status, anchors, and footer layout.
-/
private def renderExternalDeclRowsWith [Monad m]
    (renderBody : LinkedExternalDecl → m Output.Html)
    (linkedDecls : Array LinkedExternalDecl) : m (Array Output.Html) :=
  linkedDecls.mapM fun item => do
    let rowData ← externalDeclRowDataWith renderBody item
    pure <| renderExternalDeclRow rowData

private def renderExternalDeclRows (linkedDecls : Array LinkedExternalDecl) : Array Output.Html :=
  Id.run <| renderExternalDeclRowsWith (fun item => pure <| externalDeclRendered item) linkedDecls

private def renderExternalDeclList (rows : Array Output.Html) : Output.Html :=
  open Verso.Output.Html in
  html%{<ul class="bp_code_hover_list bp_external_decl_list">{.seq rows}</ul>}

private abbrev ExternalDeclCacheHoverRender :=
  StateM (Verso.Code.Hover.State Output.Html)

private def registerCacheHoverPayload (payload : ExternalDeclHoverPayload) :
    ExternalDeclCacheHoverRender Nat :=
  modifyGet fun st =>
    let (id, dedup) := st.dedup.insert (.raw payload.html)
    (id, { st with dedup })

private def renderedHtmlWithCacheHovers
    (renderedHtml : ExternalDeclRenderedHtml) :
    ExternalDeclCacheHoverRender String := do
  renderedHtmlWithHoverTable registerCacheHoverPayload renderedHtml

private def externalDeclRenderedWithCacheHovers
    (item : LinkedExternalDecl) :
    ExternalDeclCacheHoverRender Output.Html :=
  externalDeclRenderedWith renderedHtmlWithCacheHovers item

/--
Render the canonical hover-preview body for external Lean code references.

This is the standalone variant for callers that do not have a page or generated
cache hover table. Generated HTML-cache entries should use
`renderPreviewHtmlWithCacheHovers` instead.
-/
def renderPreviewHtml
    (externalDecls : Array Data.ExternalRef)
    (getDeclHref : Name → Option String := fun _ => none)
    (getDeclAnchorAttrs : Data.ExternalRef → Array (String × String) := fun _ => #[]) : Output.Html :=
  if externalDecls.isEmpty then
    .empty
  else
    let linkedDecls := externalDecls.map (linkedExternalDecl getDeclHref getDeclAnchorAttrs)
    renderExternalDeclList <| renderExternalDeclRows linkedDecls

/--
Render the canonical hover-preview body for external Lean code references into
the generated HTML-cache hover table.

Unlike `renderPreviewHtml`, this does not expand isolated hover payloads inline.
Generated cache entries carry normal `data-verso-hover` attributes and the
payloads live in `HtmlCache.hoverDocs`, matching other cached Lean fragments.
-/
def renderPreviewHtmlWithCacheHovers
    (externalDecls : Array Data.ExternalRef)
    (hoverState : Verso.Code.Hover.State Output.Html)
    (getDeclHref : Name → Option String := fun _ => none) :
    Output.Html × Verso.Code.Hover.State Output.Html :=
  if externalDecls.isEmpty then
    (.empty, hoverState)
  else
    let linkedDecls := externalDecls.map (linkedExternalDecl getDeclHref (fun _ => #[]))
    let (rows, hoverState) :=
      (renderExternalDeclRowsWith externalDeclRenderedWithCacheHovers linkedDecls).run hoverState
    (renderExternalDeclList rows, hoverState)

/--
Editor jump links (`lean:decl/<Name>`) for the declarations of a Lean code panel.

Browsers have no handler for the `lean:` scheme, so the links are hidden by the
stylesheet unless an embedding viewer opts in with `<html data-lean-links>`.
-/
def renderLeanJumpLinks (externalDecls : Array Data.ExternalRef) : Output.Html :=
  open Verso.Output.Html in
  let links := externalDecls.filter (·.present) |>.map fun decl =>
    let name := LeanSourceAnchor.declText decl.canonical
    html%{<a class="bp_lean_jump" href={LeanSourceAnchor.declHref decl.canonical}
        data-lean-decl={name} title={s!"Open {name} in the editor"}>{.text name}</a>}
  if links.isEmpty then .empty
  else html%{<span class="bp_lean_jumps">{links}</span>}

/--
Render an external-code panel into a real page `Html.State`.

This is the normal page-rendering path for `(lean := ...)` references. It
remaps declaration-local highlighted-code hover ids into Verso's page hover
table, so repeated external declaration docstrings are emitted once per page
instead of once per occurrence.
-/
def renderPanelWithPageHovers [Monad m] (panelHeader : CodePanelHeader)
    (summaryTitle : String) (indicator : Output.Html)
    (externalDecls : Array Data.ExternalRef) (getDeclHref : Name → Option String)
    (getDeclAnchorAttrs : Data.ExternalRef → Array (String × String) := fun _ => #[])
    (folded : Bool := false) :
    Verso.Doc.Html.HtmlT Verso.Genre.Manual m Output.Html := do
  if externalDecls.isEmpty then
    pure .empty
  else
    let linkedDecls := externalDecls.map (linkedExternalDecl getDeclHref getDeclAnchorAttrs)
    let rows ← renderExternalDeclRowsWith externalDeclRenderedWithPageHovers linkedDecls
    pure <| mkCodePanel panelHeader summaryTitle indicator
      (renderExternalDeclList rows)
      (headingExtra := renderLeanJumpLinks externalDecls)
      (folded := folded)

/-- Whether a declaration's source is shown as statement plus folded proof. -/
private def isTheoremLike (decl : Data.ExternalRef) : Bool :=
  decl.kind != .definition

/-- Statement and optional proof of a declaration's highlighted command. -/
private def declarationSourceParts (decl : Data.ExternalRef) (src : SubVerso.Module.DeclSource) :
    Array SubVerso.Highlighting.Highlighted × Option (Array SubVerso.Highlighting.Highlighted) :=
  let code := DeclarationSource.presentation src.code
  let split? := if isTheoremLike decl then DeclarationSource.splitStatement? code else none
  match split? with
  | some (statement, proof) => (statement, some proof)
  | none => (code, none)

private def declarationSourceMeta (decl : Data.ExternalRef) : Output.Html :=
  open Verso.Output.Html in
  let pathText? := decl.provenance.moduleName?.map LeanSourceAnchor.modulePath
  let pathNode : Output.Html :=
    match pathText?, decl.sourceHref? with
    | some path, some href =>
      html%{<a class="bp_decl_source_path" href={href} title="View the source">{.text path}</a>}
    | some path, none => html%{<span class="bp_decl_source_path">{.text path}</span>}
    | none, _ => .empty
  let name := LeanSourceAnchor.declText decl.canonical
  html%{
    <div class="bp_decl_source_meta">
      {pathNode}
      <span class="bp_lean_jumps">
        <a class="bp_lean_jump" href={LeanSourceAnchor.declHref decl.canonical}
          data-lean-decl={name} title={s!"Open {name} in the editor"}>open in editor</a>
      </span>
    </div>
  }

/-- One card of the side-by-side Lean column: the defining command's highlighted source, its
hovers registered by `renderHtml` (a page's or the generated cache's hover table). -/
private def renderDeclarationSourceCardWith [Monad m]
    (renderHtml : ExternalDeclRenderedHtml → m String)
    (item : LinkedExternalDecl) (src : SubVerso.Module.DeclSource) : m Output.Html := do
  let (statement, proof?) := declarationSourceParts item.decl src
  let statementLines := DeclarationSource.lines statement
  let proofLines := (proof?.map DeclarationSource.lines).getD #[]
  let allLines := statementLines ++ proofLines
  let parts := allLines.map SubVerso.Highlighting.Highlighted.seq
  let indents := allLines.map DeclarationSource.lineIndent
  let rendered := renderHighlightedTemplate parts fun htmls =>
    open Verso.Output.Html in
    -- One block per source line; the stylesheet gives wrapped lines a hanging
    -- indent beyond the line's own indentation (`--bp-indent`).
    let line (i : Nat) : Output.Html :=
      let indent := indents[i]?.getD 0
      let attrs := if indent == 0 then #[("class", "bp_code_line")]
        else #[("class", "bp_code_line"), ("style", s!"--bp-indent: {indent}")]
      .element "span" attrs (htmls[i]?.getD .empty)
    let code (start stop : Nat) : Output.Html :=
      html%{
        <code class="hl lean block bp_decl_source_code">
          {(List.range' start (stop - start)).toArray.map line}
        </code>
      }
    let proofHtml : Output.Html :=
      if proofLines.isEmpty then .empty
      else
        html%{
          <details class="bp_decl_source_proof">
            <summary>Lean proof</summary>
            {code statementLines.size htmls.size}
          </details>
        }
    .seq #[code 0 statementLines.size, proofHtml]
  let html ← renderHtml rendered
  let kindClass := if isTheoremLike item.decl then "bp_decl_source_theorem" else "bp_decl_source_definition"
  pure <| .element "div" (#[("class", s!"bp_decl_source {kindClass}")] ++ item.anchorAttrs)
    (.seq #[declarationSourceMeta item.decl, .raw html])

/--
Render the Lean column of a side-by-side node.

Each declaration whose highlighted source is available (see
`Informal.DeclarationSource`) gets one card with the source of its defining
command: the whole command for definitions, the statement followed by a folded
proof for theorem-like declarations. A command that defines several of the
node's declarations is shown once. Declarations without available source keep
the signature-and-docstring row of the Lean code panel.
-/
private def renderDeclarationSourcePartsWith [Monad m] [MonadLiftT IO m]
    (renderHtml : ExternalDeclRenderedHtml → m String)
    (externalDecls : Array Data.ExternalRef) (getDeclHref : Name → Option String)
    (getDeclAnchorAttrs : Data.ExternalRef → Array (String × String))
    (cards : Bool := true) : m (Array Output.Html) := do
  let mut seen : Array (Name × Nat) := #[]
  let mut parts : Array Output.Html := #[]
  for decl in externalDecls do
    let item := linkedExternalDecl getDeclHref getDeclAnchorAttrs decl
    let (source?, why?) ← (if cards then DeclarationSource.lookup decl else pure (none, none) : IO _)
    match source? with
    | some src =>
      let key := (decl.provenance.moduleName?.getD .anonymous, src.index)
      unless seen.contains key do
        seen := seen.push key
        parts := parts.push (← renderDeclarationSourceCardWith renderHtml item src)
    | none =>
      if let some why := why? then
        let message := s!"Source unavailable for {decl.canonical} because {why}."
        parts := parts.push (.element "p" #[] (.text message))
      -- the signature rows, with the editor link the highlighted card has in its heading
      let rows ← renderExternalDeclRowsWith (externalDeclRenderedWith renderHtml) #[item]
      parts := parts.push (.seq #[renderLeanJumpLinks #[decl], renderExternalDeclList rows])
  pure parts

def renderDeclarationSourceColumn [Monad m] [MonadLiftT IO m]
    (externalDecls : Array Data.ExternalRef) (getDeclHref : Name → Option String)
    (getDeclAnchorAttrs : Data.ExternalRef → Array (String × String) := fun _ => #[]) :
    Verso.Doc.Html.HtmlT Verso.Genre.Manual m Output.Html := do
  pure (.seq (← renderDeclarationSourcePartsWith renderedHtmlWithPageHovers externalDecls
    getDeclHref getDeclAnchorAttrs))

/-- A whole source file's highlighted code, rendered as the cards of the side-by-side Lean column
render a declaration's source (one block per line, wrapped lines indented beyond the line's own
indentation), with its hovers in the page's hover table. Every line is shown, comments and
docstrings included, as the file has it (blank lines at its end aside); proof states and messages
are left out (`DeclarationSource.leaves`). With `exactText`, keep all whitespace, including
terminal blank lines, in a single preformatted block. -/
def renderSourceWithPageHovers [Monad m] (code : SubVerso.Highlighting.Highlighted)
    (cls : String := "") (exactText : Bool := false) :
    Verso.Doc.Html.HtmlT Verso.Genre.Manual m Output.Html := do
  if exactText then
    -- The HTML parser folds literal CR and CRLF into LF. Character references keep both.
    let rendered := renderHighlightedTemplate #[.seq (DeclarationSource.leaves code)] fun htmls =>
      .element "pre" #[] (.element "code" #[("class", s!"hl lean block bp_decl_source_code {cls}")]
        (htmls[0]?.getD .empty))
    return .raw ((← renderedHtmlWithPageHovers rendered).replace "\r" "&#13;")
  let lines := DeclarationSource.lines (DeclarationSource.trimEnd (DeclarationSource.leaves code))
  let indents := lines.map DeclarationSource.lineIndent
  let rendered := renderHighlightedTemplate (lines.map SubVerso.Highlighting.Highlighted.seq)
    fun htmls =>
      let line (i : Nat) : Output.Html :=
        let indent := indents[i]?.getD 0
        let attrs := if indent == 0 then #[("class", "bp_code_line")]
          else #[("class", "bp_code_line"), ("style", s!"--bp-indent: {indent}")]
        .element "span" attrs (htmls[i]?.getD .empty)
      .element "code" #[("class", s!"hl lean block bp_decl_source_code {cls}".trimAscii.toString)]
        (.seq ((List.range htmls.size).toArray.map line))
  pure (.raw (← renderedHtmlWithPageHovers rendered))

/--
The Lean column of a node view (`Informal.NodeView`), one part per defining command (or, without
highlighted source, per declaration row), for the generated cache: hover payloads go into the
cache's hover table `hoverState`, as for other cached Lean fragments.
-/
def renderDeclarationSourcePartsWithCacheHovers
    (externalDecls : Array Data.ExternalRef)
    (hoverState : Verso.Code.Hover.State Output.Html)
    (getDeclHref : Name → Option String := fun _ => none) :
    IO (Array Output.Html × Verso.Code.Hover.State Output.Html) := do
  let register (payload : ExternalDeclHoverPayload) :
      StateT (Verso.Code.Hover.State Output.Html) IO Nat :=
    modifyGet fun st =>
      let (id, dedup) := st.dedup.insert (.raw payload.html)
      (id, { st with dedup })
  (renderDeclarationSourcePartsWith (renderedHtmlWithHoverTable register) externalDecls
    getDeclHref (fun _ => #[]) (cards := ← DeclarationSource.cardsRequested)).run hoverState

end ExternalCode
end Informal
