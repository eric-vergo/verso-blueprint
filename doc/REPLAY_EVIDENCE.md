# Checking a publication

Use this check for a multi-page site with named Comparator challenges. Each
challenge must configure the three permitted axioms `propext`, `Quot.sound`
and `Classical.choice`. A proof can use any subset of them.

Use a trusted copy of this package at `$blueprint` and the source checkout at
`$project`. Run the build in that project. Keep the source and build trees
unchanged during generation. Set `$out` to a new directory outside the source
tree.

1. In a trusted job, choose a fresh public build identifier with 32 to 64
   lowercase hexadecimal digits. Reserve an empty output directory for this job.
   Keep the identifier, the expected list of comparisons and the expected
   toolchain version and program digests outside the generated site.
2. Run the generator once. The empty replay record path requires fresh checks.
   Require exit status zero and exactly one `Replay evidence SHA-256` line
   from the trusted generator. Save that digest in the authenticated build
   record alongside the inputs. Discard the output on any failure.
3. Check the site directory before publication. Supply one `--expect` for each
   challenge, challenge module, solution module and theorem tuple. The expected
   list must be complete. The following example has one theorem.

```sh
VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD='' VERSO_BLUEPRINT_EVIDENCE_BUILD="$build" \
  lake exe vbp build --output "$out"

python3 -I -B "$blueprint/scripts/check_replay_evidence.py" "$out/html-multi" \
  --project "$project" \
  --build "$build" --sha256 "$trusted_digest" --lean-version "$lean_version" \
  --con-leche "$leche_sha256" --con-ron "$ron_sha256" \
  --expect Example Comparator.Example.Challenge Comparator.Example.Solution Example.simpleResult
```

The verifier returns zero only for fresh acceptance by both named programs
and exactly the requested proved judgments. It checks page bytes against the
authenticated evidence. Run it on the actual files to distribute after any
copy. Never obtain the expected digest, checker identities or build identifier
from the files being checked. The identifier is public correlation data.
The digest has no authentication on its own. Trust in the build process, its
inputs and the channel that conveys the digest is essential.

## Promoting a staged site

On macOS or Linux, copy the generated site into `$stage/html-multi` under
a private directory created inside `$parent`. Use paths without symbolic
links or `..`. Before checking the copy, record the directory identities.

```sh
promoter="$blueprint/scripts/promote_site.py"
identity=$(python3 -I -B "$promoter" "$stage" "$parent/html-multi" --identify) || exit 1
```

Run the evidence verifier above on `$stage/html-multi` and require a successful
`lake exe vbp check --site "$stage/html-multi"` report. Only after all checks
pass, promote the copy.

```sh
python3 -I -B "$promoter" "$stage" "$parent/html-multi" --expect "$identity" || exit 1
```

The helper compares device and inode numbers for the parent, private directory
and staged site. It requires an exclusive rename so even an empty preview
that appears during promotion survives. Keep these directories and the checked
contents stable in the trusted job. The helper checks directory identities only.
The caller retains responsibility for content checks and private directory cleanup.

## Source checks and replay

`VERSO_BLUEPRINT_EVIDENCE_BUILD` enables strict declaration source checks.
Setting `VERSO_BLUEPRINT_PUBLICATION=0` at the same time is an error.
`VERSO_BLUEPRINT_PUBLICATION=1` by itself requests source checks only. It does
not require a comparison or a successful replay and does not request a receipt.

On a written site with `sideBySide := true`, strict checks require the
workspace declaration cards to have current highlighted code. References to
dependencies keep their signatures. The separate challenge and solution file
sections can use plain syntax coloring when their highlighting is unavailable.
Publication with a receipt requires the text passed to their renderer to
match the files exactly. The file sections preserve trailing whitespace
and encode carriage returns as character references so that parsing the
HTML preserves CRLF line endings. Plain coloring includes a visible note and
uses no hover metadata from previous builds.

For a compiled-code site, use the same environment and verifier with
`vbp code-site --data "$data" --root "$project" --output "$out"`. The generator
uses the replay made at that root. It requires source excerpts for the
declarations, checks the files and build records, and rechecks them before
publication. It trusts the data producer for declaration identities, ranges
and hover metadata. Generate the data from the same build.

## Receipt format

`html-multi/replay-evidence.json` has schema 1. The generator invalidates the
receipt on entry to `vbp build` and replaces it in one rename after successful
rendering and link checks. Use immediate multi-page generation with Project
Stats, the Comparator index and the challenge pages. Resident builds cannot supply a new identifier
per request. A missing comparison, checker identity, current source record or
rendered judgment fails a requested receipt. Ordinary builds need no identifier.

* `build`, `sources`, `outcome`, `recorded` and `reproducible` distinguish the
  current job, source status, acceptance, record reuse and rendering mode.
  A reproducible page can omit the origin of an acceptance. The receipt always
  reports it and includes a build-specific identifier, as do the theorem links.
* `declarations` names the selected declarations covered by replay.
  `constants` counts the export including dependencies. `records` is the lower
  bound on the count each checker must report. `exportBytes` and `exportKey`
  identify the exact checked export. The key is the hexadecimal SHA-256 of the
  concatenated raw SHA-256 digests of consecutive 4 MiB pieces, including the
  final short piece if present, followed by the ASCII decimal byte length.
* Each entry in `checkers` carries its program name, toolchain version, binary
  SHA-256, answer, declaration count and the same export key. Reused acceptance
  has null counts. The verifier refuses it.
* `inputs` gives the SHA-256 of each named challenge, solution and configuration
  file. The generator checks the parsed configuration against the replay
  request, binds the file bytes to the displayed sections and rechecks the
  inputs before publishing. The build records for both modules must identify
  the displayed files under `Comparator/<name>/`. An identical file in a
  different source root or an old absolute path after a move cannot establish
  that identity. Rebuild both modules at their current paths.
  The verifier compares the digests to the files in
  `--project`.
* `comparisons` contains the named tuples, statement correspondence, proof
  conditions, permitted and actual axioms, verdict and site-relative links.
  `headline`, `index` and `target` identify the judgments on Project Stats,
  the Comparator index and the individual challenge page. The theorem names
  link to `href`, the challenge file. The renderer and receipt use the
  same judgments and anchors. `pages` hashes each corresponding `index.html`.

Page digests cover those three kinds of pages. Check the remaining distribution
files, including style sheets and scripts, separately.
The source checks compare snapshots at specific points. They cannot detect a
change restored between reads, or establish that a compiled file was honestly
built from its recorded inputs.

Replay checks selected compiled declarations and their dependencies. It
does not establish the meaning of a statement or replace a separate
sandboxed source comparison.

## Testing the publication path

From the package root with the dependencies available, run

```sh
lake build vbp subverso-extract-mod
lake env bash tests/integration/check_declaration_source.sh
lake env bash tests/integration/check_replay_evidence.sh
python3 -I -B tests/harness/test_replay_evidence.py
python3 -I -B tests/harness/test_promote_site.py
```

The replay test uses the installed checkers and builds a small local project
with one challenge, then two. Its Lake project deliberately lacks the
highlighting facet. Expect a warning and syntax-only display. The test checks
that the displayed code retains the input bytes and that changing any
authenticated page causes rejection.
