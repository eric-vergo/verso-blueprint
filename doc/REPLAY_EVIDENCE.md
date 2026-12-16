# Checking a publication

Use this check for a multi-page site with named Comparator challenges. Each
challenge must configure the three permitted axioms `propext`, `Quot.sound`
and `Classical.choice`. A proof can use any subset of them.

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

python3 -I -B scripts/check_replay_evidence.py "$out/html-multi" \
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

## Receipt format

`html-multi/replay-evidence.json` has schema 1. The generator invalidates the
receipt on entry to `vbp build` and replaces it in one rename after successful
rendering and link checks. Use immediate multi-page generation with Project
Stats and the challenge pages. Resident builds cannot supply a new identifier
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
* `comparisons` contains the named tuples, statement correspondence, proof
  conditions, permitted and actual axioms, verdict and site-relative links.
  `headline` and `target` identify the two rendered judgments. Both theorem
  names link to `href`, the challenge file. The renderer and receipt use the
  same judgments and anchors. `pages` hashes each corresponding `index.html`.

Replay checks selected compiled declarations and their dependencies. It
does not establish the meaning of a statement or replace a separate
sandboxed source comparison.
