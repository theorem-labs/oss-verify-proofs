# Normal-form keys

This page gives the theory of normal-form keys for CI steps that run as actions
of one build graph. A build service runs each action and keeps its result in its
action cache, under a key. A normal-form key depends on the payload of each
input, the input's normal form for the step's reader, not on all of the input's
bytes. So an edit that the reader's normal form drops, such as a comment edit
under a normal form that drops comments, keeps the key when the rest of the
step's action material is unchanged, and the action cache can answer with the
cached result.

The page defines the terms, states the claims, and lists each assumption apart.
It says which results are proved, and which links to real readers are
untested assumptions.

The page states a design and its theory. No production normal form,
normal-form cache, cutoff or reuse that it describes is built or has run, and
no real reader has been tested against a normal form. Where the page says what
a run does, it states what the design requires.

## Terms

- **Step.** One action of the build graph: a command that the build service
  runs on declared inputs to make declared outputs.
- **Reader.** The program that a step runs on its inputs, for example a
  compiler, a test runner or a lint.
- **Input.** A file that a step declares, with its logical path, its bytes and
  its executable mode. A generated input is an output of an earlier step.
- **Observable result.** The reader's exit status or verdict, its standard
  output and standard error, and the path, bytes and mode of each declared
  output. A declared log is an output. Results are compared whole: two results
  are equal only when each of these parts is equal.
- **Normal form.** A function, for one reader, from the bytes of an input to the
  bytes of a file that the reader can read, the payload. A normal form is sound
  for its reader when two inputs with equal normal forms give that reader equal
  observable results, whatever its other inputs are. A normal form that a
  reader does not have is the identity: the reader reads the bytes.
- **Public interface.** For one reader of a generated input, the part of that
  input that the reader observes. It is defined relative to the reader, not by
  a file name or a suffix. Two readers of one file can have two different
  public interfaces.
- **Complete action identity.** All that the action key holds: the command and
  its arguments, the working directory, the declared environment, each input's
  logical path, content digest and executable mode, the output paths, the
  platform, the pinned tool or image, the timeout and the cache policy. The
  service hashes this material to make the key. Each input's content digest is
  the SHA-256 digest of the bytes that the step reads, the payload where the
  input has a normal form.
- **Source identity.** A cheap identity of a committed source file that a run
  can know without reading the file: its path, its mode and its Git blob id.
- **Normal-form cache entry.** A record that a normal form was computed: the
  source's path, mode and blob id, the SHA-256 digest of its bytes, the
  identity of the form (its normalizer, its reader contract, the tool versions
  and the relevant configuration), and the payload.

## The claims

The claims compare a run through the caches with a reference run: the same
steps on the original inputs, with no normal form and no cache.

1. **Single-step soundness.** Take assumptions 1 to 4 for a step. A real run
   of the step gave a result. A later request of the step's command, with each
   input replaced by its payload, has the same action material as that run:
   the same action context, input paths and modes, and the same bytes at each
   input. Then the later request, run on its original inputs, gives that
   result, and no other result. With assumptions 5 and 7 as well, the same
   holds for a result that the cache finds by the key of the later request's
   complete action identity, payloads included.
2. **Pipeline soundness.** Take steps in dependency order, where an input of a
   step can be an output of an earlier step, with assumptions 1 to 4 for each
   step and assumptions 5 and 7. Run them through the action cache. Then each
   step gives the result that the reference run gives it, and the reference
   run gives no other results. The cutoff rule goes with this claim and needs
   no assumption: fix the reader's action context, declared input paths and
   executable modes. When the payload bytes of every declared input equal
   their earlier bytes, the whole materialized action identity is equal and
   the reader's key does not change. The action cache may then return the
   earlier result. The model permits that cache hit and does not require one:
   a lookup can miss, and the reader then runs again. Equality of one
   producer's payload is insufficient if another reader input changes.
3. **Cache-entry reuse.** A normal-form cache entry is used for an input only
   when its path, mode, blob id and form identity are equal to the current
   input's path, mode, checkout blob id and the form identity that the reader's
   contract names. A mismatch on any one of them is a miss, and the form is
   computed again. With assumptions 6 and 8, an entry used under this rule has
   the payload and the digest of a new normalization of the current bytes. So,
   with the assumptions of claim 2 and assumptions 6 and 8, the pipeline claim
   holds when payloads come from the normal-form cache, whether each entry is a
   hit or a miss.
4. **The index's validation rule.** A worker computes the Git blob id of the
   bytes that the content store holds under an entry's digest. The entry is
   taken only when that id is equal to the checkout's blob id. With assumption
   8, the stored bytes are then the checkout's bytes. When the checkout writes
   the committed bytes unchanged (the second half of assumption 8), a forged
   entry, with the right blob id and another file's digest, fails this check
   unless the two files have the same Git blob id. This check must run on every
   run, as a cached action whose result each run looks up, so that it holds on
   a cache hit and not only on a miss.
5. **Public-interface cutoff.** Take assumptions 1 and 2 and the importer's
   reader contract: assumption 4 for a form whose normal form of the
   dependency is its public part. Fix one common action material of the
   importer's command and vary only the bytes at one declared input path. Take
   two dependency outputs at that path with the same public part, and a run of
   the importer on each. Then the two give the importer the same key and the
   same result. The action context, paths, modes and every other input stay
   unchanged.
6. **The dependency success gate.** A run is accepted only when every step
   succeeds. With the assumptions of claim 3, assumptions 1 to 8, a run through
   the caches is accepted exactly when a reference run is accepted. So, with
   those assumptions, a failed current proof fails the complete check, whatever
   an importer's cache holds.

## Assumptions

Assumptions 1 to 8 are separate hypotheses of the claims. Assumption 9 is no
hypothesis of its own: it says that assumptions 3 and 4 hold for a real reader
and its normal form. None of them is proved.

1. **Determinism.** A reader gives one observable result for one complete
   action identity.
2. **Complete input discovery.** A reader reads only what its identity holds.
   The reader's own dependency tools give its inputs, not a trace of an earlier
   run. Outside state, such as the state of another repository, is captured
   into a declared file before the step runs. A step that reads undeclared
   state breaks this assumption and must not be cached.
3. **Sound materialization.** The rule that makes a payload writes, at the
   logical path, a file whose normal form is the original input's normal form.
   This is a round trip, not a claim about results. With assumption 4 it gives
   the reader the same result as the original input.
4. **Reader soundness.** Each normal form is sound for its reader, as its reader
   contract states. Each reader contract names what the reader observes.
5. **Action-cache integrity.** Every entry of the action cache holds a result
   that a real run made for an equal key. Only the service's workers write
   action results: no client can write one.
6. **Normal-form cache integrity.** Each normal-form cache entry was written
   from real bytes: its blob id and its digest are those bytes' blob id and
   digest, and its payload is the named form's payload of those bytes.
7. **No digest collision.** Take any entry of the action cache at the end of a
   run and the action material of any step of that run, with each input
   replaced by its payload. When their identities differ, their SHA-256 digests
   differ, and when two input contents of them differ, their SHA-256 content
   digests differ. This is an assumption about the values that one run
   involves. It is not a proof that SHA-256 resists collisions.
8. **Source identity.** A Git blob id identifies the committed bytes: bytes
   that a normal-form cache entry was written from, or that a validation reads,
   and that have a checkout file's blob id are that file's bytes. And the
   checkout writes the committed bytes unchanged: each path of Git's listing
   holds bytes with the blob id that the listing gives. Git computes each
   object's id from its bytes when it fetches it, and its SHA-1 implementation
   detects the known collision attacks. A path that the checkout converts,
   through attributes or filters, and every dirty, untracked or generated file
   must be read and hashed in every run. SHA-256 stays the digest of every
   action input: a Git blob id never replaces it.
9. **The compiler and reader boundary.** A real reader and its normal form meet
   assumptions 3 and 4: the payload that the rule writes has the original's
   normal form, and the reader behaves as its reader contract states. For an
   importing compile, assumption 4 is the claim that the compiler observes only
   the public part that the contract names.

## Why a public interface can omit an opaque body

A Rocq module compiles to a file with several parts. An importing compile loads
the module's summary and its library part at once. It loads the bodies of
opaque proofs, and the virtual-machine code, only when it needs them. Rocq's
own check of a dependency compares only the digest of the library part. The
type of an opaque constant is public, but the kernel never unfolds its body
when it checks an importer. So, with claim 5's hypotheses, a valid edit of an
opaque proof body can keep the importer's interface, and with it the importer's
key.

Other fields stay in the public part:

- **Transparent definitions.** An importer can unfold a transparent
  definition when it checks its own terms. Its body is observable, so it stays.
- **Universe constraints.** The library part holds the universe constraints of
  opaque proofs. An edit of an opaque body can change them, and an importer's
  check can observe them.
- **Positions.** The library part holds the source locations of constants,
  inductive types and tactic definitions, which messages and queries show.
- **Every other observed field.** A field leaves the public part only when the
  soundness argument for that reader, and the comparison with the real reader,
  show that the reader does not observe it.

Some readers observe the bodies too. The file's own compile reads every byte of
its source. The assumption audit (`Print Assumptions`), the kernel recheck
(`rocqchk`) and extraction read opaque bodies. These readers read the full
files. So a private-body edit changes the payloads of the file's own compile
and of these readers, and the design runs them again. With claim 5's
hypotheses, an importer that reads the public interface can keep its key and
its result.

## Early cutoff and the success gate

In this design, early cutoff happens at two levels. Both keep the reader's
action context, declared paths, modes and all other input payloads fixed:

1. **Normal forms of sources.** A source edit that keeps a reader's normal form
   computes the form again, gets a byte-equal payload, and keeps the reader's
   key.
2. **Public interfaces of generated inputs.** With claim 5's hypotheses, a
   dependency edit that keeps an importer's public part makes a new output with
   an equal public part, and keeps the importer's key.

Early cutoff never skips the validation of a changed file. The changed file's
own compile has a new key, so it runs, and its result counts. An invalid
replacement body with the same public statement and unchanged importer
payloads keeps the importer's key, with its other action material fixed.
With claim 6's assumptions, the importer may be a cache hit and the run still
fails, because the file's own compile fails: a cached importer result cannot
make a failed current proof acceptable.

## The normal-form cache

In this design, normal forms are cached, as reader results are. A run first
compares cheap source identities, and it reads and normalizes only the files
whose identity changed or whose entry is missing. A source-digest index maps
each source identity to the SHA-256 digest that the action identity uses and
to the cached payloads.

- **The binding.** An entry is used for a path only when the checkout's path,
  mode and blob id are equal to the entry's. With assumptions 6 and 8, an entry
  left from earlier content has another blob id, so it is never used for
  changed content.
- **The content check.** Before a reader uses an entry, the worker-run
  validation of claim 4 must check that the stored bytes have the checkout's
  blob id.
- **Writers.** Only the service's workers write action results. The index
  manifest that later runs restore must come from a trusted run of reviewed
  code.
- **Failures.** A missing, evicted, stale or forged entry costs a read, a hash
  and a recomputation. With the assumptions of claims 3, 4 and 6, it cannot
  give an accepted wrong result. A timestamp or a size alone never proves that
  content is equal.
- **Invalidation.** The form identity holds the normalizer, the reader
  contract, the tool versions and the relevant configuration. A change of any
  of them misses every affected entry.

## The proof

The proof is internal, and it is not published. It is the Lean 4 module
`dev/stream/tests/NormalFormKeys.lean`, checked with Lean 4.34.0. Its theorems
use no axiom other than Lean's `propext`, `Classical.choice` and `Quot.sound`,
and no `sorry`. Each row of the table names the theorem of the model that
states the claim or the result. A parenthesis names the theorem's numbered
assumptions, and the command of the request where the theorem takes one; the
claim above states its other conditions, such as the cache hit, the binding
and the runs. The Rocq instance is the module's Rocq example: a source file
with a public statement and a private proof body, its compile, which reads every
byte, and an importer, which reads the file through its public form, whose
payload comes from the normal-form cache.

| Claim or result | Theorem |
| --- | --- |
| Single-step soundness | `singleStep_sound` (assumptions 1 to 4 and a request of the step's command) for action material equal in bytes, and `singleStep_sound_digest` (the same, with assumptions 5 and 7) for a key found by digest |
| Pipeline soundness | `pipeline_sound` |
| The cutoff rule: equal payload bytes for every declared input, with the action context, paths and modes fixed, keep the reader's key; the model permits a cache hit and does not require one | `cutoff_key_eq` |
| Cache-entry reuse | `cacheEntry_reuse` (assumptions 6 and 8), and `pipeline_sound_formCache` (assumptions 1 to 8) for a pipeline whose payloads come from the normal-form cache |
| The index's validation rule | `index_validation_sound` and `forged_entry_rejected` |
| Public-interface cutoff: with assumptions 1 and 2 and the importer's reader contract, one common action material of the importer's command, varying only one input's bytes with equal public parts, and a run of the importer on each, give the same key and the same result | `publicInterface_cutoff` |
| The dependency success gate | `accepted_iff_reference` |
| The assumptions can all hold together | `demo_instance` and `producerCacheReader_instance`: concrete steps, caches and readers that meet every assumption of the claims |
| In the Rocq instance, a private-body edit keeps the importer's key and a public edit moves it | `privateBody_keeps_importer_key` and `publicChange_moves_importer_key` |
| In the Rocq instance, an invalid body with the same statement is not accepted | `invalidBody_not_accepted` |
| In the Rocq instance, a warm run normalizes nothing | `warm_run_reads_no_source` |
| Without reader soundness the claim is false | `singleStep_claim_false_without_readerSound`: a normal form that drops comments, and a leak check that reads them |
| Without normal-form cache integrity the claim is false | `claim_false_without_formCacheIntegrity`: a stale entry under the current blob id gives the reader a wrong result |

The proof is about a model. It proves the claims above from the assumptions
above. It does not prove that a real normal form is sound for a real reader, or
that a real compiler observes only the public part that its contract names:
for each real form, assumptions 3 and 4 are hypotheses of the theorems, and
assumption 9 says that they hold. No production normal form is defined. No
fuzz test of a form against its real reader, and no comparison of cached
results with fresh runs on the original inputs, has run, so assumptions 3, 4
and 9 are untested for every real reader. Determinism, complete input
discovery, cache integrity, the absence of digest collisions and the source
identity are hypotheses too.

The model leaves out the content store and eviction, concurrent cache writers,
the real compiled-module format, and the discovery of inputs. It proves that a
result that a cache reuses is right. It does not prove that every relevant edit
changes a key.

## Related work

These systems use related ideas. None of them is a proof of the claims here.

| Idea | Source | How this page differs |
| --- | --- | --- |
| Cheap change detection and cached source analysis | "Fingerprinting" and "Caching", Pivot documentation, the Pivot project | Pivot keys a cached content hash on file metadata on one machine. A fresh checkout has no such metadata, so this design takes the Git blob id as the cheap identity and has a worker check each entry's content on every run. |
| Dependency rules | "rule", dune reference manual, the dune project | Dune's rules declare each action's dependencies and targets. The steps here are actions of one dune graph, and a reader declares its payloads, not the producer's sources. |
| Reader-relative interface fingerprints | "Recompilation avoidance", GHC developer wiki, the GHC team | GHC compares fingerprints of a module's interface to decide whether an importer compiles again. Here the reader's form is a declared file, and the build service's action cache decides reuse. |
| Interface files and early cutoff | "How Android builds work in Bazel", Bazel blog, Google | Bazel compiles against interface jars, so a change that keeps the interface does not compile dependents again. Here the public interface is relative to each reader, and early cutoff needs byte-equal payloads. |
| Identity from parsed code | "The big idea", Unison language documentation, Unison Computing | Unison names code by a hash of its parsed syntax. Here a key comes from the form that one reader keeps, and it is sound only for that reader. |
| Selection from the build graph | "Query guide", Bazel documentation, Google | Bazel's query selects the targets that a change reaches. Selection is related work, not part of this design: the design leaves no step out, and the action cache can answer each step whose key did not change. |
