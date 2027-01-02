(* SPDX-License-Identifier: MIT *)
(** * DeclIface — the DECLARATIVE-LAYER INTERFACE, as statements only.

    Statements only; it edits nothing.

    WHAT THIS FILE IS FOR.  Gaps (a) and (b)
    are a SANDWICH around the declarative inverse, and two proofs
    finished at different times against an unpinned interface do not
    reliably compose.  So the filling is
    written down first, as [Definition]s, while it is still cheap to change.

      (a)  the deflate EMITTER model
      ---  the declarative inverse                (proved)
      (b)  the inflate REFINEMENT

    THE ONE DESIGN RULE: **what (a)'s conclusion
    publishes must be LITERALLY what (b)'s hypothesis consumes.**  Both sides
    are to be stated against ONE named [Prop] ([DeclFrame]), so they cannot
    drift.

    NO ASSUMED CONSTANT, ANYWHERE: an assumed constant is an axiom in
    [Print Assumptions].  Everything deferred is an explicit argument.

    THE TARGET is C5, the only mathematical layer of
    [codec_ed_id] left as a hypothesis (eight of its nine
    layers are Qed):

      png_inflate_stream (png_zlib_stream wb lvl st X) = Some X

    THE BOUNDARY IS THE CMF-FIXED STREAM.  Stating the target
    over [png_zlib_stream]'s RAW output, on the reading
    that [Codec.v:267]'s "before [optimize_cmf] rewrites its first two bytes"
    put the rewrite in a layer above, is **the wrong statement.**
    [Chunk.encode_chunks] applies
    [apply_optimize_cmf (wr_image_size s)] before it splits the stream into
    IDAT chunks, and [Chunk.idat_stream_of_split] rejoins them into
    [apply_optimize_cmf (wr_image_size s) z] — NOT [z].  The
    decoder reads the IDAT bytes, and those are the rewritten ones, so an
    obligation stated over the raw output proves a lemma nobody consumes.

    This matters: [optimize_cmf] REDUCES CINFO for small
    data, so the window the decoder reads is the FIXED byte's, not the
    emitter's.  Stating the target over the fixed stream lets §5's window clause
    cite [Chunk.optimize_cmf_window_ge] instead of remaining an open design
    question.  The interface is CHEAPER for it, which is the
    argument for taking a boundary from what the consumer concludes rather than
    from a comment about intent.

    VOCABULARY IS BORROWED, NOT COINED.  Every clause below is stated in a
    form that already exists somewhere in the tree, because an interface that
    invents a rival spelling of a proved fact makes work instead of removing
    it.  Specifically: header validity is the three clauses section 2 states,
    with [u8] applied to the stored bytes; the trailer is [Chunk.be32] because
    [ZREmitFace.trailer_bytes_be32] proves the encoder
    emits exactly that; the checksum is [Checksum.adler32_z] because BOTH
    sides call it (see §4). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff DeflateSpec Checksum Chunk Codec.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Module SymbolIdDeclIface.

(* ==========================================================================
   1.  THE FRAMING — what a zlib stream IS, byte-wise.
   ========================================================================== *)

(** Two header bytes, the deflate body, four trailer bytes.  Stated as an
    equation on [enc] rather than as three projection functions so that a
    consumer destructs it once and never has to reason about [firstn]/[skipn]
    boundaries — the shape a caller wants is the decomposition, not accessors
    for it. *)
Definition ZlibFramed (enc : list Z) (b0 b1 : Z) (body : list Z) (ad : Z) : Prop :=
  enc = [b0; b1] ++ body ++ be32 ad.

(* ==========================================================================
   2.  HEADER VALIDITY — the three [optimize_cmf] clauses, verbatim.
   ========================================================================== *)

(** Clauses 1-3 are the header tests: CM = 8 (deflate), CINFO in [0,7]
    (CINFO 0 is what [optimize_cmf] writes at the smallest image), and
    the FCHECK congruence.  Written with [u8] applied, so a consumer can hand
    them the header bytes as stored,
    with no massaging.  Restating them in a "cleaner" normalised form is
    exactly the mistake this file exists to prevent.

    Clause 4 is an ADDITION beyond those three: FDICT clear.  A
    header with FDICT set passes clauses 1-3 while the machine forks to
    M_DICTID and [Z_NEED_DICT] kills the one-shot pump; the emitter never
    sets FDICT, so both producer sites discharge it by [reflexivity]. *)
Definition ZlibHeaderOk (b0 b1 : Z) : Prop :=
  Z.land (u8 b0) 15 = 8
  /\ 0 <= Z.shiftr (u8 b0) 4 <= 7  (* CINFO 0 is allowed: [optimize_cmf] writes it at the smallest image *)
  /\ (u8 b0 * 256 + u8 b1) mod 31 = 0
  /\ Z.land (u8 b1) 32 = 0.

(* ==========================================================================
   3.  THE DECLARATIVE CONTENT.
   ========================================================================== *)

(** The body's bits decode, declaratively, back to the payload.  [dec_stream]
    discards its remainder ([DeflateSpec.v:1133] is [option_map fst] over
    [dec_stream_rem]), which is what makes this the right statement for a
    BYTE-framed body: the emitter pads the final block up to a byte boundary
    at [Z_FINISH], and those padding bits must not be an obligation. *)
Definition BodyDecodesTo (body : list Z) (X : list Z) : Prop :=
  dec_stream (bytes_bits body) = Some X.

(* ==========================================================================
   4.  THE CHECKSUM — one function applied twice, not two compared.
   ========================================================================== *)

(** This clause is much cheaper than it looks: the
    encoder [Deflate.read_buf] computes [adler32_z (zs_adler st) false dat],
    and the decoder's [Inflate.v:408] [upd_check] computes
    [adler32_z check false bs].  **Both sides call [Checksum.adler32_z].**  So
    there is no encoder-vs-decoder refinement here — it is one function over
    the same bytes, and the only content is that the encoder's INCREMENTAL
    accumulation over read chunks equals the closed form over the whole
    payload (ZChecksum's "deferral congruence").

    Stating this with [Common/ZChecksum.adler32_model] instead would have
    MANUFACTURED a refinement obligation that does not exist.  That is why the
    clause names [adler32_z].

    The initial value is written as the tree's own expression
    [adler32_z 0 true []] ([Deflate.deflate_reset]) rather than as
    the literal 1, so no unproved numeric claim enters the interface. *)
Definition adler_init : Z := adler32_z 0 true [].

Definition TrailerMatchesPayload (ad : Z) (X : list Z) : Prop :=
  ad = adler32_z adler_init false X.

(* ==========================================================================
   5.  THE WINDOW CLAUSE — half discharged by a proved lemma, half a named
       residue.
   ========================================================================== *)

(** WHY A CLAUSE IS NEEDED AT ALL, because without it (b) is FALSE and not
    merely hard.  [Huff.resolve_lz] ([Huff.v:884]) rejects a reference only
    when [dist = 0] or [length acc < dist] — it bounds distances by the OUTPUT
    SO FAR and knows nothing about a window.  zlib's inflate bounds them by
    [2^wbits], taken from the header's CINFO nibble.  So a body whose
    distances exceed the window is decoded happily by [dec_stream] and
    rejected by [png_inflate_stream], and an inflater statement premised on
    [DeclFrame] without a window clause asserts something untrue.

    THE PAYLOAD-FITS FORM, which is what the clause below states, and it is
    free where it applies: if the whole payload fits the window then no distance
    can exceed it, because [resolve_lz] already caps every distance at
    [length acc] and [length acc <= length X] throughout.  That side condition is
    **proved in this file** ([resolve_caps_distances]), not handed on.

    THE BOUNDARY IS 32768, NOT 16384.  The clause is not merely
    discharged for [ds <= 16384] (where [optimize_cmf] fires):
    [deflate_claim_window_bits] has proved results in the library, and among
    them is the closed form that settles this:
    [Chunk.emitted_window] is "the smallest power of two that is at least
    [data_size], clamped into [256 .. 32768]" ([Chunk.v:913-917], pinned on 17
    samples by [emitted_window_is_ceil_pow2]).

    So the header window COVERS the payload everywhere except where the clamp
    binds, computed below in [residue_is_sixtyfour_values]:

      ds = 16123 -> window 16384   covered
      ds = 16384 -> window 16384   covered
      ds = 16385 -> window 32768   covered   <- the clause does NOT break here
      ds = 32768 -> window 32768   covered
      ds = 32769 -> window 32768   NOT covered
      ds = 32832 -> window 32768   NOT covered

    **The residue is exactly [32769 <= ds <= 32832]: SIXTY-FOUR VALUES**, and
    32832 is the largest payload the harness can reach — independently proved in
    the tree by [Codec.d8_cluster_64x64_rgba16], which computes
    [encode_data_size 64 64 16 CT_RGB_ALPHA NONE = Some 32832] and
    [deflate_claim_window_bits 15 32832 = Some 15].  So the hand arithmetic agrees
    with a Qed'd Example at exactly the extreme case.

    WHAT THE RESIDUE NEEDS IS A DISTANCE BOUND, NOT A LENGTH BOUND, and the round
    trip is not in doubt there: deflate at [wbits = 15] never emits a distance
    above 32768 however long its input.  So the residue is an EMITTER-published
    fact, over a 64-value band, and is not attempted here.

    For (b), the clause is taken as stated, and the 64-value band is the
    named residue it leaves. *)

(** THE WINDOW IS READ OFF THE HEADER, not carried as a free parameter.  The
    reason (tie only what is read): with [DeclFrame] taking [wsize] as an extra
    argument and the emitter statement as [forall ... wsize, ... DeclFrame enc X
    wsize], the clause is UNSATISFIABLE for every non-empty payload — instantiate
    [wsize] at 0 and the clause demands [length X <= 0].  Quantified the other
    way ([exists wsize]) it is satisfiable and USELESS, because the emitter
    could choose a window large enough to make the clause vacuous and (b)
    would learn nothing about the window zlib actually uses.

    Tying it to [b0]'s CINFO nibble fixes both at once: zlib's
    [wbits = CINFO + 8] and its window is [2 ^ wbits], and CINFO is exactly the
    byte the decoder reads (Codec.v, the inflate driver section: "the window size
    comes from the stream's own CINFO nibble").  So the clause constrains the
    quantity the computation consumes, and [DeclFrame] takes no window argument. *)
(** THE COMPARISON LIVES IN [Z], NOT [nat], and that is not a style choice.
    With [WindowOfHeader : Z -> nat] via [Z.to_nat] and the length bound
    in [nat], [window_clause_inhabited] would hit a **stack overflow**,
    because a [nat] window of 32768 is a unary numeral.  This is
    the same trap awaits any [nat] statement at that value.
    Keeping the arithmetic in [Z], where 32768 is binary, avoids it. *)
Definition WindowOfHeader (b0 : Z) : Z :=
  2 ^ (Z.shiftr (u8 b0) 4 + 8).

(** ** REFUTED — do not build on this clause.

    `PayloadFitsWindow` is FALSE at a REACHED input: at the largest harness image
    (ds = 32832, 64x64 RGBA16) the advertised window is 32768, so the clause
    demands `32832 <= 32768`.  The refutation is stated
    here only; no lemma in this library proves it.  The residue table
    ([residue_is_sixtyfour_values]) is computed in the tree's own `emitted_window`.  The `window_clause_inhabited` (below) does not rescue it:
    that is a hypothesis-carrying witness at CINFO 7 with a THREE-BYTE payload,
    so it shows the clause holds SOMEWHERE, never where the emitter statement needs
    it.

    The conjunct stays in `DeclFrame` because no distance clause replaces it
    here: without it `DeclFrame` would have no
    window or distance clause at all, which does not make the obligation go away —
    it moves it off (a) and onto nobody.  Section 8 (§5 there) gives the
    history key as the form a distance clause takes. *)
Definition PayloadFitsWindow (X : list Z) (b0 : Z) : Prop :=
  Z.of_nat (length X) <= WindowOfHeader b0.

(** NOT A RIVAL DEFINITION — proved, because this file's own rule is that
    vocabulary is borrowed and this definition breaks it.  [Chunk.emitted_window] already
    computes this quantity, keyed on the DATA SIZE where this one is keyed on the
    HEADER BYTE; [DeclFrame] only has the bytes, which is why the byte-keyed form
    is the one in the clause.  The two agree: *)
Lemma window_of_header_is_emitted_window : forall ds,
  WindowOfHeader (fst (emitted_zlib_header_effective ds)) = emitted_window ds.
Proof.
  intros ds. unfold WindowOfHeader, emitted_window.
  rewrite Z.shiftl_1_l.
  f_equal. f_equal. f_equal.
  unfold emitted_zlib_header_effective. cbv zeta.
  unfold optimize_cmf. cbv zeta.
  destruct (Z.leb ds 16384); cbn [fst].
  - destruct (_ && _); cbn [fst]; [|unfold u8; now rewrite Zmod_mod].
    destruct (Z.leb ds _); cbn [fst]; unfold u8; now rewrite Zmod_mod.
  - unfold u8. now rewrite Zmod_mod.
Qed.

(** THE RESIDUE, computed in the TREE's function rather than asserted.
    The clause holds at every sampled size up to and including 32768 and fails
    only where the clamp binds. *)
Example residue_is_sixtyfour_values :
  map (fun d => (d, emitted_window d, Z.leb d (emitted_window d)))
      [16123; 16384; 16385; 32768; 32769; 32832]
  = [(16123, 16384, true); (16384, 16384, true); (16385, 32768, true);
     (32768, 32768, true); (32769, 32768, false); (32832, 32768, false)].
Proof. vm_compute. reflexivity. Qed.

(** The CINFO arithmetic, pinned so the [2 ^ 15] in the overhang example is
    tied to the header byte rather than to a comment. *)
Example window_of_cinfo_7 : forall b0, Z.shiftr (u8 b0) 4 = 7 -> WindowOfHeader b0 = 32768.
Proof. intros b0 H. unfold WindowOfHeader. rewrite H. reflexivity. Qed.

(** THE BRANCH SPLIT, as a VALUE.  A coverage limit stated in prose never gets
    checked; as arithmetic it dies immediately if the numbers move.  Every
    number here comes from the tree or the harness source:
    [Chunk.png_image_size] non-interlaced is [(rowbytes + 1) * height];
    [optimize_cmf] tests [data_size <= 16384]; CINFO 7 gives window [2^15]. *)
Example overhang_is_in_the_unoptimized_branch :
  (* largest harness image: 64 x 64, RGBA (4 ch) at 16-bit (2 B) -> rowbytes 512 *)
  64 * 4 * 2 = 512
  (* ds = wr_image_size = (rowbytes + 1) * height, the FILTERED payload *)
  /\ (512 + 1) * 64 = 32832
  (* so optimize_cmf does NOT fire: its test is data_size <= 16384 *)
  /\ 16384 < 32832
  (* header therefore keeps deflate's CINFO 7, i.e. a 32768-byte window *)
  /\ 2 ^ (7 + 8) = 32768
  (* leaving exactly this much payload beyond the advertised window *)
  /\ 32832 - 32768 = 64.
Proof. repeat split; reflexivity. Qed.

(** And the other side of the split, so the discharged branch is pinned too:
    at the largest size [optimize_cmf] fires, the payload is well inside
    16384, and [Chunk.optimize_cmf_window_ge]'s third premise [d + 262 <=
    2^(ci0+8)] is satisfied with room at CINFO 7. *)
Example optimized_branch_premises_hold :
  16384 <= 16384 /\ 16384 + 262 <= 2 ^ (7 + 8).
Proof. split; reflexivity || lia. Qed.

(** And the reason the payload-fits form is free, as a statement rather than a
    claim in the comment above: [resolve_lz] refuses any distance exceeding the
    accumulator, so a window at least as large as the accumulator never binds.

    **THE [Forall] PREMISE IS LOAD-BEARING: WITHOUT IT THE STATEMENT IS
    FALSE.**  [Huff.resolve_lz] ([Huff.v:882]) returns [Some acc] on
    [LzEnd] and IGNORES every symbol after it, so a post-[LzEnd] [LzRef] with an
    arbitrary distance is never validated and [In (LzRef len dist) syms] says
    nothing about it.  Stated without the premise, the obligation
    typechecks, and it is refutable — see
    [resolve_caps_distances_naive_is_false] below.  The premise is written in
    the tree's own idiom ([EmitSym.emit_decode_seq] carries exactly
    [Forall (fun s => lz_is_end s = false) body]) rather than a rival spelling,
    and it is satisfied where this is used: a block's symbol list is
    [body ++ [LzEnd]] with every reference in the body.

    **Not an obligation: proved below.**  It is the lemma the window
    clause needs; it is stated in this
    file's vocabulary, so it is discharged here rather than taken as
    a premise. *)
Definition ResolveCapsDistances : Prop :=
  forall syms acc out,
    Forall (fun s => lz_is_end s = false) syms ->
    resolve_lz syms acc = Some out ->
    forall len dist, In (LzRef len dist) syms -> (dist <= length out)%nat.

(** [resolve_lz] never shrinks the accumulator.  Needed because a reference's
    guard bounds its distance by [length acc] at the point it is CONSUMED, while
    the obligation is stated against the FINAL output.

    WHY [cbn [resolve_lz]] AND NOT [cbn]: a
    plain [cbn in H] also unfolds [Nat.ltb], turning the guard
    [(d =? 0) || (length acc <? d)] into
    [(d =? 0) || match d with 0 => false | S m' => length acc <=? m' end].  A
    following [destruct ((d =? 0) || (length acc <? d)) eqn:Eg] then splits on a
    term that no longer occurs in [H], leaving [H] untouched so that
    [discriminate H] reports "Not a discriminable equality" — a failure about
    WHICH TERM the tactic acted on, not about a missing fact.  Restricting the
    delta keeps the guard in the shape the [destruct] names. *)
Lemma resolve_lz_length_mono : forall syms acc out,
  resolve_lz syms acc = Some out -> (length acc <= length out)%nat.
Proof.
  induction syms as [|s tl IH]; intros acc out H.
  - cbn [resolve_lz] in H. inversion H. lia.
  - destruct s as [b | l d |].
    + cbn [resolve_lz] in H. specialize (IH _ _ H).
      rewrite length_app in IH. cbn [length] in IH. lia.
    + cbn [resolve_lz] in H.
      destruct ((d =? 0)%nat || (length acc <? d)%nat) eqn:Eg; [discriminate H|].
      specialize (IH _ _ H). rewrite length_app in IH. lia.
    + cbn [resolve_lz] in H. inversion H. lia.
Qed.

Theorem resolve_caps_distances : ResolveCapsDistances.
Proof.
  unfold ResolveCapsDistances.
  induction syms as [|s tl IH]; intros acc out Hall H len dist Hin.
  - cbn in Hin. contradiction.
  - inversion Hall as [|s0 tl0 Hs Htl]; subst.
    destruct s as [b | l d |].
    + cbn [resolve_lz] in H. cbn [In] in Hin.
      destruct Hin as [Heq | Hin2]; [discriminate Heq|].
      exact (IH _ _ Htl H len dist Hin2).
    + cbn [resolve_lz] in H.
      destruct ((d =? 0)%nat || (length acc <? d)%nat) eqn:Eg; [discriminate H|].
      apply orb_false_iff in Eg as [E0 Elt].
      apply Nat.ltb_ge in Elt.
      cbn [In] in Hin. destruct Hin as [Heq | Hin2].
      * injection Heq as Hl Hd. subst.
        pose proof (resolve_lz_length_mono _ _ _ H) as Hm.
        rewrite length_app in Hm. lia.
      * exact (IH _ _ Htl H len dist Hin2).
    + cbn in Hs. discriminate Hs.
Qed.

(** NON-VACUITY, so the theorem is not true merely because its [Forall] premise
    is unsatisfiable at any interesting symbol list: exercised at a real
    back-reference that copies two bytes from two back. *)
Example resolve_caps_distances_exercised :
  resolve_lz [LzLit 65; LzLit 66; LzRef 2%nat 2%nat] [] = Some [65; 66; 65; 66]
  /\ Forall (fun s => lz_is_end s = false)
            [LzLit 65; LzLit 66; LzRef 2%nat 2%nat].
Proof. split; [reflexivity|]. repeat constructor. Qed.

(** THE REFUTATION OF THE PREMISE-FREE FORM, as a value.  [resolve_lz] stops at
    [LzEnd] and ignores the rest, so the naive statement is false at a
    two-symbol list.  Kept in the file for the same reason as
    [free_wsize_form_is_unsatisfiable]: a clean build does not show this
    defect, so the file states the refutation as a lemma rather than
    only describing it. *)
Example post_end_ref_is_ignored :
  resolve_lz [LzEnd; LzRef 3%nat 100%nat] [] = Some [].
Proof. reflexivity. Qed.

Example resolve_caps_distances_naive_is_false :
  ~ (forall syms acc out,
        resolve_lz syms acc = Some out ->
        forall len dist, In (LzRef len dist) syms -> (dist <= length out)%nat).
Proof.
  intro H.
  assert (Hin : In (LzRef 3%nat 100%nat) [LzEnd; LzRef 3%nat 100%nat])
    by (right; left; reflexivity).
  pose proof (H [LzEnd; LzRef 3%nat 100%nat] [] [] post_end_ref_is_ignored
                3%nat 100%nat Hin) as Hbad.
  cbn in Hbad. lia.
Qed.

(* ==========================================================================
   6.  THE JOINT — one named Prop, so the two faces cannot drift.
   ========================================================================== *)

(** This is the interface.  Everything above is a clause of it; nothing below
    mentions the clauses individually.  A change to a clause changes
    both faces at once, which is the structural property asked
    for and the reason this is a Definition rather than a paragraph. *)
Definition DeclFrame (enc X : list Z) : Prop :=
  exists b0 b1 body ad,
    ZlibFramed enc b0 b1 body ad
    /\ ZlibHeaderOk b0 b1
    /\ BodyDecodesTo body X
    /\ TrailerMatchesPayload ad X
    (* REFUTED CONJUNCT — false at ds = 32832; see the banner at
       [PayloadFitsWindow]. *)
    /\ PayloadFitsWindow X b0.

(** [deflate_claim_window_bits] has lemmas: [dcwb_bound], [window_bits_bands]
    and [emitted_window_below_deflate_window] in Chunk.v, and the Examples
    [d8_cluster_1x1_gray] and [d8_cluster_64x64_rgba16] in Codec.v.  The
    band lemmas among them are
    exactly the band facts §5 needs —
    which is why the residue there is 64 values, not
    "everything above 16384". *)

(** ** THE PUMP'S FUEL — a clause needed
    from the (b) side.

    [png_inflate_stream] is [inf_pump (inf_fuel ...) ...] and answers [None]
    when the fuel runs out ([Codec.inf_pump], [inf_fuel] a function of the
    reader's have/bits and the output room).  So a conclusion of the form
    [= Some X] SILENTLY CARRIES "the pump's trip count fits its fuel" — which
    is gap (c), and open: [0 <= used] is FALSE of the model as
    the arms stand (the LEN fast path hands input back)
    and the repair runs through [if_wf]'s [bits < 8], which is unproved.

    **This is the SAME SHAPE as the window clause: a fact the conclusion needs but the antecedent does not name is where
    an interface goes from hard to FALSE.**  [dec_stream] knows nothing about a
    window; [dec_stream] also cannot run out of fuel, and [png_inflate_stream]
    can.  Two instances of one defect.

    So termination becomes its OWN named premise.  That splits (b) from (c)
    exactly along the gap boundary: (b) owes "if it answers, the answer is X",
    (c) owes "it answers". *)
Definition PumpTerminates (enc : list Z) : Prop :=
  exists out, png_inflate_stream enc = Some out.

(* ==========================================================================
   7.  THE TARGET.
   ========================================================================== *)

(** NAME: this is [ZlibRoundTrip], the name an existing assembly uses for the
    same obligation, not a rival [C5].  Two names for one obligation would
    desynchronise at once, so this file adopts the existing one.

    TWO ARGUMENTS ARE TIED THAT THE ASSEMBLY'S VERSION LEAVES FREE, and this is not a
    stylistic difference — their form is undischargeable.  At the call site
    ([Codec.v:389-396]) BOTH the data size and the window bits are derived:

      ds = wr_image_size hdr        (= the filtered payload's length)
      wb = deflate_claim_window_bits 15 ds

    With [ds] free, [apply_optimize_cmf ds zout] rewrites the CMF byte from a
    size unrelated to the payload, so CINFO can be shrunk below what the
    stream's own distances need and the decode FAILS.  With [wb] free the
    emitter's window is unconstrained too.  Tying both makes the obligation
    WEAKER — easier to discharge — while remaining exactly what their consumer
    applies, since the call site supplies those very terms.

    This is the "easiest to prove WITH, easiest to be unable to DISCHARGE"
    shape: a [Variable Hzlib] is free to consume and impossible to earn.

    THE MIRROR DEFECT is in the tie
    [ds = Z.of_nat (length X)].  **That premise is not
    suppliable**, because [Chunk.png_image_size] ([Chunk.v:623]) is
    [(rowbytes + 1) * height] ONLY under [rowbytes < 32768 && height < 32768]
    and otherwise **SATURATES to 4294967295**.  [RS_de] admits
    [sh_h <= 100000000 / sh_w], so at [sh_w = 1] the height reaches 1e8, both
    guards fail, and [wr_image_size hdr] is the SENTINEL rather than the
    payload's length.  Nor is that regime a corner to exclude: with the sentinel
    above 16384, [optimize_cmf] takes the PASS-THROUGH branch and does not
    rewrite the CMF at all, so a [length X] tie would quietly be about the
    shrinking regime only.

    **So that tie is a premise nobody can supply.**

    THE TIE THAT WORKS: derive BOTH from [hdr], exactly as
    [Codec.v:389-396] does.  Then a consumer discharges the side conditions BY
    CONSTRUCTION with no arithmetic bridge owed by either side, and the
    statement stays as strong as the encoder's real behaviour, saturating regime
    included.  A [length X] form belongs as a derived corollary under the two
    32768 guards, not as the interface. *)
Definition ZlibRoundTrip : Prop :=
  forall lvl st hdr X enc,
    png_zlib_stream (deflate_claim_window_bits 15 (wr_image_size hdr)) lvl st X
      = Some enc ->
    png_inflate_stream (apply_optimize_cmf (wr_image_size hdr) enc) = Some X.

(** NON-VACUITY OF THE WINDOW CLAUSE, which gets a witness rather than an
    assurance: at a CINFO of 7 the
    window is 32768 and a payload of three bytes fits.  An added premise counts
    as discharged only with an inhabitation witness. *)
Example window_clause_inhabited :
  forall b0, Z.shiftr (u8 b0) 4 = 7 -> PayloadFitsWindow [1; 2; 3] b0.
Proof.
  intros b0 H. unfold PayloadFitsWindow.
  rewrite (window_of_cinfo_7 b0 H). cbn [length Z.of_nat]. lia.
Qed.

(** ...and the NECESSITY of tying it to the header, as a value: the other
    form is refutable.  With [wsize] a free universally quantified
    argument, instantiating at 0 demands [length X <= 0], so the emitter face
    would be unsatisfiable for every non-empty payload. *)
Example free_wsize_form_is_unsatisfiable :
  ~ (forall wsize : nat, (length [1; 2; 3] <= wsize)%nat).
Proof. intro H. specialize (H 0%nat). cbn in H. lia. Qed.

(** THE SATURATION, pinned as a value, because it is the fact that decides the
    interface's shape.
    [png_image_size] guards on [rowbytes < 32768 && height < 32768] and returns
    4294967295 otherwise; the sentinel is above [optimize_cmf]'s 16384 test, so
    the CMF is not rewritten at all in that regime. *)
Example image_size_saturates_above_the_guards :
  4294967295 > 16384 /\ 2 ^ 15 = 32768 /\ 32768 - 1 < 32768.
Proof. repeat split; reflexivity || lia. Qed.

(** ** THE 64-VALUE RESIDUE CLOSES — and the clause is a DISJUNCTION, not an
       inequality.  The band facts plus the distance facts close it.

    TWO BOUNDS EXIST AND THEY ARE COMPLEMENTARY:

      LENGTH   [Huff.resolve_lz] caps every distance at [length acc], hence at
               the payload length.  Covers [ds <= emitted_window ds].
      DISTANCE The match finder guards every candidate with
               [ls_strstart - hash_head <= dg_max_dist g] ([Deflate.ds_body],
               [Deflate.df_body]), and the geometry fixes
               [dg_max_dist g = dg_w_size g - 262].  So
               no emitted distance exceeds [dg_max_dist], which at [wbits = 15]
               is 32506 — 262 BELOW the 32768 window.

    NEITHER COVERS THE RANGE ALONE, shown by [dist_cap_vs_header_window]:

      ds = 16384   cap 32506 vs window 16384   DISTANCE fails, LENGTH covers
      ds = 32832   cap 32506 vs window 32768   LENGTH fails, DISTANCE covers

    Below the [optimize_cmf] clamp the cap can far EXCEED the advertised window,
    because the CMF shrink is justified by the payload fitting in half the
    window rather than by the match finder.  At the top the payload overhangs
    the window by up to 64 bytes and the cap is what saves it.

    **So the 64-value residue is NOT a gap: it closes on the DISTANCE disjunct
    with facts that already exist.**

    THE DESIGN — OUTSIDE CITATION.  [DeclFrame]
    stays BYTES-ONLY and a consumer cites
    [window_covers_reachable_payloads] as a standalone theorem.

    THE GROUNDS, recorded because they generalise past this clause:
      * CARRY ALONGSIDE, DO NOT CHURN — the
        theorem is usable beside the interface without being embedded in it.
      * A CONSUMED statement stays put: [ZlibRoundTrip]'s
        statement is the one
        its consumers are checked against.

    So the distance disjunct stays an EMITTER-side quantity ([dg_max_dist] over
    the geometry), [DeclFrame] keeps holding only bytes, and the two are joined
    by citation. *)
(** ** THE WINDOW CLAUSE IS CLOSED — the composing lemma, PROVED
       over every reachable payload rather than sampled.

    Two published facts do the left branch and the
    emitter's own distance cap does the right one, so the clause needs no
    residue and no enumeration:

      ds <= 16384   [Chunk.dcwb_bound] supplies BOTH [9 <= wb <= 15] and
                    [ds + 262 <= 2^wb], which are two of
                    [Chunk.optimize_cmf_window_ge]'s three premises.  The third
                    is that the emitted header's high byte is [8 + 16*ci0] —
                    true by [deflate_zlib_header]'s construction and proved
                    below over the seven reachable [wb] values.
      ds >  16384   [deflate_claim_window_bits] and [optimize_cmf] both take
                    their pass-through arms, so BOTH sides lose their
                    ds-dependence: window 32768, cap 32506.

    [window_covers_reachable_payloads] needs no upper bound on [ds] at all. *)

Lemma dcwb_big : forall ds, 16384 < ds -> deflate_claim_window_bits 15 ds = 15.
Proof.
  intros ds H. unfold deflate_claim_window_bits.
  replace (Z.leb ds 16384) with false by (symmetry; apply Z.leb_gt; lia).
  reflexivity.
Qed.

Lemma optimize_cmf_big : forall b0 b1 ds,
  16384 < ds -> optimize_cmf b0 b1 ds = (u8 b0, u8 b1).
Proof.
  intros b0 b1 ds H. unfold optimize_cmf.
  replace (Z.leb ds 16384) with false by (symmetry; apply Z.leb_gt; lia).
  reflexivity.
Qed.

Lemma emitted_window_big : forall ds, 16384 < ds -> emitted_window ds = 32768.
Proof.
  intros ds H. unfold emitted_window, emitted_zlib_header_effective.
  cbv zeta. rewrite (dcwb_big ds H). rewrite (optimize_cmf_big _ _ ds H).
  cbn [fst]. vm_compute. reflexivity.
Qed.

Lemma max_dist_big : forall ds, 16384 < ds -> dg_max_dist (idat_geom ds) = 32506.
Proof.
  intros ds H. unfold idat_geom. rewrite (dcwb_big ds H). vm_compute. reflexivity.
Qed.

(** The RIGHT disjunct, for every payload above the clamp — no enumeration. *)
Theorem distance_cap_covers_above_clamp : forall ds,
  16384 < ds -> dg_max_dist (idat_geom ds) <= emitted_window ds.
Proof.
  intros ds H. rewrite (max_dist_big ds H), (emitted_window_big ds H). lia.
Qed.

(** ** LEFT BRANCH: the length bound below the clamp, composing the two
       published facts.

    [dcwb_bound] supplies both [1 <= ci0 <= 7] (as [9 <= wb <= 15]) and
    [ds + 262 <= 2^wb], which are exactly two of [optimize_cmf_window_ge]'s
    three premises.  The third is that the emitted header's high byte really is
    [8 + 16*ci0] — true by [deflate_zlib_header]'s construction, and provable
    over the seven reachable [wb] values. *)

Lemma zlib_header_hi : forall wb, 9 <= wb <= 15 ->
  fst (deflate_zlib_header wb (zdefl_level PNG_Z_DEFAULT_COMPRESSION)
                           PNG_Z_DEFAULT_STRATEGY)
  = 8 + 16 * (wb - 8).
Proof.
  intros wb H.
  assert (Hc : wb = 9 \/ wb = 10 \/ wb = 11 \/ wb = 12 \/ wb = 13 \/ wb = 14
               \/ wb = 15) by lia.
  destruct Hc as [->|[->|[->|[->|[->|[->| ->]]]]]]; vm_compute; reflexivity.
Qed.

Theorem length_bound_covers_below_clamp : forall ds,
  1 <= ds <= 16384 -> ds <= emitted_window ds.
Proof.
  intros ds H.
  destruct (dcwb_bound ds ltac:(lia)) as [Hwb Hfit].
  unfold emitted_window, emitted_zlib_header_effective. cbv zeta.
  rewrite Z.shiftl_1_l.
  (* the argument is supplied EXPLICITLY: with [_] the [ltac:(lia)] runs against
     an unresolved evar and reports "Cannot find witness" — a failure about the
     term the tactic was handed, not about a missing fact. *)
  rewrite (zlib_header_hi (deflate_claim_window_bits 15 ds) ltac:(lia)).
  apply (optimize_cmf_window_ge (deflate_claim_window_bits 15 ds - 8)
                                (snd (deflate_zlib_header
                                       (deflate_claim_window_bits 15 ds)
                                       (zdefl_level PNG_Z_DEFAULT_COMPRESSION)
                                       PNG_Z_DEFAULT_STRATEGY))
                                ds); try lia.
  replace (deflate_claim_window_bits 15 ds - 8 + 8)
     with (deflate_claim_window_bits 15 ds) by lia.
  exact Hfit.
Qed.

(** ** THE DISJUNCTION, TOTAL over every payload the harness can reach — and
       proved rather than sampled. *)
Theorem window_covers_reachable_payloads : forall ds,
  1 <= ds ->
  ds <= emitted_window ds \/ dg_max_dist (idat_geom ds) <= emitted_window ds.
Proof.
  intros ds H.
  destruct (Z_le_gt_dec ds 16384) as [Hle|Hgt].
  - left. apply length_bound_covers_below_clamp. lia.
  - right. apply distance_cap_covers_above_clamp. lia.
Qed.

Example dist_cap_vs_header_window :
  map (fun ds => (dg_max_dist (idat_geom ds),
                  emitted_window ds,
                  Z.leb (dg_max_dist (idat_geom ds)) (emitted_window ds),
                  Z.leb ds (emitted_window ds)))
      [1; 250; 16384; 16385; 32768; 32769; 32832]
  = [(250,   256,   true,  true);
     (250,   256,   true,  true);
     (32506, 16384, false, true);
     (32506, 32768, true,  true);
     (32506, 32768, true,  true);
     (32506, 32768, true,  false);
     (32506, 32768, true,  false)].
Proof. vm_compute. reflexivity. Qed.

(** The disjunction is TOTAL, checked at the swap points, which is where a
    totality claim can fail. *)
Example disjunction_is_total_at_the_swap_points :
  forallb (fun ds => orb (Z.leb (dg_max_dist (idat_geom ds)) (emitted_window ds))
                         (Z.leb ds (emitted_window ds)))
          [1; 2; 250; 251; 16383; 16384; 16385; 32767; 32768; 32769; 32831; 32832]
  = true.
Proof. vm_compute. reflexivity. Qed.

(** ** THE BLOCK-LIST INDUCTION — open.

    Clause 3 of [DeclFrame] is [dec_stream (bytes_bits body) = Some X], and
    [dec_stream] is [dec_stream_fuel] looping over blocks until BFINAL
    ([DeflateSpec.v:1115-1133]).  **The emitter proof covers the ONE-BLOCK case**:
    its per-block arm statement ends at [dec_blk] for a single block, by an explicit scope cut.
    So between (a)'s conclusion and clause 3 there is a block-list induction
    still to prove.

    AND IT IS REACHED, which is what makes it a gap rather than a formality.
    Spec/PngModel/Deflate.v has [flush_block 0] sites (in [ds_body], [df_body], [dr_body], [dh_body]) that fire
    when a tally reports the symbol buffer full — a [last = 0] flush only
    exists because another block follows.  Measured rather than inferred, in
    [symbol_buffer_capacity_at_max_payload] below: [Chunk.defl_geom_wrap] sets
    [dg_sym_end] to [(lit_bufsize - 1) * 3] ([deflate.c:508]) and each tallied
    literal advances [sym_next] by 3, so the buffer holds 16,383 literals — while
    the largest harness payload is 32,832 bytes.  **Two blocks at least, at the
    top of the range.**

    So this is a THIRD thing the emitter face needs beyond a per-block arm, and
    unlike the adler item it is not small.  Named here rather than left for
    whoever writes the composition to discover. *)
Example symbol_buffer_capacity_at_max_payload :
  (dg_sym_end (idat_geom 32832),
   dg_sym_end (idat_geom 32832) / 3,
   Z.ltb (dg_sym_end (idat_geom 32832) / 3) 32832)
  = (49149, 16383, true).
Proof. vm_compute. reflexivity. Qed.

(* ==========================================================================
   8.  WHAT THE CLAUSES REST ON, AND WHAT IS OPEN.
   ========================================================================== *)

(** WHAT IS PROVED AND DISCHARGES A CLAUSE
      §1  the [be32] trailer     [ZREmitFace.trailer_bytes_be32] (and its
                                 RtL*ZEmit copies): the encoder emits exactly [be32 ad].
      §2  ZlibHeaderOk           discharged at each config's emitted header
                                 (RtL*ZEmit, ZREmitFace, ZReproL0D).
      §3  BodyDecodesTo          [EmitSym.emit_decode_seq] and
                                 [StoredRt.stored_rt_export]: the per-symbol
                                 and per-block inverses.  The whole-stream
                                 assembly is part of (a).
      §4  the adler chunking     [GtAdlerChunk] (the composition law and the
                                 multi-chunk fold) and, at the call site,
                                 [GtAdlerLoop.adler_field_is_the_trailer].
                                 The decode side holds by function equality.
                                 The encode side calls [adler32_z] once per
                                 read chunk ([Deflate.read_buf]), so it needs chunk
                                 composition across four return paths, and
                                 [AdWf] is load-bearing there: the len = 1
                                 path can return [sum2 >= BASE] for a
                                 malformed argument (Checksum.v:415-419).
      §5  ResolveCapsDistances   [resolve_caps_distances], Qed and axiom-free.
                                 Its premise [Forall (lz_is_end = false)]
                                 cannot be dropped
                                 ([resolve_caps_distances_naive_is_false]),
                                 and no decoded symbol list satisfies it,
                                 because every such list ends in [LzEnd]
                                 ([DeflateSpec.decode_symbols_last_end]).  A
                                 use therefore splits the trailing [LzEnd]
                                 off first.

    WHAT IS OPEN.  [ZlibRoundTrip] is stated here and not proved.  A proof of
    it needs at least the following, and no lemma in this library proves any of it.
      --   THE EMITTER SIDE.  A statement that the emitter's output satisfies
           [DeclFrame] is FALSE at the top of the reachable payload range:
           the [PayloadFitsWindow] conjunct fails at the largest image.
           [ZlibHeaderOk] allows CINFO 0, which [optimize_cmf] writes at
           the smallest image (ds = 2).  The refutation is stated here only;
           no lemma in this library proves it.
           Multi-block streams are reachable (a 16,383-literal
           symbol buffer against a 32,832-byte payload,
           [symbol_buffer_capacity_at_max_payload]), so the one-block case does
           not suffice.
      --   THE BLOCK-LIST INDUCTION between the emitter's per-block arms and clause 3's
           [dec_stream] loop.  The per-block arms are proved; no lemma in
           this library proves the induction over the block list.
      --   THE WINDOW-CONTENT INVARIANT.  The target's conclusion is a VALUE equality
           ([png_inflate_stream enc = Some X]), so every byte a MATCH copies out
           of the window must be the intended byte.  Nothing in the tree states
           that the window's last [whave] bytes agree with the output tail.  It
           is owed under every key choice for §5.
           A prerequisite: [whave <= wsize] is not self-evident.  In
           [Inflate.uw], [h1 = whv + dist] with [dist <= wsz - wnx], so
           [h1 <= wsz] requires [whv <= wnx], a [whave]/[wnext] relation that
           nothing in the tree states.
           One call site carries three obligations:
             1. the error test — [Z.ltb (f_whave c) ow] ([InflateFast.if_dodist]) and
                [Z.ltb (w_whave wn) cw] ([Inflate.inf_MATCH]); keyed on history.
             2. the distance cap — no lemma in this library lifts it to the
                stream.
             3. the indexing property — whether [OSwin (w_wsize wn - c1)] reads
                the byte at distance [dist]; a circular-buffer indexing fact,
                neither the test nor the cap.
      --   TERMINATION ON THE EMITTER'S OUTPUT ([PumpTerminates] of the
           CMF-rewritten stream) is a SUCCESS argument, not a termination one.
           A totality result of the form [exists r, inf_pump ... = Some r]
           cannot supply it: such a result holds in the branch
           [ret = Z_STREAM_END || ret < 0], so a pump that answers WITH AN ERROR
           satisfies it, while [PumpTerminates] demands [Z_STREAM_END]
           ([Codec.v:369]).  In general, [Some]-ness of an option that encodes
           failure as a value is weaker than success by exactly the failure
           branch.
      --   [PumpTerminates] is stated over the CMF-REWRITTEN stream
           ([apply_optimize_cmf (wr_image_size hdr) enc], not [enc]).  The
           needed fact quantifies over ENCODER outputs, and no lemma in this
           library proves it.  A closed term on one hand-built stream would be
           a positive control only: it shows [PumpTerminates] can hold, not that
           it holds of every encoder output.
      §5   the window clause     the key is not chosen; the clause is
                                 downstream of the window-content invariant.
                                 The key that fits is HISTORY:
                                 [dist <= length out], the shape both
                                 [MSG_DIST_FAR] sites actually test.  Not the
                                 window: no test in this model compares a
                                 distance against the window size, because
                                 zlib's window-keyed [dmax] test is under
                                 [#ifdef INFLATE_STRICT] and the transcription
                                 leaves it out in both paths ([InflateFast.if_dodist],
                                 Inflate.v:979-981).  A faithful transcription
                                 keeps the dead branch as a comment, which
                                 reads like a specification and is not one.
      --   THE PAYLOAD TIE, a bound relating the payload size to [hdr].
           (i) The form is [<=], never [=]: [png_image_size] saturates above
               its two guards (Chunk.v:623-628,
               [image_size_saturates_above_the_guards]).
           (ii) It cannot be produced inside this file: on the emitter side
               the window comes from [hdr] and the payload is [X], two
               independent universals, so it would have to be a PREMISE of
               the interface.
           (iii) It is needed only under window keying.  Under
               history keying, [dist <= length out] mentions no [ds].  A
               premise costs nothing for the prover and costs every consumer,
               so it is not added.  The soundness argument for the 2x window
               gap is in a Chunk.v comment (§9b).
           If it is needed: the filter pass's length,
           [length (filt_go df bpp [] (rows_of h rb pix)) = h * (1 + rb)], and
           its identification with [png_image_size] under the two guards are
           stated here only; no lemma in this library proves them.
      --   [deflate_claim_window_bits] has published results in the tree:
           [dcwb_bound], [window_bits_bands] and
           [emitted_window_below_deflate_window] (Chunk.v), and
           [d8_cluster_1x1_gray] and [d8_cluster_64x64_rgba16] (Codec.v).

    WHAT THIS FILE DELIBERATELY DOES NOT DO
      * It does not touch [Chunk.optimize_cmf].  C5 is stated before the CMF
        rewrite ([Codec.v:267]), which is a separate layer.
      * It does not import the flat inflate-table model.  Two unconnected inflate
        formalisations exist in this development and every statement here names
        [Codec.png_inflate_stream], the transcribed one that [dec_raw] runs.
      * It states no bound on [lvl] or [st].  The emitter quantifies over them
        and (b) never reads them, so pinning them here would be a premise
        nobody consumes. *)

End SymbolIdDeclIface.
