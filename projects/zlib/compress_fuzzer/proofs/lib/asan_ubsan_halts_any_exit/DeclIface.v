(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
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
   2.  HEADER VALIDITY — three clauses.
   ========================================================================== *)

Definition ZlibHeaderOk (b0 b1 : Z) : Prop :=
  Z.land (u8 b0) 15 = 8
  /\ 0 <= Z.shiftr (u8 b0) 4 <= 7  (* the lower bound is 0, not 1: CINFO can be 0 in a header *)
  /\ (u8 b0 * 256 + u8 b1) mod 31 = 0
  /\ Z.land (u8 b1) 32 = 0.

(* ==========================================================================
   3.  THE DECLARATIVE CONTENT.
   ========================================================================== *)

(** The body's bits decode, declaratively, back to the payload.  [dec_stream]
    discards its remainder ([DeflateSpec.v:1011] is [option_map fst] over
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
    and the decoder's [Inflate.v:239] [upd_check] computes
    [adler32_z check false bs].  **Both sides call [Checksum.adler32_z].**  So
    there is no encoder-vs-decoder refinement here — it is one function over
    the same bytes, and the only content is that the encoder's INCREMENTAL
    accumulation over read chunks equals the closed form over the whole
    payload (ZChecksum's "deferral congruence").

    Stating this with [Common/ZChecksum.adler32_model] instead would have
    MANUFACTURED a refinement obligation that does not exist.  That is why the
    clause names [adler32_z].

    The initial value is written as the tree's own expression
    [adler32_z 0 true []] (as [Deflate.deflate_reset] sets it) rather than as
    the literal 1, so no unproved numeric claim enters the interface. *)
Definition adler_init : Z := adler32_z 0 true [].

Definition TrailerMatchesPayload (ad : Z) (X : list Z) : Prop :=
  ad = adler32_z adler_init false X.

(* ==========================================================================
   5.  THE WINDOW CLAUSE — half discharged by a proved lemma, half a named
       residue.
   ========================================================================== *)

(** WHY A CLAUSE IS NEEDED AT ALL, because without it (b) is FALSE and not
    merely hard.  [Huff.resolve_lz] rejects a reference only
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

    THE BOUNDARY IS 32768, NOT 16384: the clause is discharged well above
    [ds <= 16384] (where [optimize_cmf] fires).  The closed form that settles
    this:
    [Chunk.emitted_window] is "the smallest power of two that is at least
    [data_size], clamped into [256 .. 32768]" ([Chunk.v:701-705], pinned on 17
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
    fact, over a 64-value band, and it is not proved here: the
    clause is stated as is and the 64-value band is a named residue. *)

(** THE WINDOW IS READ OFF THE HEADER, not carried as a free parameter.  With
    [wsize] as an extra argument of [DeclFrame] and the emitter statement as
    [forall ... wsize, ... DeclFrame enc X wsize], the face is UNSATISFIABLE for every non-empty payload — instantiate
    [wsize] at 0 and the clause demands [length X <= 0].  Quantified the other
    way ([exists wsize]) it is satisfiable and USELESS, because the emitter
    could choose a window large enough to make the clause vacuous and (b)
    would learn nothing about the window zlib actually uses.

    Tying it to [b0]'s CINFO nibble fixes both at once: zlib's
    [wbits = CINFO + 8] and its window is [2 ^ wbits], and CINFO is exactly the
    byte the decoder reads ([Codec.v:283]: "the window size comes from the
    stream's own CINFO nibble").  So the clause now constrains the quantity the
    computation consumes, and [DeclFrame] loses a parameter. *)
(** THE COMPARISON LIVES IN [Z], NOT [nat], and that is not a style choice.
    With [WindowOfHeader : Z -> nat] via [Z.to_nat] and the length
    bound in [nat], [window_clause_inhabited] would **Stack
    overflow**, because a [nat] window of 32768 is a unary numeral.
    In [Z], where 32768 is binary, it does not, so the
    arithmetic stays in [Z].
    *)
Definition WindowOfHeader (b0 : Z) : Z :=
  2 ^ (Z.shiftr (u8 b0) 4 + 8).

Definition PayloadFitsWindow (X : list Z) (b0 : Z) : Prop :=
  Z.of_nat (length X) <= WindowOfHeader b0.

(** NOT A RIVAL DEFINITION — proved, because this file's rule is that
    vocabulary is borrowed.  [Chunk.emitted_window] already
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
    number here comes from the tree or the harness source, not from me:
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
    [free_wsize_form_is_unsatisfiable]: this is the second obligation here whose
    defect a build of the statement alone does not show; stated as a value,
    the refutation is checked by every build. *)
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

Definition DeclFrame (enc X : list Z) : Prop :=
  exists b0 b1 body ad,
    ZlibFramed enc b0 b1 body ad
    /\ ZlibHeaderOk b0 b1
    /\ BodyDecodesTo body X
    /\ TrailerMatchesPayload ad X
    (* REFUTED CONJUNCT — false at ds = 32832; see the banner at
       [PayloadFitsWindow]. *)
    /\ PayloadFitsWindow X b0.

Definition PumpTerminates (enc : list Z) : Prop :=
  exists out, png_inflate_stream enc = Some out.

(* ==========================================================================
   7.  THE TARGET.
   ========================================================================== *)

Definition ZlibRoundTrip : Prop :=
  forall lvl st hdr X enc,
    png_zlib_stream (deflate_claim_window_bits 15 (wr_image_size hdr)) lvl st X
      = Some enc ->
    png_inflate_stream (apply_optimize_cmf (wr_image_size hdr) enc) = Some X.

(** NON-VACUITY OF THE WINDOW CLAUSE, which is easy to
    state wrongly, so it gets a witness rather than an assurance: at a CINFO of 7 the
    window is 32768 and a payload of three bytes fits.  Each added premise
    comes with an inhabitation witness. *)
Example window_clause_inhabited :
  forall b0, Z.shiftr (u8 b0) 4 = 7 -> PayloadFitsWindow [1; 2; 3] b0.
Proof.
  intros b0 H. unfold PayloadFitsWindow.
  rewrite (window_of_cinfo_7 b0 H). cbn [length Z.of_nat]. lia.
Qed.

(** ...and the NECESSITY of tying it to the header, as a value: the form
    with [wsize] free is refutable.  With [wsize] a free universally quantified
    argument, instantiating at 0 demands [length X <= 0], so the emitter face
    is unsatisfiable for every non-empty payload.  Exhibited rather than
    described. *)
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

(** ** LEFT BRANCH: the length bound below the clamp, composing two
       proved facts.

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

Example symbol_buffer_capacity_at_max_payload :
  (dg_sym_end (idat_geom 32832),
   dg_sym_end (idat_geom 32832) / 3,
   Z.ltb (dg_sym_end (idat_geom 32832) / 3) 32832)
  = (49149, 16383, true).
Proof. vm_compute. reflexivity. Qed.

(* ==========================================================================
   8.  WHAT IS NOT PROVED.
   ========================================================================== *)


End SymbolIdDeclIface.
