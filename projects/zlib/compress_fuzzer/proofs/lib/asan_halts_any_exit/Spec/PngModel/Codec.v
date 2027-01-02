(* SPDX-License-Identifier: MIT *)
(** * Spec.PngModel.Codec — the seam: [encode_raw] / [decode_raw] as a [Codec].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.  This is the only file
    in [Spec/PngModel] that [Require Import]s the whole tree; everything
    below is composition, not new transcription.  Every C function it needs
    was transcribed in one of the model files and is called here by name.

    WHAT THIS FILE IS FOR.  [Spec/PngModel/Harness.v] transcribes the fuzz
    driver down to a three-field record

<<
      Record Codec := mkCodec { cd_enc; cd_dec; cd_front }
>>

    and proves everything the round-trip arm needs ([rt_viol_false],
    [rt_arm_collapses]) FROM that record plus [codec_wf] and
    [codec_ed_id].  What it does not have is an instance.  This file builds
    one — [PngCodec] — out of the real transcriptions, and discharges
    [codec_body] and [codec_front_wf] for it.  [codec_ed_id] is the
    round-trip research core and is deliberately NOT attempted here.

    THE ENCODE PIPELINE, and which model file holds each step
    (the C harness's encode_raw, [Harness.cd_enc]):

      pixels
        -> [rows_of]                       (this file: [pix + y*rb])
        -> [Filter.png_write_find_filter]  (filter model, [pngwutil.c:2548])
        -> [Deflate.deflate] via [defl_pump] at the geometry
           [Chunk.idat_zparams] pins        (deflate model + container model)
        -> [Chunk.encode_stream]            (container model: sig, IHDR,
           which applies [Chunk.optimize_cmf] and cuts IDAT at 8192)
        -> PNG bytes

    THE DECODE PIPELINE ([C harness] [decode_raw]):

      PNG bytes
        -> [Chunk.parse_png]                (container model)
        -> IHDR match + [Chunk.idat_stream] (container model)
        -> [Inflate.inflate_model] via [inf_pump]  (decoder model)
        -> [Filter.png_read_filter_row]     (filter model)
        -> pixels

    CHECKSUMS.  Both ends go through [Checksum.crc32_ref] (which
    [Chunk.crc32_bytes] is defined as) and [Checksum.adler32_z]; the
    braid identity [ChecksumThy.crc32_braid_eq] connects those to the
    braided loop the delivered binary actually runs.

    [cd_front] — the P3 front end — is §6: [png_check_IHDR], the
    pre-IHDR chunk scan, and [png_read_transform_info]'s
    post-transformation rowbytes arithmetic.  What §6 deliberately
    does NOT transcribe, and why that is sound, is stated there.

    NOTHING in this file is left unproved; there are no axioms,
    assumed constants or [Hypothesis]es. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel
  Require Import Base Checksum ChecksumThy Filter Chunk Inftrees ZBitsIn
                 ZBitsOut InflateFast Inflate Trees Deflate Harness.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Codec () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Codec=ihdr_ct_bd_okK47Corelib4Init9Datatypes4bool01C47Corelib4Init9Datatypes9andb_propC47Corelib4Init9Datatypes4andbC47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3eqbK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums8positive02C47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3ltbK47Corelib7Numbers7BinNums1Z01K47Corelib7Numbers7BinNums8positive01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk:CT_PALETTEC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk6CT_RGBC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk=CT_GRAY_ALPHAC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk<CT_RGB_ALPHAI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2or00C47Corelib4Init5Logic3iffC47Corelib7Classes9MorphismsDiff_impl_subrelationC46Stdlib4Bool4Bool<orb_true_iffC47Corelib7Classes9MorphismsBsubrelation_properC47Corelib7Classes9Morphisms:respectfulC47Corelib7Classes>Morphisms_Prop?or_iff_morphismC47Corelib7Program6Basics4implK47Corelib4Init9Datatypes4unit01C47Corelib7Classes9MorphismsFsubrelation_respectfulC47Corelib7Classes9Morphisms@subrelation_reflC47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes?RelationClasses=iff_ReflexiveC56Stdlib6ZArith6BinInt1Z6eqb_eqC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib4Init5Logic6or_indK47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02K47Corelib4Init9Datatypes4bool02C46Stdlib4Bool4Bool=negb_true_iffC46Stdlib4Bool4Bool=orb_false_iffC47Corelib7Classes>Morphisms_Prop@and_iff_morphismC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6ltb_geC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula06C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Codec8PostInfo00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5CodecGpng_read_transform_infoK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Codec8PostInfo01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk<png_rowbytesC47Corelib4Init5Logic8eq_ind_rC47Corelib4Init9Datatypes3sndI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C56Stdlib6ZArith6BinInt1Z3lorC47Corelib4Init9Datatypes3fstC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3divC47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_ind".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.
Local Open Scope bool_scope.

(** * §0  Cross-file consistency

    Thirteen files were written independently.  Where two
    of them transcribed the same C fact under different names, the fact is
    pinned here rather than assumed.  All of these are [reflexivity] or a four-way case
    split, so they cost nothing and they fail loudly if a model file
    drifts. *)

(** [Harness.v] names the PNG colour types after png.h's
    [PNG_COLOR_TYPE_*]; [Chunk.v] names them [CT_*] after its own §1.  Same
    five numbers.  (Note that [Inftrees.v]'s [CT_CODES]/[CT_LENS]/
    [CT_DISTS] are a DIFFERENT [CT_]: zlib's [codetype] enum.  No name
    collides, but the prefix is overloaded — read the qualifier.) *)
Lemma colour_type_names_agree :
  PNG_CT_GRAY = CT_GRAY /\ PNG_CT_RGB = CT_RGB /\ PNG_CT_PALETTE = CT_PALETTE
  /\ PNG_CT_GRAY_ALPHA = CT_GRAY_ALPHA /\ PNG_CT_RGB_ALPHA = CT_RGB_ALPHA.
Proof. repeat split; reflexivity. Qed.

(** [Harness.v]'s [channels_of] is the C harness's own switch;
    [Chunk.v]'s [ihdr_channels] is [pngwutil.c:681-750]'s validation table.
    Different C functions, and they must agree or [sh_total] and
    [wh_rowbytes] describe different buffers.  They do, on every shape the
    driver reaches. *)
Lemma channels_agree :
  forall ct bd, In ct ed_cts -> (bd = 8 \/ bd = 16) ->
    ihdr_channels ct bd = Some (channels_of ct).
Proof.
  intros ct bd Hct Hbd.
  unfold ed_cts, PNG_CT_GRAY, PNG_CT_RGB, PNG_CT_RGB_ALPHA,
         PNG_CT_GRAY_ALPHA in Hct; cbn [In] in Hct.
  destruct Hct as [<-|[<-|[<-|[<-|[]]]]]; destruct Hbd as [-> | ->]; reflexivity.
Qed.

(** [Chunk.v]'s [encode_do_filter] is the composition of the two functions
    [Filter.v] independently transcribed from the same [pngwutil.c] lines.
    [Chunk]'s copies are aliases, so this is [reflexivity] —
    which is exactly the point: there is one definition. *)
Lemma encode_do_filter_is_filter_lane : forall ct bd w h,
  encode_do_filter ct bd w h = png_start_row_filters (png_ihdr_do_filter ct bd) w h.
Proof. reflexivity. Qed.

(** The container's CRC is the checksum model's CRC is the braided loop the
    delivered binary runs, at every buffer alignment. *)
Lemma container_crc_is_binary_crc : forall crc align bs,
  bytes bs -> crc32_z_at crc align bs = crc32_bytes crc bs.
Proof. intros crc align bs H. now apply crc32_braid_eq. Qed.

(** The one place where [Filter.v]'s [smax] parameter earns its keep.

    [png_write_find_filter] instantiates [png_write_find_filter_at] at
    [PNG_SIZE_MAX = 2^64 - 1], the target's [(size_t)-1].  A differential
    checker extracted to OCaml cannot represent that (native [int] is 63
    bits) and must substitute a smaller sentinel; the lemma below says the
    substitution is EXACT, not an approximation, for every row this driver
    can form.

    [smax] is read at exactly two places ([pngwutil.c:2600-2604] and
    [:2570]): the overflow guard [smax / 128 <= row_bytes], and the initial
    [mins = smax - 256] used when the NONE candidate is not evaluated.  The
    guard agrees for any two sentinels above [128 * row_bytes], and the
    initial [mins] is not consulted at all when [PNG_FILTER_NONE] is in the
    filter set — which it always is here: bit 0x08 survives BOTH of
    [png_write_start_row]'s narrowing masks (0x1f and 0x2f), so
    [Z.land do_filter FB_NONE <> 0] on every encode. *)
Definition SMAX63 : Z := 4611686018427387903.   (* (1 lsl 62) - 1 *)

Lemma find_filter_smax_irrelevant :
  forall s1 s2 df bpp prev row,
    Z.of_nat (length row) < s1 / 128 -> Z.of_nat (length row) < s2 / 128 ->
    Z.land df FB_NONE <> 0 -> df <> FB_NONE ->
    png_write_find_filter_at s1 df bpp prev row
    = png_write_find_filter_at s2 df bpp prev row.
Proof.
  intros s1 s2 df bpp prev row H1 H2 Hn Hne.
  unfold png_write_find_filter_at; cbv zeta.
  rewrite (proj2 (Z.leb_gt _ _) H1), (proj2 (Z.leb_gt _ _) H2).
  cbn [negb].
  rewrite (proj2 (Z.eqb_neq _ _) Hn), (proj2 (Z.eqb_neq _ _) Hne).
  reflexivity.
Qed.

(** Hence, at the row sizes [encode_raw] reaches (at most
    [64 * 4 * 2 = 512] bytes), the 63-bit sentinel is the 64-bit one. *)
(* NB: the length bound is stated over [Z].  A [nat] literal this large is
   parsed as [Init.Nat.of_num_uint ...] (the abstract-large-number
   mechanism) and [lia] cannot see through it. *)
Corollary find_filter_smax63 : forall df bpp prev row,
  Z.of_nat (length row) <= 65536 -> Z.land df FB_NONE <> 0 -> df <> FB_NONE ->
  png_write_find_filter_at SMAX63 df bpp prev row
  = png_write_find_filter df bpp prev row.
Proof.
  intros df bpp prev row Hz Hn Hne.
  unfold png_write_find_filter.
  apply find_filter_smax_irrelevant; try assumption.
  - unfold SMAX63.
    change (4611686018427387903 / 128) with 36028797018963967. lia.
  - unfold PNG_SIZE_MAX.
    change (18446744073709551615 / 128) with 144115188075855871. lia.
Qed.

(** And the side condition really does hold on every encode: bit 0x08 is in
    both of [png_write_start_row]'s masks, so no narrowing can remove it. *)
Lemma start_row_keeps_none : forall ct bd w h,
  Z.land (start_row_do_filter (ihdr_do_filter ct bd) w h) FB_NONE <> 0.
Proof.
  intros ct bd w h.
  unfold start_row_do_filter, png_start_row_filters, ihdr_do_filter,
         png_ihdr_do_filter, FB_NONE, FB_ALL.
  destruct ((ct =? 3) || (bd <? 8)); cbn;
    destruct (h =? 1); destruct (w =? 1); cbn; discriminate.
Qed.

(** * §1  Rows

    The C harness's encode_raw ([Harness.cd_enc]) hands libpng
    [rows[y] = pix + y * rb], so the pixel buffer is exactly [h]
    consecutive [rb]-byte rows.  [rows_of] is that view; it is total, and a
    short [pix] simply yields short rows (which the length guards below
    reject before anything depends on it). *)

Fixpoint rows_of (n : nat) (rb : nat) (l : list Z) : list (list Z) :=
  match n with
  | O => []
  | S k => firstn rb l :: rows_of k rb (skipn rb l)
  end.

Lemma rows_of_length : forall n rb l, length (rows_of n rb l) = n.
Proof. induction n as [|n IH]; intros rb l; cbn; [reflexivity|now rewrite IH]. Qed.

(** * §2  The filter pass

    [png_write_row] ([pngwutil.c:2700-2770] via [png_write_find_filter]):
    for each row, pick a filter against the previous RAW row, emit the
    filter byte and the filtered bytes, then SWAP [row_buf] and [prev_row]
    ([pngwutil.c:2757-2765]) — so the next row's [prev] is this row's
    UNFILTERED bytes, not its filtered ones.  Row 0's [prev] is the
    [png_calloc]ed buffer, modelled by [[]] ([Filter.nthz_nil]). *)

Fixpoint filt_go (df bpp : Z) (prev : list Z) (rows : list (list Z)) : list Z :=
  match rows with
  | [] => []
  | r :: rs =>
      let fo := png_write_find_filter df bpp prev r in
      fst fo :: snd fo ++ filt_go df bpp r rs
  end.

(** The unfilter pass, [png_read_row] ([pngrutil.c:4130-4145]).  Same
    discipline in reverse: the decoded row becomes the next row's [prev].
    Fuel is the row count, read off [png_read_image]'s loop. *)
Fixpoint unfilt_go (n : nat) (bpp : Z) (rb : nat) (prev : list Z) (l : list Z)
  : list Z :=
  match n with
  | O => []
  | S k =>
      match l with
      | [] => []
      | f :: r =>
          let row := png_read_filter_row bpp f prev (firstn rb r) in
          row ++ unfilt_go k bpp rb row (skipn rb r)
      end
  end.

(** * §3  The deflate driver

    [png_compress_IDAT] ([pngwutil.c:930-1066]) is a refill loop: set
    [avail_out] to [PNG_ZBUF_SIZE], call [deflate], emit an IDAT and go
    round whenever the buffer filled exactly.  [Chunk.split_idat] already
    models the emission side (the cut is a pure length split), so what is
    left here is the pump.

    This is the loop a stream checker validated: 434 reconstructed
    zlib streams from the delivered binary, byte-identical from byte 2
    onwards (bytes 0-1 are [optimize_cmf]'s, applied by
    [Chunk.encode_stream]). *)

Fixpoint defl_pump (fuel : nat) (chunk flush : Z) (s : DSt) : Z * DSt :=
  match fuel with
  | O => (-98, s)
  | S f =>
      let s0 := setD_strm (setZ_availout chunk (d_strm s)) s in
      match deflate flush s0 with
      | DfUnmodelled => (-99, s)
      | DfRet code s1 =>
          if Z.eqb (zs_availout (d_strm s1)) 0 then defl_pump f chunk flush s1
          else (code, s1)
      end
  end.

(** Every continuing trip emits [chunk] output bytes, and deflate's output
    for [n] input bytes is bounded by [n] plus five bytes per stored block
    plus the header and trailer, so [n + 64] trips of an 8192-byte buffer
    is an over-approximation by three orders of magnitude.  [None] rather
    than a wrong answer if it ever binds. *)
Definition defl_fuel (input : list Z) : nat := (Z.to_nat (zlen input) + 64)%nat.

(** [png_deflate_claim] + the pump + [Z_FINISH], i.e. the whole zlib stream
    the encoder produces BEFORE [optimize_cmf] rewrites its first two
    bytes.  [memLevel] is 8 and [method] is 8 on every call this driver
    makes ([pngwrite.c:538-548]); [level] is passed raw as
    [PNG_Z_DEFAULT_COMPRESSION] because [Chunk.defl_init2] performs the
    [-1 -> 6] substitution itself ([deflate.c:400]). *)
Definition png_zlib_stream (windowBits level strategy : Z) (input : list Z)
  : option (list Z) :=
  match defl_new level 8 windowBits 8 strategy with
  | None => None
  | Some s0 =>
      let s1 := setD_strm (setZ_in input (d_strm s0)) s0 in
      let r  := defl_pump (defl_fuel input) PNG_ZBUF_SIZE Z_FINISH s1 in
      if Z.eqb (fst r) Z_STREAM_END
      then Some (zs_out (d_strm (snd r)))
      else None
  end.

(** * §4  The inflate driver

    [png_read_IDAT_data] / [png_inflate] ([pngrutil.c:544-586]) is the
    mirror image: a fresh [avail_out] window per call, until
    [Z_STREAM_END], an error, or no progress.

    [inflateInit2(strm, 0)] is what libpng asks for ([pngrutil.c:415]), so
    [wrap = 5] and the window size comes from the stream's own CINFO
    nibble — exactly the byte [Chunk.optimize_cmf] rewrote on the way out.
    That round trip through the header byte is the reason the two models
    have to meet here and not earlier. *)

(** A fresh [z_stream].  [inflateReset2] overwrites every field the model
    reads. *)
Definition z_fresh : Strm :=
  {| z_tin := 0; z_tout := 0; z_adler := 0; z_dtype := 0; z_msg := 0 |}.

(** The bytes [ZALLOC] leaves in a fresh [inflate_state] are unspecified
    ([inflate.c:190]; [Inflate.v]'s deviation 8).  Zeros are as good as any
    other choice because [inflateReset2]/[inflateResetKeep] and the mode
    machine write every field the model reads before it is read — the
    empirical form of that claim is the 28 716 boundary records
    checked against the binary. *)
Definition state_fresh : IState :=
  {| s_hdr := {| h_mode := M_HEAD; h_last := 0; h_wrap := 0; h_havedict := 0;
                 h_flags := 0; h_dmax := 0; h_check := 0; h_total := 0;
                 h_head := 0 |};
     s_win := {| w_wbits := 0; w_wsize := 0; w_whave := 0; w_wnext := 0;
                 w_alloc := false; w_win := zzero |};
     s_cur := {| u_length := 0; u_offset := 0; u_extra := 0; u_back := 0;
                 u_was := 0 |};
     s_tab := {| t_lencode := TRcodes 0; t_distcode := TRcodes 0;
                 t_lenbits := 0; t_distbits := 0; t_next := 0;
                 t_codes := tnone; t_sane := 0 |};
     s_bld := {| b_ncode := 0; b_nlen := 0; b_ndist := 0; b_have := 0;
                 b_lens := zzero; b_work := zzero |};
     s_hold := 0; s_bits := 0 |}.

(** One [inflate] call over a list-shaped input and a fresh output window.
    Returns the code, how many input bytes were consumed, the two updated
    states, and the produced bytes. *)
Definition inf_call (s : IState) (z : Strm) (inb : list Z) (avail_out : Z)
  : option (Z * Z * IState * Strm * list Z) :=
  match inflate_model {| g_st := s; g_state_null := false; g_z := z;
                         g_inbuf := zlist inb; g_next_in := 0;
                         g_avail_in := zlen inb; g_in_null := false;
                         g_outbuf := zzero; g_next_out := 0;
                         g_avail_out := avail_out; g_out_null := false;
                         g_flush := Z_NO_FLUSH; g_walloc := true;
                         g_wfresh := zzero |} with
  | None => None
  | Some r =>
      let q := r_q r in
      Some (r_ret r, zlen inb - br_have (q_br q),
            q_st q, q_z q, ob_slice (q_ob q) 0 (o_put (q_ob q)))
  end.

Fixpoint inf_pump (f : nat) (s : IState) (z : Strm) (inp : list Z)
                  (chunk : Z) (acc : list Z) : option (Z * list Z) :=
  match f with
  | O => None
  | S k =>
      match inf_call s z inp chunk with
      | None => None
      | Some (ret, used, s', z', out) =>
          let acc' := acc ++ out in
          if Z.eqb ret Z_STREAM_END || Z.ltb ret 0 then Some (ret, acc')
          else if Z.eqb used 0 && Nat.eqb (length out) 0 then Some (ret, acc')
          else inf_pump k s' z' (skipn (Z.to_nat used) inp) chunk acc'
      end
  end.

(** Every continuing trip either consumes an input byte or produces an
    output byte, so [8 * |input| + 64] trips is an over-approximation. *)
Definition inf_fuel (inp : list Z) : nat := (8 * Z.to_nat (zlen inp) + 64)%nat.

(** The whole decompression, as [png_read_IDAT_data] performs it.  [None]
    unless the stream ends cleanly at [Z_STREAM_END] — which is what the
    read side requires, since [decode_raw] does not set
    [png_set_crc_action] and a zlib error is a [png_error]
    ([pngrutil.c:576-583]).

    [chunk] is [PNG_INFLATE_BUF_SIZE]; the produced bytes do not depend on
    it (it only splits the calls), but it is the value libpng uses. *)
Definition png_inflate_stream (inp : list Z) : option (list Z) :=
  match inflateInit2 z_fresh state_fresh 0 with
  | None => None
  | Some (z, s) =>
      match inf_pump (inf_fuel inp) s z inp PNG_INFLATE_BUF_SIZE [] with
      | None => None
      | Some (ret, out) => if Z.eqb ret Z_STREAM_END then Some out else None
      end
  end.

(** * §5  [encode_raw] and [decode_raw] *)

(** [C harness].  [None] is the C's [return 0]: a
    [png_create_*] failure or a [png_error] caught by its [setjmp]
    (the only reachable one on this path is [png_write_IHDR]'s
    colour-type/bit-depth rejection — "rows oom" and "sink oom" are
    allocation refusals, which E2 puts outside this function). *)
Definition enc_raw (pix : list Z) (s : Shape) : option (list Z) :=
  match png_write_IHDR (sh_w s) (sh_h s) (sh_bd s) (sh_ct s)
                       PNG_COMPRESSION_TYPE_BASE PNG_FILTER_TYPE_BASE
                       PNG_INTERLACE_NONE with
  | None => None
  | Some (hdr, _) =>
      (* [png_write_start_row] ([pngwutil.c:1929-1943]) narrows the filter
         set BEFORE [png_deflate_claim] reads it. *)
      let df   := start_row_do_filter (wh_do_filter hdr) (sh_w s) (sh_h s) in
      (* [pngwutil.c:1919] [png_ptr->bpp = (pixel_depth + 7) >> 3]. *)
      let bpp  := (wh_pixel_depth hdr + 7) / 8 in
      let rows := rows_of (Z.to_nat (sh_h s)) (Z.to_nat (wh_rowbytes hdr)) pix in
      let ds   := wr_image_size hdr in
      let wb   := deflate_claim_window_bits 15 ds in
      let st   := idat_strategy false PNG_Z_DEFAULT_STRATEGY df in
      match png_zlib_stream wb PNG_Z_DEFAULT_COMPRESSION st
                            (filt_go df bpp [] rows) with
      | None => None
      | Some zout =>
          encode_stream (sh_w s) (sh_h s) (sh_bd s) (sh_ct s)
                        PNG_INTERLACE_NONE zout
      end
  end.

(** The IHDR payload of a parsed chunk list, as [png_get_IHDR] would report
    it: [(w, h, bd, ct, comp, filt, interlace)].  [None] unless the first
    chunk really is a 13-byte IHDR. *)
Definition read_ihdr (cs : list PChunk) : option (Z * Z * Z * Z * Z * Z * Z) :=
  match cs with
  | [] => None
  | c :: _ =>
      if negb (zlist_beq (pc_type c) ty_IHDR) then None
      else if negb (Nat.eqb (length (pc_data c)) 13) then None
      else
        let d := pc_data c in
        Some (be32_at d, be32_at (skipn 4 d),
              nthz d 8, nthz d 9, nthz d 10, nthz d 11, nthz d 12)
  end.

(** Every chunk's CRC checks out.  [decode_raw] does NOT call
    [png_set_crc_action], so [png_ptr->flags] is 0, [need_crc] is 1 for
    every critical chunk, and a mismatch is a hard [png_chunk_error]
    ([pngrutil.c:230-283]) — i.e. a [longjmp] out, i.e. [return 0]. *)
Definition all_crcs_ok (cs : list PChunk) : bool := forallb chunk_crc_ok cs.

(** [C harness].  [Some pix] is [return 1]; [None] is the clean
    [return 0] — the IHDR/rowbytes mismatch, or a
    [png_error] that is not an allocation failure. *)
Definition dec_raw (enc : list Z) (s : Shape) : option (list Z) :=
  match parse_png enc with
  | None => None
  | Some cs =>
      if negb (all_crcs_ok cs) then None else
      match read_ihdr cs with
      | None => None
      | Some (w, h, bd, ct, comp, filt, il) =>
          (* [png_get_IHDR] fails for an out-of-range IHDR; the next test
             is the four-way shape test. *)
          if negb ((w =? sh_w s) && (h =? sh_h s)
                   && (bd =? sh_bd s) && (ct =? sh_ct s)
                   && (comp =? 0) && (filt =? 0)
                   && (il =? PNG_INTERLACE_NONE)) then None
          else match ihdr_channels ct bd with
          | None => None
          | Some ch =>
              let pd  := bd * ch in
              let rb  := png_rowbytes pd w in
              let bpp := (pd + 7) / 8 in
              (* [if (rb * h != outsz) goto done]. *)
              if negb (rb * h =? sh_total s) then None
              else match png_inflate_stream (idat_stream cs) with
              | None => None
              | Some raw =>
                  (* every row is one filter byte plus [rb] data bytes *)
                  if negb (zlen raw =? h * (1 + rb)) then None
                  else Some (unfilt_go (Z.to_nat h) bpp (Z.to_nat rb) [] raw)
              end
          end
      end
  end.

(** * §6  [cd_front] — [roundtrip_decode_encode]'s front end

    [C harness].  P3 decodes an ARBITRARY input PNG to
    canonical RGBA8 and round-trips those pixels.  Between [png_read_info]
    and [png_read_image] it installs five
    transformations and then asks libpng what shape the rows now have:

<<
      png_read_info(p, info);
      if (!png_get_IHDR(p, info, &w, &h, ...)) goto done;
      if (!w || !h || h > 100000000u / w) goto done;
      png_set_expand(p);                    /* pngrtran.c: 868 */
      png_set_scale_16(p);                  /* pngrtran.c: 183 */
      png_set_gray_to_rgb(p);               /* pngrtran.c: 951 */
      png_set_add_alpha(p, 0xffff, PNG_FILLER_AFTER);
                                            /* pngtrans.c: 205 */
      png_set_interlace_handling(p);        /* pngtrans.c:  99 */
      png_read_update_info(p, info);        /* pngread.c:1116  */
      size_t rb = png_get_rowbytes(p, info);
      if (rb != (size_t)w * 4) goto done;
      ... png_read_image(p, rows);
      assert_roundtrip(p1, w, h, 8, PNG_COLOR_TYPE_RGB_ALPHA, 0, 1);
>>

    WHAT THIS SECTION IS, AND WHAT IT DELIBERATELY IS NOT.  It is NOT a
    transcription of [pngrtran.c]'s PIXEL transforms ([png_do_expand],
    [png_do_scale_16_to_8], [png_do_gray_to_rgb], [png_do_read_filler]),
    nor of read-side Adam7 de-interlacing, and it does not need to be.
    [Harness.codec_ed_id] — the one obligation the round-trip arm leaves
    open — is universally quantified over the pixel buffer, and
    [Harness.codec_front_wf] — the one obligation [cd_front] owes — asks
    only for [RS_de s] and [length pix = sh_total s].  So the only thing
    [cd_front] has to get right is the SHAPE and the BUFFER LENGTH that
    [png_read_update_info] reports.  That is [png_read_transform_info]
    ([pngrtran.c:1936-2130]): pure arithmetic on the IHDR fields plus
    [num_trans], transcribed in full in §6.4.

    THE RESULT, in one line: for every IHDR that [png_check_IHDR] accepts,
    the post-transformation row is 8-bit RGBA — [color_type = 6],
    [bit_depth = 8], [channels = 4], [pixel_depth = 32],
    [rowbytes = 4 * width] — INDEPENDENT of the input colour type, bit
    depth, tRNS presence and interlace method ([p3_post_is_rgba8]).  Three
    consequences, all recorded below: the [rb != 4*w] guard is DEAD
    ([front_rowbytes_guard_dead]); the shape [cd_front] must report is
    always [mkShape w h 8 6] at the IHDR's OWN [w] and [h]; and only Adam7
    GEOMETRY can matter, never Adam7 round-trip, because
    [png_set_interlace_handling] makes [png_read_image] hand back the full
    de-interlaced [w * h] image ([adam7_partitions_image]).  That is scope
    decision D9, discharged rather than assumed.

    WHAT THIS REPLACED.  The previous [front_raw] returned [Some] only on
    the sub-domain where all five transformations are provably the
    identity — non-interlaced 8-bit RGBA — and [None] everywhere else.
    That was an UNDER-approximation of [rt_viol], the opposite direction
    from the allocation-refusal argument in [Harness.v]'s header: on a real
    PNG the binary ran a comparison where the model declined, so a
    machine-level walk met an unprovable obligation.  The domain below is
    an OVER-approximation, which is the direction both routes need
    ([Harness.rt_viol_false] holds for any [codec_wf] codec, so a [Some]
    the binary would not have produced still collapses the arm).

    WHERE THE OVER-APPROXIMATION LIES, exactly.  [front_shape] returns
    [Some] as soon as the signature, the IHDR chunk and the area
    guard are satisfied.  It therefore ALSO accepts inputs the binary
    rejects LATER, in four places this file does not model:

      - a colour-type-3 image with no PLTE before the first IDAT
        ([pngread.c] [png_read_info]'s IDAT arm, "Missing PLTE before
        IDAT");
      - [png_read_update_info] -> [png_read_start_row]'s two big-row-buffer
        allocations, which [limited_malloc] refuses above
        [PNG_USER_CHUNK_MALLOC_MAX = 8000000] bytes (reachable only at
        [max_pixel_depth = 64] and [width >= 999993]);
      - anything [png_read_image] rejects: a broken zlib stream, too few
        or too many decompressed bytes, a bad adaptive filter byte;
      - a truncated or malformed chunk AFTER the IHDR.

    All four are the safe direction.  Nothing below declines an input the
    binary accepts (see the validation note at the end of the section).

    WHAT IS FAITHFULLY MODELLED AND WAS NOT BEFORE: [png_check_IHDR]'s
    twelve rejections including libpng's [PNG_USER_WIDTH_MAX] /
    [PNG_USER_HEIGHT_MAX] of 1000000 (which fire long before the area
    guard); the fact that P3 never calls [png_read_end], so a file with NO
    IEND AT ALL still decodes (which is why this section does NOT go
    through [Chunk.parse_png], whose [read_chunks] stops at IEND and fails
    without one); [png_set_crc_action(PNG_CRC_QUIET_USE)], so a wrong CRC
    on any chunk is ignored (which is why there is no [all_crcs_ok] here
    either); and leading UNKNOWN ANCILLARY chunks before the IHDR, which
    [png_handle_unknown] skips silently while all nineteen of libpng's own
    pre-IDAT handlers [png_chunk_error] with "missing IHDR". *)

(** ** §6.1  Reading the IHDR the way [png_read_info] does

    [decode_raw] can afford [Chunk.parse_png]: it only ever sees streams
    this encoder produced, which are signature + IHDR + IDAT* + IEND with
    correct CRCs.  P3 cannot: its input is arbitrary fuzz bytes, it sets
    [PNG_CRC_QUIET_USE], and it never calls [png_read_end].  So the front
    end gets its own reader, which stops the moment it has the IHDR. *)

(** [pngrutil.c:96-107].  [png_get_uint_31] is [png_get_uint_32] plus a
    [png_error] when the top bit is set.  The four bytes are a [png_byte
    buf[4]] in the C; the model's [list Z] carries no byte hypothesis, so
    the transcription applies [Base.u8] at the cast — the tree's rule for
    every C cast.  On a genuine byte list this is [Chunk.get_uint_31]
    ([rd_uint_31_bytes]). *)
Definition rd_uint_31 (l : list Z) : option Z :=
  let v := be32_of (u8 (nthz l 0)) (u8 (nthz l 1))
                   (u8 (nthz l 2)) (u8 (nthz l 3)) in
  if PNG_UINT_31_MAX <? v then None else Some v.

Lemma u8_range : forall x, 0 <= u8 x <= 255.
Proof. intro x. unfold u8. pose proof (Z.mod_pos_bound x 256). lia. Qed.

Lemma rd_uint_31_range :
  forall l v, rd_uint_31 l = Some v -> 0 <= v <= PNG_UINT_31_MAX.
Proof.
  intros l v H. unfold rd_uint_31 in H.
  destruct (PNG_UINT_31_MAX <? _) eqn:E; [discriminate|].
  injection H as <-. rewrite Z.ltb_ge in E. split; [|exact E].
  unfold be32_of.
  pose proof (u8_range (nthz l 0)); pose proof (u8_range (nthz l 1));
  pose proof (u8_range (nthz l 2)); pose proof (u8_range (nthz l 3)).
  lia.
Qed.

Lemma rd_uint_31_bytes : forall l,
  (forall i, (i < 4)%nat -> 0 <= nth i l 0 < 256) ->
  rd_uint_31 l = get_uint_31 l.
Proof.
  intros l H. unfold rd_uint_31, get_uint_31, be32_at, be32_of, nthz, u8.
  cbn [Z.ltb Z.to_nat].
  rewrite !Zmod_small by (apply H; lia). reflexivity.
Qed.

(** [pngpriv.h:626-627].  [PNG_CHUNK_ANCILLARY] is bit 5 of the first type
    byte, i.e. "the first letter is lower case". *)
Definition chunk_ancillary (ty : list Z) : bool :=
  negb (Z.land (u8 (nthz ty 0)) 32 =? 0).

(** The eighteen ancillary chunk types [png_read_info] dispatches by name
    ([pngread.c:790-880]).  Every one of their handlers opens with
    [if ((png_ptr->mode & PNG_HAVE_IHDR) == 0) png_chunk_error(png_ptr,
    "missing IHDR")] — nineteen occurrences in [pngrutil.c] counting
    [png_handle_PLTE] — so none of them can appear BEFORE the IHDR.  Only
    a chunk that falls through to [png_handle_unknown] can, and only if it
    is ancillary ([pngrutil.c]'s closing "unhandled critical chunk"). *)
Definition known_ancillary : list (list Z) :=
  [ [98;75;71;68]   (* bKGD *) ; [99;72;82;77]   (* cHRM *)
  ; [101;88;73;102] (* eXIf *) ; [103;65;77;65]  (* gAMA *)
  ; [104;73;83;84]  (* hIST *) ; [111;70;70;115] (* oFFs *)
  ; [112;67;65;76]  (* pCAL *) ; [115;67;65;76]  (* sCAL *)
  ; [112;72;89;115] (* pHYs *) ; [115;66;73;84]  (* sBIT *)
  ; [115;82;71;66]  (* sRGB *) ; [105;67;67;80]  (* iCCP *)
  ; [115;80;76;84]  (* sPLT *) ; [116;69;88;116] (* tEXt *)
  ; [116;73;77;69]  (* tIME *) ; [116;82;78;83]  (* tRNS *)
  ; [122;84;88;116] (* zTXt *) ; [105;84;88;116] (* iTXt *) ].

Definition is_known_ancillary (ty : list Z) : bool :=
  existsb (zlist_beq ty) known_ancillary.

(** NOT a guard, and this cost a differential round to establish.
    [png_read_chunk_header] ends with [png_check_chunk_length]
    ([pngrutil.c:3152-3189]), which for every chunk but IDAT compares the
    length against [png_ptr->user_chunk_malloc_max] — seeded from
    [PNG_USER_CHUNK_MALLOC_MAX = 8000000] in [pnglibconf.h] — and, when it
    is exceeded, calls **[png_benign_error]**, not [png_chunk_error]
    ([pngrutil.c:3188]).  [png_create_read_struct_2] sets
    [PNG_FLAG_BENIGN_ERRORS_WARN] ([pngread.c:61]), so on a READ struct a
    benign error is a [png_chunk_warning] and the parse CONTINUES
    ([pngerror.c:362-375]).  The delivered binary confirms it: a leading
    unknown ancillary chunk declaring 8000001 bytes of payload, with the
    payload actually present, decodes to completion and only warns
    ("chunk data is too large").  A guard here would have DECLINED an input
    the binary accepts — the one direction that is not allowed. *)

(** One leading chunk that [png_handle_unknown] skips: header (8 bytes) +
    payload + CRC (4 bytes), all of which [png_crc_finish] reads, so a
    truncation anywhere in them is a "read past end" [png_error].  [None]
    means "this chunk is not skippable" — either it is the IHDR, or it is
    something that errors, and either way the scan stops here. *)
Definition skip_unknown (l : list Z) : option (list Z) :=
  if Nat.ltb (length l) 8 then None
  else match rd_uint_31 l with
       | None => None
       | Some len =>
           let ty := firstn 4 (skipn 4 l) in
           if negb (chunk_name_ok ty) then None
           else if negb (chunk_ancillary ty) then None
           else if is_known_ancillary ty then None
           else
             let r := skipn 8 l in
             if Nat.ltb (length r) (Z.to_nat len + 4) then None
             else Some (skipn (Z.to_nat len + 4) r)
       end.

(** Fuel is the byte length; every trip consumes at least 12 bytes, so it
    never binds — the same discipline as [Chunk.read_chunks]. *)
Fixpoint pre_ihdr (fuel : nat) (l : list Z) : list Z :=
  match fuel with
  | O => l
  | S f => match skip_unknown l with
           | None => l
           | Some r => pre_ihdr f r
           end
  end.

(** [pngrutil.c:837-908] [png_handle_IHDR], reached from [pngread.c]'s
    [png_read_info] loop.  [png_read_chunk_header] reads eight bytes and
    runs [png_get_uint_31] over the length and [png_check_chunk_name] over
    the type; [png_handle_IHDR] then demands [length == 13]
    ([pngrutil.c:849]), [png_crc_read]s the thirteen payload bytes and
    [png_crc_finish]es over the four CRC bytes.  So 17 bytes must follow
    the header or the read is short.  P3 hands libpng [data + 8]
    ([C harness]) with [png_set_sig_bytes(p, 8)], so the
    chunk stream starts at offset 8 of the fuzz input. *)
Definition rd_ihdr (d : list Z) : option (Z * Z * Z * Z * Z * Z * Z) :=
  let l := pre_ihdr (length d) (skipn 8 d) in
  if Nat.ltb (length l) 8 then None
  else match rd_uint_31 l with
       | None => None
       | Some len =>
           if negb (zlist_beq (firstn 4 (skipn 4 l)) ty_IHDR) then None
           else if negb (len =? 13) then None
           else
             let p := skipn 8 l in
             if Nat.ltb (length p) 17 then None
             else match rd_uint_31 p, rd_uint_31 (skipn 4 p) with
                  | Some w, Some h =>
                      Some (w, h, u8 (nthz p 8), u8 (nthz p 9),
                            u8 (nthz p 10), u8 (nthz p 11), u8 (nthz p 12))
                  | _, _ => None
                  end
       end.

Lemma rd_ihdr_range : forall d w h bd ct comp filt il,
  rd_ihdr d = Some (w, h, bd, ct, comp, filt, il) ->
  0 <= w <= PNG_UINT_31_MAX /\ 0 <= h <= PNG_UINT_31_MAX.
Proof.
  intros d w h bd ct comp filt il H. unfold rd_ihdr in H.
  destruct (Nat.ltb _ 8); [discriminate|].
  destruct (rd_uint_31 _) as [len|]; [|discriminate].
  destruct (negb (zlist_beq _ _)); [discriminate|].
  destruct (negb (len =? 13)); [discriminate|].
  destruct (Nat.ltb _ 17); [discriminate|].
  destruct (rd_uint_31 (skipn 8 _)) as [w0|] eqn:Ew; [|discriminate].
  destruct (rd_uint_31 (skipn 4 _)) as [h0|] eqn:Eh; [|discriminate].
  injection H as <- <- _ _ _ _ _.
  split; [eapply rd_uint_31_range, Ew | eapply rd_uint_31_range, Eh].
Qed.

(** ** §6.2  [png_check_IHDR] — [png.c:2515-2668]

    Called twice on this path: from [png_set_IHDR] ([pngset.c:264], at the
    end of [png_handle_IHDR]) and again from [png_get_IHDR]
    ([pngget.c:872], i.e. [C harness]).  Each failing test raises a
    [png_warning] and sets [error]; a single [png_error "Invalid IHDR
    data"] at the end turns any of them into a [longjmp].  The harness's
    warning hook does not longjmp, so only [error] matters. *)

Definition PNG_COLOR_MASK_PALETTE : Z := 1.   (* png.h:662 *)
Definition PNG_COLOR_MASK_COLOR   : Z := 2.   (* png.h:663 *)
Definition PNG_COLOR_MASK_ALPHA   : Z := 4.   (* png.h:664 *)
Definition PNG_INTERLACE_LAST     : Z := 2.   (* png.h:688 *)

(** [png.c:2540-2547].  The C is
<<
      if (((width + 7) & ~(png_alloc_size_t)7) >
          ((((PNG_SIZE_MAX - 48) - 1) / 8) - 1))
>>
    [& ~(png_alloc_size_t)7] clears the low three bits of a nonnegative
    value, i.e. it is [8 * ((width + 7) / 8)]; the transcription uses the
    division form for the same reason [Chunk.be32] uses division for [>>]
    — it keeps the arithmetic inside [lia]'s fragment.  [width] here is
    [png_get_uint_31]'s output, so [0 <= width < 2^31] and the rewriting is
    exact. *)
Definition png_row_size_limit : Z := (PNG_SIZE_MAX - 48 - 1) / 8 - 1.

Definition width_arch_ok (w : Z) : bool :=
  negb (png_row_size_limit <? 8 * ((w + 7) / 8)).

(** On a 64-bit target the limit is 2305843009213693944, so this test can
    never fire below [PNG_USER_WIDTH_MAX]: it is DEAD. *)
Lemma width_arch_ok_dead :
  forall w, 0 <= w <= PNG_USER_WIDTH_MAX -> width_arch_ok w = true.
Proof.
  intros w Hw. unfold PNG_USER_WIDTH_MAX in Hw.
  unfold width_arch_ok. apply negb_true_iff, Z.ltb_ge.
  assert (Hlim : png_row_size_limit = 2305843009213693944)
    by (vm_compute; reflexivity).
  rewrite Hlim.
  pose proof (Z.mul_div_le (w + 7) 8 ltac:(lia)) as Hle. lia.
Qed.

(** The colour-type x bit-depth part, kept separate because §6.4's theorem
    is exactly a case analysis over it ([png.c:2595-2615]). *)
Definition ihdr_ct_bd_ok (ct bd : Z) : bool :=
  (* :2595 invalid bit depth *)
  ((bd =? 1) || (bd =? 2) || (bd =? 4) || (bd =? 8) || (bd =? 16))
  (* :2602 invalid colour type *)
  && negb ((ct <? 0) || (ct =? 1) || (ct =? 5) || (6 <? ct))
  (* :2609 invalid colour-type/bit-depth combination *)
  && negb (((ct =? CT_PALETTE) && (8 <? bd))
           || (((ct =? CT_RGB) || (ct =? CT_GRAY_ALPHA) || (ct =? CT_RGB_ALPHA))
               && (bd <? 8))).

Definition png_check_IHDR_ok (w h bd ct il comp filt : Z) : bool :=
  (* :2521 / :2527 / :2540 / :2565 — the four width tests *)
  negb (w =? 0)
  && negb (PNG_UINT_31_MAX <? w)
  && width_arch_ok w
  && negb (PNG_USER_WIDTH_MAX <? w)
  (* :2573 / :2579 / :2589 — the three height tests *)
  && negb (h =? 0)
  && negb (PNG_UINT_31_MAX <? h)
  && negb (PNG_USER_HEIGHT_MAX <? h)
  (* :2595-2615 *)
  && ihdr_ct_bd_ok ct bd
  (* :2616 unknown interlace method *)
  && (il <? PNG_INTERLACE_LAST)
  (* :2622 unknown compression method *)
  && (comp =? PNG_COMPRESSION_TYPE_BASE)
  (* :2643-2661.  [PNG_MNG_FEATURES_SUPPORTED] IS defined in this build's
     [pnglibconf.h], so the MNG arm is the live one; but
     [mng_features_permitted] is 0 (the harness never calls
     [png_permit_mng_features]), so its inner condition is false and any
     [filter_type != 0] still sets [error].  Same outcome as the non-MNG
     arm at :2665. *)
  && (filt =? PNG_FILTER_TYPE_BASE).

Lemma png_check_IHDR_ct_bd :
  forall w h bd ct il comp filt,
    png_check_IHDR_ok w h bd ct il comp filt = true -> ihdr_ct_bd_ok ct bd = true.
Proof.
  intros w h bd ct il comp filt H. unfold png_check_IHDR_ok in H.
  now repeat (apply andb_prop in H as [H ?]).
Qed.

Lemma png_check_IHDR_wh :
  forall w h bd ct il comp filt,
    png_check_IHDR_ok w h bd ct il comp filt = true -> w <> 0 /\ h <> 0.
Proof.
  intros w h bd ct il comp filt H. unfold png_check_IHDR_ok in H.
  repeat (apply andb_prop in H as [H ?]).
  repeat match goal with
         | X : negb (_ =? 0) = true |- _ =>
             apply negb_true_iff, Z.eqb_neq in X
         end.
  split; assumption.
Qed.

(** ** §6.3  What the five setters put in [png_ptr->transformations]

    [pngpriv.h:660-700].  Every one of the five is called before any row
    is initialised, so [png_rtran_ok] ([pngrtran.c:41-60]) lets them all
    through. *)
Definition PNG_TR_INTERLACE     : Z := 2.          (* pngpriv.h:668 0x0002 *)
Definition PNG_TR_EXPAND        : Z := 4096.       (* pngpriv.h:679 0x1000 *)
Definition PNG_TR_GRAY_TO_RGB   : Z := 16384.      (* pngpriv.h:681 0x4000 *)
Definition PNG_TR_FILLER        : Z := 32768.      (* pngpriv.h:682 0x8000 *)
Definition PNG_TR_ADD_ALPHA     : Z := 16777216.   (* pngpriv.h:692 0x1000000 *)
Definition PNG_TR_EXPAND_tRNS   : Z := 33554432.   (* pngpriv.h:693 0x2000000 *)
Definition PNG_TR_SCALE_16_TO_8 : Z := 67108864.   (* pngpriv.h:694 0x4000000 *)

(** [pngrtran.c:868-878] sets [EXPAND | EXPAND_tRNS]; [:183-192] sets
    [SCALE_16_TO_8]; [:951-963] calls [png_set_expand_gray_1_2_4_to_8]
    (another [EXPAND]) and sets [GRAY_TO_RGB]; [pngtrans.c:120-200]
    [png_set_filler] sets [FILLER] (and [PNG_FLAG_FILLER_AFTER], a
    [flags] bit, not a transformation) and [:205-218] [png_set_add_alpha]
    then adds [ADD_ALPHA]; [pngtrans.c:99-110]
    [png_set_interlace_handling] sets [INTERLACE] only when
    [png_ptr->interlaced != 0], and returns the number of passes. *)
Definition p3_transformations (interlaced : Z) : Z :=
  Z.lor (if interlaced =? 0 then 0 else PNG_TR_INTERLACE)
    (Z.lor PNG_TR_EXPAND (Z.lor PNG_TR_EXPAND_tRNS
      (Z.lor PNG_TR_SCALE_16_TO_8 (Z.lor PNG_TR_GRAY_TO_RGB
        (Z.lor PNG_TR_FILLER PNG_TR_ADD_ALPHA))))).

(** [pngtrans.c:99-110]. *)
Definition png_set_interlace_handling_ret (interlaced : Z) : Z :=
  if interlaced =? 0 then 1 else 7.

(** Pinned against the DELIVERED binary: [png_ptr->transformations] read
    out of the live [png_struct] at the return of [png_read_update_info]
    is 0x700D000 on all 327 non-interlaced records that got that far and
    0x700D002 on all 127 interlaced ones — no other value occurs.  See the
    validation note at the end of this section. *)
Example p3_transformations_pinned :
  (p3_transformations 0, p3_transformations 1) = (117493760, 117493762).
Proof. vm_compute. reflexivity. Qed.

(** ** §6.4  [png_read_transform_info] — [pngrtran.c:1936-2130]

    [png_read_update_info] ([pngread.c:1116-1140]) calls
    [png_read_start_row] and then this, which is the function that
    computes the [info_ptr] fields [png_get_rowbytes] reports.  Only the
    arms whose transformation bit P3 actually sets can fire; the others
    are transcribed as the identity with their C line and the reason.

    Order matters and is preserved: EXPAND, then the [bit_depth == 16]
    scale, then GRAY_TO_RGB, then the channel count, then the alpha bump,
    then FILLER. *)

Record PostInfo : Set := mkPostInfo {
  pi_width       : Z;
  pi_height      : Z;
  pi_bit_depth   : Z;
  pi_color_type  : Z;
  pi_channels    : Z;
  pi_pixel_depth : Z;
  pi_rowbytes    : Z
}.

(** [pngrtran.c:1940-1972], the [PNG_EXPAND] arm.  Returns the new
    [(color_type, bit_depth)]; [num_trans] is zeroed in both branches.
    The palette branch also [png_error]s when [png_ptr->palette == NULL]
    ([:1957]) — that is the "Missing PLTE before IDAT" case, which
    [png_read_info] has already rejected before this runs. *)
Definition rti_expand (ct bd nt : Z) : Z * Z :=
  if ct =? CT_PALETTE
  then ((if 0 <? nt then CT_RGB_ALPHA else CT_RGB), 8)
  else ((if negb (nt =? 0) then Z.lor ct PNG_COLOR_MASK_ALPHA else ct),
        (if bd <? 8 then 8 else bd)).

(** [pngrtran.c:1996-2000].  [PNG_READ_16BIT_SUPPORTED] and
    [PNG_READ_SCALE_16_TO_8_SUPPORTED] are both on in this build, and
    [PNG_SCALE_16_TO_8] is set, so the scale arm fires first and the
    [PNG_16_TO_8] "strip" arm at [:2003-2006] is never reached.  For the
    SHAPE the two are indistinguishable anyway — they differ only in the
    sample arithmetic — but the distinction is real and is recorded here
    because [png_set_strip_16] is NOT what the harness calls. *)
Definition rti_scale16 (bd : Z) : Z := if bd =? 16 then 8 else bd.

(** [pngrtran.c:2033-2036]. *)
Definition rti_gray_to_rgb (ct : Z) : Z := Z.lor ct PNG_COLOR_MASK_COLOR.

(** [pngrtran.c:2070-2077].  NB the palette test comes FIRST: colour type
    3 is [PALETTE|COLOR], so testing [& PNG_COLOR_MASK_COLOR] first would
    give it 3 channels. *)
Definition rti_base_channels (ct : Z) : Z :=
  if ct =? CT_PALETTE then 1
  else if negb (Z.land ct PNG_COLOR_MASK_COLOR =? 0) then 3
  else 1.

(** [pngrtran.c:2087]. *)
Definition rti_alpha_bump (ct ch : Z) : Z :=
  if negb (Z.land ct PNG_COLOR_MASK_ALPHA =? 0) then ch + 1 else ch.

(** [pngrtran.c:2092-2101].  [PNG_FILLER] is set and [PNG_ADD_ALPHA] with
    it, so the colour type gains its alpha bit as well as a channel. *)
Definition rti_filler (ct ch : Z) : Z * Z :=
  if (ct =? CT_RGB) || (ct =? CT_GRAY)
  then (Z.lor ct PNG_COLOR_MASK_ALPHA, ch + 1)
  else (ct, ch).

(** BUG-FOR-BUG NOTE, and a dead disjunct.  [pngrtran.c:2093-2095] tests
    [color_type == PNG_COLOR_TYPE_RGB || color_type == PNG_COLOR_TYPE_GRAY],
    but [PNG_GRAY_TO_RGB] has already set the COLOR bit two arms earlier, so
    on THIS path the GRAY disjunct can never fire.  It is transcribed
    because it is what the C says, and its deadness is recorded rather than
    assumed -- a differential run cannot see the difference, so only a proof
    can. *)
Lemma rti_gray_to_rgb_not_gray : forall ct, rti_gray_to_rgb ct <> CT_GRAY.
Proof.
  intros ct H. unfold rti_gray_to_rgb, CT_GRAY, PNG_COLOR_MASK_COLOR in H.
  pose proof (Z.lor_spec ct 2 1) as B. rewrite H in B.
  change (Z.testbit 0 1) with false in B.
  change (Z.testbit 2 1) with true in B.
  rewrite orb_true_r in B. discriminate.
Qed.

Lemma rti_filler_gray_dead : forall ct ch,
  rti_filler (rti_gray_to_rgb ct) ch
  = (if rti_gray_to_rgb ct =? CT_RGB
     then (Z.lor (rti_gray_to_rgb ct) PNG_COLOR_MASK_ALPHA, ch + 1)
     else (rti_gray_to_rgb ct, ch)).
Proof.
  intros ct ch. unfold rti_filler.
  rewrite (proj2 (Z.eqb_neq _ _) (rti_gray_to_rgb_not_gray ct)), orb_false_r.
  reflexivity.
Qed.

(** The composition, [pngrtran.c:2117-2121] for the last two lines.
    NOT modelled because their transformation bit is never set on this
    path: COMPOSE ([:1980]), the gamma copy ([:1994], not a shape),
    RGB_TO_GRAY ([:2040]), QUANTIZE ([:2047]), EXPAND_16 ([:2059]),
    PACK ([:2065]), STRIP_ALPHA ([:2080]) and USER_TRANSFORM ([:2104]). *)
Definition png_read_transform_info (w h bd ct nt : Z) : PostInfo :=
  let ce := rti_expand ct bd nt in
  let ct1 := fst ce in
  let bd2 := rti_scale16 (snd ce) in
  let ct2 := rti_gray_to_rgb ct1 in
  let ch1 := rti_alpha_bump ct2 (rti_base_channels ct2) in
  let cf := rti_filler ct2 ch1 in
  let pd := snd cf * bd2 in
  mkPostInfo w h bd2 (fst cf) (snd cf) pd (png_rowbytes pd w).

(** THE THEOREM.  For every IHDR [png_check_IHDR] accepts, and for every
    [num_trans] whatsoever, the post-transformation row is 8-bit RGBA with
    [rowbytes = 4 * width].  Interlacing does not appear: it is not an
    input to [png_read_transform_info] at all. *)
Lemma png_rowbytes_32 : forall w, png_rowbytes 32 w = 4 * w.
Proof.
  intro w. unfold png_rowbytes.
  replace (8 <=? 32) with true by reflexivity.
  replace (32 / 8) with 4 by reflexivity. lia.
Qed.

Theorem p3_post_is_rgba8 : forall w h bd ct nt,
  ihdr_ct_bd_ok ct bd = true ->
  png_read_transform_info w h bd ct nt
  = mkPostInfo w h 8 CT_RGB_ALPHA 4 32 (png_rowbytes 32 w).
Proof.
  ltac2:(KReplay.run1 (kr_t_Codec ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2g0000S10Q10Q10Q10Q10g000NS11g000hS12g001HS13f1f2O2g002jS14O3g003JS15g003mS16g004KS17Q17Q17Q17g004hS18f3g005ES19g005cS1:O1O2S1;Q18f3Q19g006HS1<Q1:O1O1S1=O2O2Q18f3Q19Q1<Q1<Q1:O1O1S1>O1S1?O2O2Q18f3Q19Q1<Q1>O1S1@O1S1AO2O2Q18f3Q19Q1<Q1@O1S1BO1S1CO2O2g006mS1DQ17Q17Q17g007KS1Ef2g007hS1FO2Q18f2Q19Q1:O1O2O2Q18f2Q19g008FS1GQ1<Q1:O1O1O1S1HO2O2Q1EQ19Q1<Q1GQ1:O1O1O1S1If2O2O2O1O2S1JQ1DQ17Q16Q18f2g008kS1KO2Q1EQ1Af3O2O2Q16Q17Q17Q18f2g00:JS1LO2Q18f2g00;eS1MO2O2Q18f2g00=GS1NO2O2Q1Ef3Q1AO2O2O2O1S1Of0O3g00>hS1PQ11Q12Q1JQ14O3Q11Q12Q1OQ14O3O2Q1PQ11Q12Q16Q17Q17Q17Q17Q18f4Q19Q1:O1O2S1QQ18f4Q1=O2O2Q18f4Q1?O2O2Q18f4Q1AO2O2Q18f4Q1CO2O2Q1DQ17Q17Q17Q1Ef3Q1FO2Q1;O2Q18f3Q1HO2O2Q1EQ1If3O2O2O1O2S1RQ14O3S1SQ11Q12Q1DQ17Q16Q18f3Q1KO2Q1EQ1Af4O2O2Q16Q17Q17Q18f3Q1LO2Q18f3Q1MO2O2Q18f3Q1NO2O2Q1Ef4Q1AO2O2O2O1S1TQ14O3S1Ug00?CS1VQ11Q10f5Q19Q1:O1O3Q1VQ11Q10f5Q1=O3S1WQ1VQ11Q10f5Q1?O3S1XQ1VQ11Q10f5Q1AO3Q11Q10f5Q1CO3O2O2O2O2f0Q11Q12Q16Q17Q17Q17Q17Q18f6Q19Q1:O1O2S1YQ18f6Q1=O2O2Q18f6Q1?O2O2Q18f6Q1AO2O2Q18f6Q1CO2O2Q1DQ17Q17Q17Q1Ef5Q1FO2Q18f5Q19Q1:O1O2S1ZO2Q18f5Q1HO2O2Q1EQ1If5O2O2O1O2Q14O3Q11Q12Q1DQ17Q16Q18f6Q1KO2Q1EQ1Af7O2O2Q16Q17Q17Q18f6Q1LO2Q18f6Q1MO2O2Q18f6Q1NO2O2Q1Ef7Q1AO2O2O2O1Q14O3Q15Q17Q17Q17Q17Q18f8Q19Q1:O1O2S1[Q18f8Q1=O2O2Q18f8Q1?O2O2Q18f8Q1AO2O2Q18f8Q1CO2O2S1\Q1DQ17Q17Q17Q1Ef7Q1FO2Q18f7Q19Q1:O1O2S1]O2Q18f7Q1HO2O2Q1EQ1If7O2O2O1S1^f1O3Q1PQ11Q12Q1\Q14O3Q11Q12Q1^Q14O3O2Q1PQ11Q12Q17Q17Q17Q17Q18f9Q19Q1:O1O2S1_Q18f9Q1=O2O2Q18f9Q1?O2O2Q18f9Q1AO2O2Q18f9Q1CO2O2S1`Q14O3S1aQ11Q12Q1DQ17Q17Q17Q1Ef8Q1FO2Q1[O2Q18f8Q1HO2O2Q1EQ1If8O2O2O1S1bQ14O3S1cQ1VQ11Q10f:Q19Q1:O1O3S1dQ1VQ11Q10f:Q1=O3S1eQ1VQ11Q10f:Q1?O3S1fQ1VQ11Q10f:Q1AO3Q11Q10f:Q1CO3O2O2S1gO2S1hO2f0Q11Q12Q17Q17Q17Q17Q18f;Q19Q1:O1O2S1iQ18f;Q1=O2O2Q18f;Q1?O2O2Q18f;Q1AO2O2Q18f;Q1CO2O2Q14O3Q11Q12Q1DQ17Q17Q17Q1Ef;Q1FO2Q1iO2Q18f;Q1HO2O2Q1EQ1If;O2O2O1Q14O3g00?]S1jQ11Q12Q17Q17Q17Q17Q18f=Q19Q1:O1O2Q18f=Q1=O2O2Q18f=Q1?O2O2Q18f=Q1AO2O2S1kQ18f=Q1CO2S1lO2Q14O3Q1VQ11Q12Q1kQ14O3Q11Q12Q1lQ14O3O2S1mO2g00@6S1nQ11Q12Q17Q17Q17Q17Q18f>Q19Q1:O1O2S1oQ18f>Q1=O2O2Q18f>Q1?O2O2S1pQ18f>Q1AO2S1qO2S1rQ18f>Q1CO2S1sO2Q14O3Q1VQ11Q12Q1rQ14O3S1tQ11Q12Q1sQ14O3S1uO2f0O3i205lemmapB0120g00@gS1vQ1kQ1lO2f1O2Q1mQ1jQ1tQ1VQ11Q12Q1pQ14O3Q11Q12Q1qQ14O3O2S1wO2g00AGS1xp-0p-0p-0i211BpB1121i221ApB1122S1yg00B6S1zp-0p-0p-0pB1000Q1jQ1zp-0p-0Q1jQ1jO4S1{O4S1|Q1Vg00B]S1}Q1zp-0p-0p-0pB1121Q1jQ1zp-0p-0Q1jg00CNS1~O4S20O4S21g00ClS22g00DLS23p-0p-0p-0pB1121Q1jQ1jg00E?p-0Q1jO2S24Q1{Q20Q23p-0p-0Q1jQ1jQ24Q1jQ1~Q1nO8O8S25Q11Q12Q17Q17Q17Q18f?Q19Q1:O1O2S26Q18f?Q1=O2O2S27Q18f?Q1?O2S28O2S29Q18f?Q1AO2S2:O2Q14O3Q1VQ11Q12Q29Q14O3S2;Q11Q12Q2:Q14O3S2<O2f0Q11Q12Q18f?Q1CO2Q14O3S2=Q2=g00ElS2>p-0Q1jg00F_p-0Q1jg00GUO3S2?Q2=O4O=pB0120Q1vQ1pQ1qO2f0O2Q1VQ1wQ1uO2Q1jQ2;Q1VQ11Q12Q27Q14O3Q11Q12Q28Q14O3O2S2@O2Q1xQ1yQ1|Q1VQ1}Q21Q22Q25Q1VQ11Q12Q17Q17Q18f@Q19Q1:O1O2S2AQ18f@Q1=O2S2BO2S2CQ18f@Q1?O2S2DO2Q14O3S2EQ11Q12Q18f@Q1AO2Q14O3S2FO2Q1VQ1VQ11Q12Q2CQ14O3S2GQ11Q12Q2DQ14O3S2HO2S2IQ2FO2Q1}Q2EQ2If0Q2FQ2FQ2>p-0Q1jQ2?Q2FO4O6Q11Q12Q18f@Q1CO2Q14O3S2JQ2JQ2>p-0Q1jQ2?Q2JO4O=pB0120Q1vQ27Q28O2f0O2Q1VQ1VQ2@Q2<O2Q2=O2Q1jQ2GQ1VQ11Q12Q2AQ14O3Q11Q12Q2BQ14O3O2S2KO2Q1xQ1yQ1|Q1VQ1}Q21Q22Q25Q1VQ1VQ11Q12Q17Q18fAQ19Q1:O1O2S2LQ18fAQ1=O2S2MO2Q14O3S2NQ11Q12Q18fAQ1?O2Q14O3S2OO2S2PQ11Q12Q18fAQ1AO2Q14O3S2QO2Q1VQ1VQ1VQ11Q12Q2LQ14O3S2RQ11Q12Q2MQ14O3S2SO2S2TQ2OO2S2UQ2QO2Q1}Q2PQ2UQ1}Q2NQ2Tf0Q2OQ2OQ2>p-0Q1jQ2?Q2OO4O6Q2QQ2QQ2>p-0Q1jQ2?Q2QO4O6Q11Q12Q18fAQ1CO2Q14O3S2VQ2VQ2>p-0Q1jQ2?Q2VO4O=pB0120Q1vQ2AQ2BO2f0O2Q1VQ1VQ1VQ2KQ2HO2Q2FO2Q2JO2Q1jQ2RQ11Q10fAQ19Q1:O1O3S2WO2Q1xQ1yQ1|Q1VQ1}Q21Q22Q25Q1VQ1VQ1VQ11Q12Q18fBQ19Q1:O1O2S2XQ14O3S2YQ11Q12Q18fBQ1=O2Q14O3S2ZO2S2[Q11Q12Q18fBQ1?O2Q14O3S2\O2S2]Q11Q12Q18fBQ1AO2Q14O3S2^O2Q1VQ1VQ1VQ11Q10fBQ19Q1:O1O3S2_Q2ZO2S2`Q2\O2S2aQ2^O2Q1}Q2]Q2aQ1}Q2[Q2`Q1}Q2YQ2_f0Q2ZQ2ZQ2>p-0Q1jQ2?Q2ZO4O6Q2\Q2\Q2>p-0Q1jQ2?Q2\O4O6Q2^Q2^Q2>p-0Q1jQ2?Q2^O4O6Q11Q12Q18fBQ1CO2Q14O3S2bQ2bQ2>p-0Q1jQ2?Q2bO4O=pB0120g00HES2cfAQ19Q1:O1O2f0O2Q1VQ1VQ1VQ1VQ2WQ2SO2Q2OO2Q2QO2Q2VO2Q1jQ2ZQ11Q10fBQ1=O3S2dO2Q1xQ1yQ1|Q1VQ1}Q21Q22Q25Q1VQ1VQ1VQ11Q10fCQ19Q1:O1O3S2eQ11Q12Q18fCQ1=O2Q14O3S2fO2S2gQ11Q12Q18fCQ1?O2Q14O3S2hO2S2iQ11Q12Q18fCQ1AO2Q14O3S2jO2Q1VQ1VQ1VQ2eQ11Q10fCQ1=O3S2kO2S2lQ2hO2S2mQ2jO2Q1}Q2iQ2mQ1}Q2gQ2lg00HeS2np-0p-0p-0pB1121Q1jQ1{Q1VQ1}Q2eQ2>p-0Q1jQ2?Q2eO4Q2fQ2kf0O;Q2hQ2hQ2>p-0Q1jQ2?Q2hO4O6Q2jQ2jQ2>p-0Q1jQ2?Q2jO4O6Q11Q12Q18fCQ1CO2Q14O3S2oQ2oQ2>p-0Q1jQ2?Q2oO4O=pB0120Q2cfBQ1=O2f0O2Q1VQ1VQ1VQ1VQ2_Q2dO2Q2\O2Q2^O2Q2bO2Q1jQ2hQ11Q10fCQ1?O3S2pO2Q1xQ1yQ1|Q1VQ1}Q21Q22Q25Q1VQ1VQ1VQ11Q10fDQ19Q1:O1O3S2qQ11Q10fDQ1=O3O2S2rQ11Q12Q18fDQ1?O2Q14O3S2sO2S2tQ11Q12Q18fDQ1AO2Q14O3S2uO2Q1VQ1VQ2rQ11Q10fDQ1?O3S2vO2S2wQ2uO2Q1}Q2tQ2wQ2np-0p-0p-0pB1121Q1jQ1{Q1VQ1}Q2rQ2>p-0Q1jQ2?Q2rO4Q2sQ2vf0O;Q2uQ2uQ2>p-0Q1jQ2?Q2uO4O6Q11Q12Q18fDQ1CO2Q14O3S2xQ2xQ2>p-0Q1jQ2?Q2xO4O=pB0120Q2cfCQ1?O2f0O2Q1VQ1VQ1VQ2lQ2pO2Q2jO2Q2oO2Q1jQ2uQ11Q10fDQ1AO3S2yO2Q1xQ1yQ1|Q1VQ1}Q21Q22Q25Q1VQ1VQ1VQ11Q10fEQ19Q1:O1O3S2zQ11Q10fEQ1=O3O2Q11Q10fEQ1?O3O2S2{Q11Q12Q18fEQ1AO2Q14O3S2|O2Q1VQ2{Q11Q10fEQ1AO3S2}O2S2~Q2np-0p-0p-0pB1121Q1jQ1{Q1VQ1}Q2{Q2>p-0Q1jQ2?Q2{O4Q2|Q2}f0O;Q11Q12Q18fEQ1CO2Q14O3S30Q30Q2>p-0Q1jQ2?Q30O4O=pB0120Q2cfDQ1AO2f0O2Q1VQ1VQ2wQ2yO2Q2xO2Q1jQ30Q11Q10fEQ1CO3S31O2Q2np-0p-0p-0pB1121Q1jQ20Q1VQ1xp-0p-0p-0pB1121pB1000S32Q1|Q1VQ1}Q21Q22Q25O7Q1VQ1VQ1VQ11Q10fFQ19Q1:O1O3S33Q11Q10fFQ1=O3S34O2Q11Q10fFQ1?O3S35O2Q11Q10fFQ1AO3S36O2S37Q2>p-0Q1jQ2?Q37O4Q11Q12Q18fFQ1CO2Q14O3Q11Q10fFQ1CO3S38f0O;pB0120Q2cfEQ1CO2f0O2Q1VQ2~Q31O2g00I`S39Q37Q38Q1VQ33Q1VQ34Q1VQ35Q1VQ36Q38O2O2O2O2Q37Q39Q1VQ1VQ11Q10fGQ19Q1:O1O3S3:Q11Q10fGQ1=O3S3;O2Q11Q10fGQ1?O3S3<O2S3=Q11Q10fGQ1AO3S3>Q1VQ3:Q1VQ3;Q1VQ3<Q1VQ3>Q11Q10fGQ1CO3S3?O2S3@O2S3AO2S3BO2Q3=Q39Q1VQ11Q10fHQ19Q1:O1O3S3CQ11Q10fHQ1=O3S3DO2S3EQ11Q10fHQ1?O3S3FQ1VQ3CQ1VQ3DQ1VQ3FQ1VQ11Q10fHQ1AO3S3GQ11Q10fHQ1CO3S3HO2S3IO2S3JO2S3KO2Q3EQ39Q11Q10fIQ19Q1:O1O3S3LQ11Q10fIQ1=O3S3MQ1VQ3LQ1VQ3MQ1VQ11Q10fIQ1?O3S3NQ1VQ11Q10fIQ1AO3Q11Q10fIQ1CO3O2S3OO2S3PO2S3QO2Q3Lg00J<S3RQ11Q10fJQ19Q1:O1O3S3SQ1VQ11Q10fJQ1=O3S3TQ1VQ11Q10fJQ1?O3Q1VQ11Q10fJQ1AO3Q11Q10fJQ1CO3O2O2S3UO2S3Vf0O3i231HpB0123Q3Mg00JVS3WQ3SQ3VQ3RQ3TQ3Uf0O3O3pB0123f0O6i242H0pB0124Q3FQ3WQ3LQ3QQ3WQ3MQ3PQ3RQ3NQ3Of0O3O3O3pB0124f0O6pB0123Q3>Q3WQ3CQ3KQ3WQ3DQ3JQ3WQ3FQ3IQ3RQ3GQ3Hf0O3O3O3O3pB0123f0O6pB0124Q38Q3WQ3:Q3BQ3WQ3;Q3AQ3WQ3<Q3@Q3WQ3>Q3?f0O3O3O3O3pB0124f0O6pB2123pB2123pB2123pB2123pB2123pB2123pB2123pB2123pB2123i252_HpB0125pB0123f1f0O2n2001000000121000000pB2123pB0125pB0123f1f0O2n2101000000121000000pB2123Q1VQ11Q10f3Q19Q1:O1O3Q1VQ11Q10f3Q1=O3S3XQ1VQ11Q10f3Q1?O3S3YQ1VQ11Q10f3Q1AO3Q11Q10f3Q1CO3O2O2O2O2Q15Q1RQ1Tf1O3Q1PQ1SQ1UO2Q1PQ11Q12Q16Q17Q17Q17Q17Q1ZQ18f5Q1=O2O2Q18f5Q1?O2O2Q18f5Q1AO2O2Q18f5Q1CO2O2Q1DQ17Q17Q17Q1Ef4Q1FO2Q1QO2Q18f4Q1HO2O2Q1EQ1If4O2O2O1O2Q14O3Q11Q12Q1DQ17Q16Q18f4Q1KO2Q1EQ1Af5O2O2Q16Q17Q17Q18f4Q1LO2Q18f4Q1MO2O2Q18f4Q1NO2O2Q1Ef5Q1AO2O2O2O1Q14O3Q1VQ11Q10f5Q1FO3S3ZQ1VQ1WQ1VQ11Q10f5Q19Q1GQ1:O1O1S3[O3Q1VQ1XQ11Q10f5Q1IO3O2O2O2S3\O2f0Q11Q12Q16Q17Q17Q17Q17Q1]Q18f7Q1=O2O2Q18f7Q1?O2O2Q18f7Q1AO2O2Q18f7Q1CO2O2Q1DQ17Q17Q17Q1Ef6Q1FO2Q1YO2Q18f6Q1HO2O2Q1EQ1If6O2O2O1O2Q14O3Q11Q12Q1DQ17Q16Q18f7Q1KO2Q1EQ1Af8O2O2Q16Q17Q17Q18f7Q1LO2Q18f7Q1MO2O2Q18f7Q1NO2O2Q1Ef8Q1AO2O2O2O1Q14O3Q15Q1`Q1bf1O3Q1PQ1aQ1cO2Q1PQ11Q12Q17Q17Q17Q17Q18f:Q19Q1:O1O2Q18f:Q1=O2O2Q18f:Q1?O2O2Q18f:Q1AO2O2Q18f:Q1CO2O2Q14O3Q11Q12Q1DQ17Q17Q17Q1Ef9Q1FO2Q1_O2Q18f9Q1HO2O2Q1EQ1If9O2O2O1Q14O3Q1VQ11Q10f:Q1FO3Q1VQ1eQ1VQ11Q10f:Q3[O3Q1VQ1fQ11Q10f:Q1IO3S3]O2O2O2O2f0Q11Q12Q17Q17Q17Q17Q18f<Q19Q1:O1O2S3^Q18f<Q1=O2O2Q18f<Q1?O2O2Q18f<Q1AO2O2Q18f<Q1CO2O2Q14O3Q11Q12Q1DQ17Q17Q17Q1Ef<Q1FO2Q3^O2Q18f<Q1HO2O2Q1EQ1If<O2O2O1Q14O3Q12Q1PQ11Q12Q1Df0O1Q14O3Q11Q12f1g00K0S3_O3pB1000S3`Q11Q12f0Q3_O3Q11Q12Q1Df1O1Q14O3S3apB1000Q3aQ11Q12f2Q3_O3pB1000g00KPf0O1f1n2001000000120000000i261bpB0126Q12Q3`pB1126f0Q17Q17Q17Q1Ef>Q1FO2Q1oO2Q18f>Q1HO2O2Q1EQ1If>O2O2S3bf1O2Q11Q12Q3bQ3_O3Q1jQ11Q12Q17Q17Q17Q1Ef?Q1FO2Q26O2Q18f?Q1HO2O2S3cQ1EQ1If?O2S3dO2Q3_O3Q1PQ11Q12Q3cQ3_O3Q11Q12Q3dQ3_O3O2S3eO2Q1nQ11Q12Q17Q17Q17Q1Ef@Q1FO2Q2AO2S3fQ18f@Q1HO2S3gO2S3hQ1EQ1If@O2S3iO2Q3_O3Q1PQ11Q12Q3hQ3_O3S3jQ11Q12Q3iQ3_O3S3kO2f0O3pB0120g00L1S3lQ3cQ3dO2f0O2Q3eQ1jQ3jQ1PQ11Q12Q3fQ3_O3Q11Q12Q3gQ3_O3O2S3mO2Q1xQ1yQ1|Q1Pg00LRS3nQ21Q22Q25Q11Q12Q17Q17Q1EfAQ1FO2S3oQ2LO2S3pQ18fAQ1HO2S3qO2Q3_O3Q1PQ11Q12Q3pQ3_O3S3rQ11Q12Q3qQ3_O3S3sO2f0Q11Q12Q1EQ1IfAO2Q3_O3S3tQ3tQ2>p-0Q1jQ2?Q3tO4O=pB0120Q3lQ3fQ3gO2f0O2Q1PQ3mQ3kO2Q1jQ3rQ1PQ11Q12Q3oQ3_O3Q11Q12Q2LQ3_O3O2S3uO2Q1xQ1yQ1|Q1PQ3nQ21Q22Q25Q1PQ11Q12Q17Q1EfBQ1FO2S3vQ2XO2Q3_O3S3wQ11Q12Q18fBQ1HO2Q3_O3S3xO2Q1PQ1PQ11Q12Q3vQ3_O3S3yQ11Q12Q2XQ3_O3S3zO2S3{Q3xO2Q3nQ3wQ3{f0Q3xQ3xQ2>p-0Q1jQ2?Q3xO4O6Q11Q12Q1EQ1IfBO2Q3_O3S3|Q3|Q2>p-0Q1jQ2?Q3|O4O=pB0120Q3lQ3oQ2LO2f0O2Q1PQ1PQ3uQ3sO2Q3tO2Q1jQ3yg00MDS3}Q1FfBO2S3~O2Q1xQ1yQ1|Q1PQ3nQ21Q22Q25Q1PQ1PQ11Q12Q1EfCQ1FO2Q3_O3S40Q11Q12Q18fCQ19Q1:O1O2Q3_O3S41O2S42Q11Q12Q18fCQ1HO2Q3_O3S43O2Q1PQ1PQ3}Q1FfCO2S44Q41O2S45Q43O2S46Q3nQ42Q45Q3nQ40Q44f0Q41Q41Q2>p-0Q1jQ2?Q41O4O6Q43Q43Q2>p-0Q1jQ2?Q43O4O6Q11Q12Q1EQ1IfCO2Q3_O3S47Q47Q2>p-0Q1jQ2?Q47O4O=pB0120g00M`S48fBQ1FO2f0O2Q1PQ1PQ1PQ3~Q3zO2Q3xO2Q3|O2Q1jQ47Q3}fCQ1IO2S49O2Q2np-0p-0p-0pB1121Q1jQ20Q1PQ1xQ32Q1|Q1PQ3nQ21Q22Q25O7Q1PQ1PQ3}Q1FfDO2S4:Q11Q12Q18fDQ19Q1:O1O2Q3_O3S4;O2Q11Q12Q18fDQ1HO2Q3_O3S4<O2S4=Q2>p-0Q1jQ2?Q4=O4Q11Q12Q1EQ1IfDO2Q3_O3Q3}fDQ1IO2S4>f0O;pB0120Q48Q1IfCO2f0O2Q1PQ46Q49O2Q1jQ4;g00N@S4?Q2qO1S4@O2Q1xQ1yQ1|Q1PQ3nQ21Q22Q25Q1PQ1PQ3}Q1FfEO2S4AQ11Q12Q18fEQ19Q1:O1O2Q3_O3S4BO2S4CQ11Q12Q18fEQ1HO2Q3_O3S4DO2Q1PQ1PQ4AQ4?Q2zO1S4EO2S4FQ4DO2Q3nQ4CQ4FQ2np-0p-0p-0pB1121Q1jQ1{Q1PQ3nQ4AQ2>p-0Q1jQ2?Q4AO4Q4BQ4Ef0O;Q4DQ4DQ2>p-0Q1jQ2?Q4DO4O6Q3}fEQ1IO2S4GQ4GQ2>p-0Q1jQ2?Q4GO4O=pB0120g00NYS4HfDQ19Q1:O1O2f0O2Q1PQ1PQ1PQ4:Q4@O2Q4<O2Q4>O2Q1jQ4DQ4?Q11Q10fEQ1HO3O1S4IO2Q1xQ1yQ1|Q1PQ3nQ21Q22Q25Q1PQ1PQ3}Q1FfFO2Q4?Q33O1O2S4JQ11Q12Q18fFQ1HO2Q3_O3S4KO2Q1PQ4JQ4?Q11Q10fFQ1HO3O1S4LO2Q2np-0p-0p-0pB1121Q1jQ1{Q1PQ3nQ4JQ2>p-0Q1jQ2?Q4JO4Q4KQ4Lf0O;Q3}fFQ1IO2S4MQ4MQ2>p-0Q1jQ2?Q4MO4O=pB0120Q4HfEQ1HO2f0O2Q1PQ1PQ4FQ4IO2Q4GO2Q10g00O:g00OZS4NO1g00PFQ4NO1g00PfQ10f1O2g00QDQ10O1g00Qbg00RFS4OQ10O1g00S1S4Pg00SPS4QQ4Qg00T0S4Rg00TPS4SQ4OQ10O1Q4PQ4QQ4QQ4RQ4SQ4OQ10O1Q4PQ4QQ4QQ4RQ4SQ4OQ10O1Q4PQ4QQ4QQ4Rg00U4S4TQ4OQ10O1Q4PQ4QQ4QQ4Rg00UXS4UQ10g00VCS4VQ10Q1FO2S4Wg00VfS4Xg00WMQ10Q1:O2S4YO4Q22O7g00X0S4ZQ4OQ10O1Q4PQ4QQ4QQ4RQ4TQ4OQ10O1Q4PQ4QQ4QQ4RQ4UQ10Q4Yg00XTS4[Q4VQ10Q19Q1:O1O2O4Q22O7O6O7Q4ZQ4OQ10O1Q4PQ4QQ4QQ4RQ4TQ4OQ10O1Q4PQ4QQ4QQ4RQ4UQ10Q4YQ4[Q4VQ10Q1HO2O4Q22O7O6O7Q4TQ4OQ10O1Q4PQ4QQ4QQ4RQ4UQ10Q4YQ4XQ4VQ10Q1IO2S4\O4Q22O7O7g00Y;Q4QO1g00Y]S4]Q4OQ10O1Q4PQ4QQ4QQ4RQ4TQ4OQ10O1Q4PQ4QQ4QQ4RQ4UQ10Q4YQ4[Q4WO4Q22O7Q4]Q4OQ10O1Q4PQ4QQ4QQ4RQ4TQ4OQ10O1Q4PQ4QQ4QQ4RQ4UQ10Q4YQ4[Q4VQ10Q1=O2O4Q22O7Q4]Q4OQ10O1Q4PQ4QQ4QQ4RQ4TQ4OQ10O1Q4PQ4QQ4QQ4RQ4UQ10Q4YQ4[Q4VQ10Q3[O2O4Q22O7Q4]Q4OQ10O1Q4PQ4QQ4QQ4RQ4TQ4OQ10O1Q4PQ4QQ4QQ4RQ4UQ10Q4YQ4[Q4VQ10Q1?O2O4Q22O7Q4TQ4OQ10O1Q4PQ4QQ4QQ4RQ4UQ10Q4YQ4[Q4\O4Q22O7O7O7O7O7O8g00ZAQ4OQ10O1Q4RO2g00Zcf0f2g00[US4^Q12Q14O2Q11Q12g00[of0f2O2Q14O3dg00\[Q10Q1Ff1O3O4i274__ffpB2127i288__varmappB2128i295__witpB2129i2:4__x1pB012:Q10Q1PQ1PQ1PQ3}Q1Ff0O2Q11Q10f0Q19Q1:O1O3g00]:S4_pB1000O2Q11Q10f0Q1HO3Q4_pB1000O2Q3}f0Q1IO2O2Q1VQ11Q10f1Q1FO3Q1VQ11Q10f1Q1=O3Q1VQ11Q10f1Q3[O3Q1VQ11Q10f1Q1?O3Q11Q10f1Q1IO3O2O2O2O2pB1000pB112:f0fGf1O2i2;7__arithpB212;pB2123pB2123pB2123pB2123pB2123pB2123pB2123pB2123pB2124pB0123pB0125f1f0O2n2001000000121000000pB2123pB0125pB0123f1f0O2n2101000000121000000pB2123Q1VQ11Q10f3Q1FO3Q1VQ3XQ1VQ11Q10f3Q3[O3Q1VQ3YQ11Q10f3Q1IO3O2O2O2O2Q1VQ11Q10f4Q1FO3Q1VQ11Q10f4Q1=O3Q1VQ11Q10f4Q3[O3Q1VQ11Q10f4Q1?O3Q11Q10f4Q1IO3O2O2O2Q11g00]WS4`g00_6S4af8f7f6f5f4O5g00`bS4bf8f7Q1AQ1NQ1?Q19Q1<Q1BO1O1S4cg00bAS4dQ4cf8O2O7O3f0Q3Zg00cbS4eQ10Q1FQ10Q11Q12Q13f0f8O2Q14O3Q11Q4`Q4af;f:f9f1f7O5Q4bf;f:Q1AQ1NQ1?Q4cQ4dQ4cf;O2O7S4fO3pB1123i2<2ctpB012<Q11Q12Q13Q1Ff7O2Q14O3Q1VQ11Q10f8Q19Q1:O1O3Q1VQ11Q10f8Q1=O3Q1VQ11Q10f8Q1?O3S4gQ1VQ11Q10f8Q1AO3Q11Q10f8Q1CO3O2O2O2Q11Q4`Q4af;f:f9Q1Ff7O5Q4fO3f4Q11Q10f9Q19Q1:O1O3Q4eQ10Q19Q1:O1Q10Q11Q12Q13Q1Ff0O2Q14O3S4hQ11Q4`Q4af>f=f1Q1Ff:O5Q4bf>f=Q1AQ1NQ1?Q4cQ4dQ4cf>O2O7S4iO3pB1123i2=2bdpB012=Q11Q12Q13Q1FQ19Q1:O1O2Q14O3Q1EQ1Ff9O2Q12Q12Q11Q4`Q4bf?f>Q12Q10Q18g00d@S4jQ10Q10Q12g00d]Q10Q10O2S4kQ18Q1FQ3[O2S4lg00e=S4mQ10Q10Q12Q10f0Q1IQ1=n0100000020000Q1AO4S4nQ4mQ10Q10Q12Q10Q1DQ18f;Q1FO2O1g00e]S4oQ1FQ1?O2S4pQ1Fn0100000020000Q12Q10Q1EQ19Q1:O1Q1AO2Q1AQ19Q1:O1n0100000020000S4qO4n0100000020000S4rO3S4sQ1CO2Q1AQ4sn0100000020001S4tg00f:S4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q4rO3Q1=O2S4vQ1=O2Q18Q4vQ1FO2O2Q4mQ10Q10Q4oQ4vQ1?O2g00fWS4wQ12Q10Q1DQ18g00g4S4xQ4vQ1?O2Q1FO2O1Q4wQ12Q10Q18Q4vQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ4vQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S4yQ19Q1:O1O2Q4yn0100000020101S4zQ19Q1:O1O2O4Q4mQ10Q10Q4vQ4zO4n0100000020101S4{O3Q4jQ10Q10Q4{O3S4|g00gRS4}Q4|Q4tO2S4~Q12Q10g00goS50Q1AQ4~O2Q4}f?g00hLS51Q4~Q1AO2O2Q51Q4wQ4}f?Q4~O2Q19Q1GQ1GQ1:O1O1O1S52O2Q1AO2n0100000020101O7Q4bf?f>Q1AQ1IQ1?Q4cQ12Q10Q50Q1AQ4cO2S53Q4}f?Q51Q4cQ1AO2S54O2Q51Q4wQ4}f?Q4cO2Q52O2Q1AO2n0100000020000O7S55O3f0Q1DQ18f:Q1FO2O1S56Q12Q12Q11Q4`Q4bf@f?Q12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ4mQ10Q10Q1IQ1AO4S57Q4mQ10Q10Q12Q10f0Q4pQ1Fn0100000020000S58Q4qO4S59n0100000020000S5:O3S5;Q1CO2Q1AQ5;n0100000020001S5<Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q5:O3Q1=O2S5=Q1=O2Q18Q5=Q1FO2O2Q4mQ10Q10Q4oQ5=Q1?O2Q4wQ12Q10Q1DQ18Q4xQ5=Q1?O2Q1FO2O1Q4wQ12Q10Q18Q5=Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ5=Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S5>Q19Q1:O1O2Q5>n0100000020101S5?Q19Q1:O1O2O4Q4mQ10Q10Q5=Q5?O4n0100000020101S5@O3Q4jQ10Q10Q5@O3S5AQ4}Q5AQ5<O2S5BQ12Q10Q50Q1AQ5BO2Q4}f@Q51Q5BQ1AO2O2Q51Q4wQ4}f@Q5BO2Q52O2Q1AO2n0100000020101O7Q4bf@f?Q1AQ1IQ1?Q4cQ12Q10Q53Q4}f@Q54O2Q51Q4wQ4}f@Q4cO2Q52O2Q1AO2n0100000020000O7S5CO3f0Q4^Q4`Q4bf?f>Q1AQ1IQ1?Q4cQ4}f?Q1?O2O7O2S5DQ11Q4`Q4bf?f>Q12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ57Q4mQ10Q10Q4pQ4qO4S5En0100000020000S5FO3S5GQ1CO2Q1AQ5Gn0100000020001S5HQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q5FO3Q1=O2S5IQ1=O2Q18Q5IQ1FO2O2Q4mQ10Q10Q4oQ5IQ1?O2Q4wQ12Q10Q1DQ18Q4xQ5IQ1?O2Q1FO2O1Q4wQ12Q10Q18Q5IQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ5IQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S5JQ19Q1:O1O2Q5Jn0100000020101S5KQ19Q1:O1O2O4Q4mQ10Q10Q5IQ5KO4n0100000020101S5LO3Q4jQ10Q10Q5LO3S5MQ4}Q5MQ5HO2S5NQ12Q10Q50Q1AQ5NO2Q4}f?Q51Q5NQ1AO2O2Q51Q4wQ4}f?Q5NO2Q52O2Q1AO2n0100000020101O7Q55O3eQ5DQ11Q4`Q4bf?f>Q12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ57Q4mQ10Q10Q1FQ4qO4S5On0100000020000S5PO3S5QQ1CO2Q1AQ5Qn0100000020001S5RQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q5PO3Q1=O2S5SQ1=O2Q18Q5SQ1FO2O2Q4mQ10Q10Q4oQ5SQ1?O2Q4wQ12Q10Q1DQ18Q4xQ5SQ1?O2Q1FO2O1Q4wQ12Q10Q18Q5SQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ5SQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S5TQ19Q1:O1O2Q5Tn0100000020101S5UQ19Q1:O1O2O4Q4mQ10Q10Q5SQ5UO4n0100000020101S5VO3Q4jQ10Q10Q5VO3S5WQ4}Q5WQ5RO2S5XQ12Q10Q50Q1AQ5XO2Q4}f?Q51Q5XQ1AO2O2Q51Q4wQ4}f?Q5XO2Q52O2Q1AO2n0100000020101O7Q55O3en0112601020101pB2126Q56Q12Q12Q11Q4`Q4bf@f?Q12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ4mQ10Q10Q1=Q1AO4S5YQ59n0100000020000S5ZO3S5[Q1CO2Q1AQ5[n0100000020001S5\Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q5ZO3Q1=O2S5]Q1=O2Q18Q5]Q1FO2O2Q4mQ10Q10Q4oQ5]Q1?O2Q4wQ12Q10Q1DQ18Q4xQ5]Q1?O2Q1FO2O1Q4wQ12Q10Q18Q5]Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ5]Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S5^Q19Q1:O1O2Q5^n0100000020101S5_Q19Q1:O1O2O4Q4mQ10Q10Q5]Q5_O4n0100000020101S5`O3Q4jQ10Q10Q5`O3S5aQ4}Q5aQ5\O2S5bQ12Q10Q50Q1AQ5bO2Q4}f@Q51Q5bQ1AO2O2Q51Q4wQ4}f@Q5bO2Q52O2Q1AO2n0100000020101O7Q5CO3f0Q5DQ11Q4`Q4bf?f>Q12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ5YQ5En0100000020000S5cO3S5dQ1CO2Q1AQ5dn0100000020001S5eQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q5cO3Q1=O2S5fQ1=O2Q18Q5fQ1FO2O2Q4mQ10Q10Q4oQ5fQ1?O2Q4wQ12Q10Q1DQ18Q4xQ5fQ1?O2Q1FO2O1Q4wQ12Q10Q18Q5fQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ5fQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S5gQ19Q1:O1O2Q5gn0100000020101S5hQ19Q1:O1O2O4Q4mQ10Q10Q5fQ5hO4n0100000020101S5iO3Q4jQ10Q10Q5iO3S5jQ4}Q5jQ5eO2S5kQ12Q10Q50Q1AQ5kO2Q4}f?Q51Q5kQ1AO2O2Q51Q4wQ4}f?Q5kO2Q52O2Q1AO2n0100000020101O7Q55O3eQ5DQ11Q4`Q4bf?f>Q12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ5YQ5On0100000020000S5lO3S5mQ1CO2Q1AQ5mn0100000020001S5nQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q5lO3Q1=O2S5oQ1=O2Q18Q5oQ1FO2O2Q4mQ10Q10Q4oQ5oQ1?O2Q4wQ12Q10Q1DQ18Q4xQ5oQ1?O2Q1FO2O1Q4wQ12Q10Q18Q5oQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ5oQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S5pQ19Q1:O1O2Q5pn0100000020101S5qQ19Q1:O1O2O4Q4mQ10Q10Q5oQ5qO4n0100000020101S5rO3Q4jQ10Q10Q5rO3S5sQ4}Q5sQ5nO2S5tQ12Q10Q50Q1AQ5tO2Q4}f?Q51Q5tQ1AO2O2Q51Q4wQ4}f?Q5tO2Q52O2Q1AO2n0100000020101O7Q55O3en0112601020101pB2126n0112601020101pB2126Q11Q4`Q4af=f<Q19Q1:O1Q1Ff9O5Q4bf=f<Q1AQ1NQ1?Q4cQ4dQ4cf=O2O7S5uO3epB0123f:f0f2O7pB0124f0O1Q1VQ11Q10f9Q1=O3Q1VQ11Q10f9Q1?O3S5vQ1VQ11Q10f9Q1AO3Q11Q10f9Q1CO3O2O2O2Q1VQ1eQ1gQ11Q4`Q4af=f<f;Q1Ff9O5Q5uO3f0Q11Q10f;Q1=O3S5wQ4eQ10Q1=Q10Q4hQ11Q4`Q4af@f?f1Q1Ff<O5Q4bf@f?Q1AQ1NQ1?Q4cQ4dQ4cf@O2O7S5xO3pB1123pB012=Q11Q12Q13Q1FQ1=O2Q14O3Q1EQ1Ff;O2Q12Q12Q11Q4`Q4bfAf@Q12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ4nQ4mQ10Q10Q12Q10Q1DQ18f=Q1FO2O1Q4pQ1Fn0100000020000Q12Q10Q1EQ1=Q1AO2Q1AQ1=n0100000020000S5yO4n0100000020000S5zO3S5{Q1CO2Q1AQ5{n0100000020001S5|Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q5zO3Q1=O2S5}Q1=O2Q18Q5}Q1FO2O2Q4mQ10Q10Q4oQ5}Q1?O2Q4wQ12Q10Q1DQ18Q4xQ5}Q1?O2Q1FO2O1Q4wQ12Q10Q18Q5}Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ5}Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S5~Q19Q1:O1O2Q5~n0100000020101S60Q19Q1:O1O2O4Q4mQ10Q10Q5}Q60O4n0100000020101S61O3Q4jQ10Q10Q61O3S62Q4}Q62Q5|O2S63Q12Q10Q50Q1AQ63O2Q4}fAQ51Q63Q1AO2O2Q51Q4wQ4}fAQ63O2Q52O2Q1AO2n0100000020101O7Q4bfAf@Q1AQ1IQ1?Q4cQ12Q10Q53Q4}fAQ54O2Q51Q4wQ4}fAQ4cO2Q52O2Q1AO2n0100000020000O7S64O3f0Q1DQ18f<Q1FO2O1S65Q12Q12Q11Q4`Q4bfBfAQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ57Q4mQ10Q10Q58Q5yO4S66n0100000020000S67O3S68Q1CO2Q1AQ68n0100000020001S69Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q67O3Q1=O2S6:Q1=O2Q18Q6:Q1FO2O2Q4mQ10Q10Q4oQ6:Q1?O2Q4wQ12Q10Q1DQ18Q4xQ6:Q1?O2Q1FO2O1Q4wQ12Q10Q18Q6:Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ6:Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S6;Q19Q1:O1O2Q6;n0100000020101S6<Q19Q1:O1O2O4Q4mQ10Q10Q6:Q6<O4n0100000020101S6=O3Q4jQ10Q10Q6=O3S6>Q4}Q6>Q69O2S6?Q12Q10Q50Q1AQ6?O2Q4}fBQ51Q6?Q1AO2O2Q51Q4wQ4}fBQ6?O2Q52O2Q1AO2n0100000020101O7Q4bfBfAQ1AQ1IQ1?Q4cQ12Q10Q53Q4}fBQ54O2Q51Q4wQ4}fBQ4cO2Q52O2Q1AO2n0100000020000O7S6@O3f0Q4^Q4`Q4bfAf@Q1AQ1IQ1?Q4cQ4}fAQ1?O2O7O2S6AQ11Q4`Q4bfAf@Q12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ57Q4mQ10Q10Q4pQ5yO4S6Bn0100000020000S6CO3S6DQ1CO2Q1AQ6Dn0100000020001S6EQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q6CO3Q1=O2S6FQ1=O2Q18Q6FQ1FO2O2Q4mQ10Q10Q4oQ6FQ1?O2Q4wQ12Q10Q1DQ18Q4xQ6FQ1?O2Q1FO2O1Q4wQ12Q10Q18Q6FQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ6FQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S6GQ19Q1:O1O2Q6Gn0100000020101S6HQ19Q1:O1O2O4Q4mQ10Q10Q6FQ6HO4n0100000020101S6IO3Q4jQ10Q10Q6IO3S6JQ4}Q6JQ6EO2S6KQ12Q10Q50Q1AQ6KO2Q4}fAQ51Q6KQ1AO2O2Q51Q4wQ4}fAQ6KO2Q52O2Q1AO2n0100000020101O7Q64O3eQ6AQ11Q4`Q4bfAf@Q12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ57Q4mQ10Q10Q1FQ5yO4S6Ln0100000020000S6MO3S6NQ1CO2Q1AQ6Nn0100000020001S6OQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q6MO3Q1=O2S6PQ1=O2Q18Q6PQ1FO2O2Q4mQ10Q10Q4oQ6PQ1?O2Q4wQ12Q10Q1DQ18Q4xQ6PQ1?O2Q1FO2O1Q4wQ12Q10Q18Q6PQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ6PQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S6QQ19Q1:O1O2Q6Qn0100000020101S6RQ19Q1:O1O2O4Q4mQ10Q10Q6PQ6RO4n0100000020101S6SO3Q4jQ10Q10Q6SO3S6TQ4}Q6TQ6OO2S6UQ12Q10Q50Q1AQ6UO2Q4}fAQ51Q6UQ1AO2O2Q51Q4wQ4}fAQ6UO2Q52O2Q1AO2n0100000020101O7Q64O3en0112601020101pB2126Q65Q12Q12Q11Q4`Q4bfBfAQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ5YQ66n0100000020000S6VO3S6WQ1CO2Q1AQ6Wn0100000020001S6XQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q6VO3Q1=O2S6YQ1=O2Q18Q6YQ1FO2O2Q4mQ10Q10Q4oQ6YQ1?O2Q4wQ12Q10Q1DQ18Q4xQ6YQ1?O2Q1FO2O1Q4wQ12Q10Q18Q6YQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ6YQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S6ZQ19Q1:O1O2Q6Zn0100000020101S6[Q19Q1:O1O2O4Q4mQ10Q10Q6YQ6[O4n0100000020101S6\O3Q4jQ10Q10Q6\O3S6]Q4}Q6]Q6XO2S6^Q12Q10Q50Q1AQ6^O2Q4}fBQ51Q6^Q1AO2O2Q51Q4wQ4}fBQ6^O2Q52O2Q1AO2n0100000020101O7Q6@O3f0Q6AQ11Q4`Q4bfAf@Q12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ5YQ6Bn0100000020000S6_O3S6`Q1CO2Q1AQ6`n0100000020001S6aQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q6_O3Q1=O2S6bQ1=O2Q18Q6bQ1FO2O2Q4mQ10Q10Q4oQ6bQ1?O2Q4wQ12Q10Q1DQ18Q4xQ6bQ1?O2Q1FO2O1Q4wQ12Q10Q18Q6bQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ6bQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S6cQ19Q1:O1O2Q6cn0100000020101S6dQ19Q1:O1O2O4Q4mQ10Q10Q6bQ6dO4n0100000020101S6eO3Q4jQ10Q10Q6eO3S6fQ4}Q6fQ6aO2S6gQ12Q10Q50Q1AQ6gO2Q4}fAQ51Q6gQ1AO2O2Q51Q4wQ4}fAQ6gO2Q52O2Q1AO2n0100000020101O7Q64O3eQ6AQ11Q4`Q4bfAf@Q12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ5YQ6Ln0100000020000S6hO3S6iQ1CO2Q1AQ6in0100000020001S6jQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q6hO3Q1=O2S6kQ1=O2Q18Q6kQ1FO2O2Q4mQ10Q10Q4oQ6kQ1?O2Q4wQ12Q10Q1DQ18Q4xQ6kQ1?O2Q1FO2O1Q4wQ12Q10Q18Q6kQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ6kQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S6lQ19Q1:O1O2Q6ln0100000020101S6mQ19Q1:O1O2O4Q4mQ10Q10Q6kQ6mO4n0100000020101S6nO3Q4jQ10Q10Q6nO3S6oQ4}Q6oQ6jO2S6pQ12Q10Q50Q1AQ6pO2Q4}fAQ51Q6pQ1AO2O2Q51Q4wQ4}fAQ6pO2Q52O2Q1AO2n0100000020101O7Q64O3en0112601020101pB2126n0112601020101pB2126Q11Q4`Q4af?f>Q1=Q1Ff;O5Q4bf?f>Q1AQ1NQ1?Q4cQ4dQ4cf?O2O7S6qO3epB0123f<f0f4O7pB0124f0O1Q1VQ11Q10f;Q1?O3S6rQ1VQ11Q10f;Q1AO3Q11Q10f;Q1CO3O2O2S6sQ1VQ11Q10f<Q1?O3S6tQ1VQ11Q10f<Q1AO3Q11Q10f<Q1CO3O2S6uQ11Q4`Q4af?f>f=Q1Ff;O5Q6qO3f0Q11Q10f=Q1?O3S6vQ4eQ10Q1?Q10Q4hQ11Q4`Q4afBfAf1Q1Ff>O5Q4bfBfAQ1AQ1NQ1?Q4cQ4dQ4cfBO2O7S6wO3pB1123pB012=Q11Q12Q13Q1FQ1?O2Q14O3Q1EQ1Ff=O2S6xQ12Q12Q11Q4`Q4bfCfBQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ4nQ4mQ10Q10Q12Q10Q1DQ18f?Q1FO2O1S6yQ4pQ1Fn0100000020000Q12Q10Q1EQ1?Q1AO2Q1AQ1?n0100000020000S6zO4n0100000020000S6{O3S6|Q1CO2Q1AQ6|n0100000020001S6}Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q6{O3Q1=O2S6~Q1=O2Q18Q6~Q1FO2O2Q4mQ10Q10Q4oQ6~Q1?O2Q4wQ12Q10Q1DQ18Q4xQ6~Q1?O2Q1FO2O1Q4wQ12Q10Q18Q6~Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ6~Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S70Q19Q1:O1O2Q70n0100000020101S71Q19Q1:O1O2O4Q4mQ10Q10Q6~Q71O4n0100000020101S72O3Q4jQ10Q10Q72O3S73Q4}Q73Q6}O2S74Q12Q10Q50Q1AQ74O2Q4}fCQ51Q74Q1AO2O2Q51Q4wQ4}fCQ74O2Q52O2Q1AO2n0100000020101O7Q4bfCfBQ1AQ1IQ1?Q4cQ12Q10Q53Q4}fCQ54O2Q51Q4wQ4}fCQ4cO2Q52O2Q1AO2n0100000020000O7S75O3f0Q1DQ18f>Q1FO2O1S76Q12Q12Q11Q4`Q4bfDfCQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ57Q4mQ10Q10Q58Q6zO4S77n0100000020000S78O3S79Q1CO2Q1AQ79n0100000020001S7:Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q78O3Q1=O2S7;Q1=O2Q18Q7;Q1FO2O2Q4mQ10Q10Q4oQ7;Q1?O2Q4wQ12Q10Q1DQ18Q4xQ7;Q1?O2Q1FO2O1Q4wQ12Q10Q18Q7;Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ7;Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S7<Q19Q1:O1O2Q7<n0100000020101S7=Q19Q1:O1O2O4Q4mQ10Q10Q7;Q7=O4n0100000020101S7>O3Q4jQ10Q10Q7>O3S7?Q4}Q7?Q7:O2S7@Q12Q10Q50Q1AQ7@O2Q4}fDQ51Q7@Q1AO2O2Q51Q4wQ4}fDQ7@O2Q52O2Q1AO2n0100000020101O7Q4bfDfCQ1AQ1IQ1?Q4cQ12Q10Q53Q4}fDQ54O2Q51Q4wQ4}fDQ4cO2Q52O2Q1AO2n0100000020000O7S7AO3f0Q4^Q4`Q4bfCfBQ1AQ1IQ1?Q4cQ4}fCQ1?O2O7O2S7BQ11Q4`Q4bfCfBQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ57Q4mQ10Q10Q4pQ6zO4S7Cn0100000020000S7DO3S7EQ1CO2Q1AQ7En0100000020001S7FQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q7DO3Q1=O2S7GQ1=O2Q18Q7GQ1FO2O2Q4mQ10Q10Q4oQ7GQ1?O2Q4wQ12Q10Q1DQ18Q4xQ7GQ1?O2Q1FO2O1Q4wQ12Q10Q18Q7GQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ7GQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S7HQ19Q1:O1O2Q7Hn0100000020101S7IQ19Q1:O1O2O4Q4mQ10Q10Q7GQ7IO4n0100000020101S7JO3Q4jQ10Q10Q7JO3S7KQ4}Q7KQ7FO2S7LQ12Q10Q50Q1AQ7LO2Q4}fCQ51Q7LQ1AO2O2Q51Q4wQ4}fCQ7LO2Q52O2Q1AO2n0100000020101O7Q75O3eQ7BQ11Q4`Q4bfCfBQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ57Q4mQ10Q10Q1FQ6zO4S7Mn0100000020000S7NO3S7OQ1CO2Q1AQ7On0100000020001S7PQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q7NO3Q1=O2S7QQ1=O2Q18Q7QQ1FO2O2Q4mQ10Q10Q4oQ7QQ1?O2Q4wQ12Q10Q1DQ18Q4xQ7QQ1?O2Q1FO2O1Q4wQ12Q10Q18Q7QQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ7QQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S7RQ19Q1:O1O2Q7Rn0100000020101S7SQ19Q1:O1O2O4Q4mQ10Q10Q7QQ7SO4n0100000020101S7TO3Q4jQ10Q10Q7TO3S7UQ4}Q7UQ7PO2S7VQ12Q10Q50Q1AQ7VO2Q4}fCQ51Q7VQ1AO2O2Q51Q4wQ4}fCQ7VO2Q52O2Q1AO2n0100000020101O7Q75O3en0112601020101pB2126Q76Q12Q12Q11Q4`Q4bfDfCQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ5YQ77n0100000020000S7WO3S7XQ1CO2Q1AQ7Xn0100000020001S7YQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q7WO3Q1=O2S7ZQ1=O2Q18Q7ZQ1FO2O2Q4mQ10Q10Q4oQ7ZQ1?O2Q4wQ12Q10Q1DQ18Q4xQ7ZQ1?O2Q1FO2O1Q4wQ12Q10Q18Q7ZQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ7ZQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S7[Q19Q1:O1O2Q7[n0100000020101S7\Q19Q1:O1O2O4Q4mQ10Q10Q7ZQ7\O4n0100000020101S7]O3Q4jQ10Q10Q7]O3S7^Q4}Q7^Q7YO2S7_Q12Q10Q50Q1AQ7_O2Q4}fDQ51Q7_Q1AO2O2Q51Q4wQ4}fDQ7_O2Q52O2Q1AO2n0100000020101O7Q7AO3f0Q7BQ11Q4`Q4bfCfBQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ5YQ7Cn0100000020000S7`O3S7aQ1CO2Q1AQ7an0100000020001S7bQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q7`O3Q1=O2S7cQ1=O2Q18Q7cQ1FO2O2Q4mQ10Q10Q4oQ7cQ1?O2Q4wQ12Q10Q1DQ18Q4xQ7cQ1?O2Q1FO2O1Q4wQ12Q10Q18Q7cQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ7cQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S7dQ19Q1:O1O2Q7dn0100000020101S7eQ19Q1:O1O2O4Q4mQ10Q10Q7cQ7eO4n0100000020101S7fO3Q4jQ10Q10Q7fO3S7gQ4}Q7gQ7bO2S7hQ12Q10Q50Q1AQ7hO2Q4}fCQ51Q7hQ1AO2O2Q51Q4wQ4}fCQ7hO2Q52O2Q1AO2n0100000020101O7Q75O3eQ7BQ11Q4`Q4bfCfBQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ5YQ7Mn0100000020000S7iO3S7jQ1CO2Q1AQ7jn0100000020001S7kQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q7iO3Q1=O2S7lQ1=O2Q18Q7lQ1FO2O2Q4mQ10Q10Q4oQ7lQ1?O2Q4wQ12Q10Q1DQ18Q4xQ7lQ1?O2Q1FO2O1Q4wQ12Q10Q18Q7lQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ7lQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S7mQ19Q1:O1O2Q7mn0100000020101S7nQ19Q1:O1O2O4Q4mQ10Q10Q7lQ7nO4n0100000020101S7oO3Q4jQ10Q10Q7oO3S7pQ4}Q7pQ7kO2S7qQ12Q10Q50Q1AQ7qO2Q4}fCQ51Q7qQ1AO2O2Q51Q4wQ4}fCQ7qO2Q52O2Q1AO2n0100000020101O7Q75O3en0112601020101pB2126n0112601020101pB2126Q11Q4`Q4afAf@Q1?Q1Ff=O5Q4bfAf@Q1AQ1NQ1?Q4cQ4dQ4cfAO2O7S7rO3epB0123f>f0f6O7pB0124f0O1Q1VQ11Q10f=Q1AO3Q11Q10f=Q1CO3O2S7sQ1VQ11Q10f>Q1AO3S7tQ11Q10f>Q1CO3S7uQ11Q4`Q4afAf@f?Q1Ff=O5Q7rO3f0Q11Q10f?Q1AO3S7vQ4eQ10Q1AQ10Q4hQ11Q4`Q4afDfCf1Q1Ff@O5Q4bfDfCQ1AQ1NQ1?Q4cQ4dQ4cfDO2O7S7wO3pB1123pB012=S7xQ11Q12Q13Q1FQ1AO2Q14O3Q1EQ1Ff?O2S7yQ12Q12Q11Q4`Q4bfEfDQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ4nQ4mQ10Q10Q12Q10Q1DQ18fAQ1FO2O1S7zQ4pQ1Fn0100000020000S7{Q12Q10Q1EQ1AQ1AO2Q1AQ1An0100000020000S7|O4n0100000020001S7}O3S7~Q1CO2Q1AQ7~n0100000020001S80Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q7}O3Q1=O2S81Q1=O2Q18Q81Q1FO2O2Q4mQ10Q10Q4oQ81Q1?O2Q4wQ12Q10Q1DQ18Q4xQ81Q1?O2Q1FO2O1Q4wQ12Q10Q18Q81Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ81Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S82Q19Q1:O1O2Q82n0100000020101S83Q19Q1:O1O2O4Q4mQ10Q10Q81Q83O4n0100000020101S84O3Q4jQ10Q10Q84O3S85Q4}Q85Q80O2S86Q12Q10Q50Q1AQ86O2Q4}fEQ51Q86Q1AO2O2Q51Q4wQ4}fEQ86O2Q52O2Q1AO2n0100000020101O7Q4bfEfDQ1AQ1IQ1?Q4cQ12Q10Q53Q4}fEQ54O2Q51Q4wQ4}fEQ4cO2Q52O2Q1AO2n0100000020000O7S87O3f0Q1DQ18f@Q1FO2O1S88Q12Q12Q11Q4`Q4bfFfEQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ57Q4mQ10Q10Q58Q7|O4S89n0100000020000S8:O3S8;Q1CO2Q1AQ8;n0100000020001S8<Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q8:O3Q1=O2S8=Q1=O2Q18Q8=Q1FO2O2Q4mQ10Q10Q4oQ8=Q1?O2Q4wQ12Q10Q1DQ18Q4xQ8=Q1?O2Q1FO2O1Q4wQ12Q10Q18Q8=Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ8=Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S8>Q19Q1:O1O2Q8>n0100000020101S8?Q19Q1:O1O2O4Q4mQ10Q10Q8=Q8?O4n0100000020101S8@O3Q4jQ10Q10Q8@O3S8AQ4}Q8AQ8<O2S8BQ12Q10Q50Q1AQ8BO2Q4}fFQ51Q8BQ1AO2O2Q51Q4wQ4}fFQ8BO2Q52O2Q1AO2n0100000020101O7Q4bfFfEQ1AQ1IQ1?Q4cQ12Q10Q53Q4}fFQ54O2Q51Q4wQ4}fFQ4cO2Q52O2Q1AO2n0100000020000O7S8CO3f0Q4^Q4`Q4bfEfDQ1AQ1IQ1?Q4cQ4}fEQ1?O2O7O2S8DQ11Q4`Q4bfEfDQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ57Q4mQ10Q10Q4pQ7|O4S8En0100000020000S8FO3S8GQ1CO2Q1AQ8Gn0100000020001S8HQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q8FO3Q1=O2S8IQ1=O2Q18Q8IQ1FO2O2Q4mQ10Q10Q4oQ8IQ1?O2Q4wQ12Q10Q1DQ18Q4xQ8IQ1?O2Q1FO2O1Q4wQ12Q10Q18Q8IQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ8IQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S8JQ19Q1:O1O2Q8Jn0100000020101S8KQ19Q1:O1O2O4Q4mQ10Q10Q8IQ8KO4n0100000020101S8LO3Q4jQ10Q10Q8LO3S8MQ4}Q8MQ8HO2S8NQ12Q10Q50Q1AQ8NO2Q4}fEQ51Q8NQ1AO2O2Q51Q4wQ4}fEQ8NO2Q52O2Q1AO2n0100000020101O7Q87O3eQ8DQ11Q4`Q4bfEfDQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ57Q4mQ10Q10Q1FQ7|O4S8On0100000020000S8PO3S8QQ1CO2Q1AQ8Qn0100000020001S8RQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q8PO3Q1=O2S8SQ1=O2Q18Q8SQ1FO2O2Q4mQ10Q10Q4oQ8SQ1?O2Q4wQ12Q10Q1DQ18Q4xQ8SQ1?O2Q1FO2O1Q4wQ12Q10Q18Q8SQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ8SQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S8TQ19Q1:O1O2Q8Tn0100000020101S8UQ19Q1:O1O2O4Q4mQ10Q10Q8SQ8UO4n0100000020101S8VO3Q4jQ10Q10Q8VO3S8WQ4}Q8WQ8RO2S8XQ12Q10Q50Q1AQ8XO2Q4}fEQ51Q8XQ1AO2O2Q51Q4wQ4}fEQ8XO2Q52O2Q1AO2n0100000020101O7Q87O3en0112601020101pB2126Q88Q12Q12Q11Q4`Q4bfFfEQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ5YQ89n0100000020000S8YO3S8ZQ1CO2Q1AQ8Zn0100000020001S8[Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q8YO3Q1=O2S8\Q1=O2Q18Q8\Q1FO2O2Q4mQ10Q10Q4oQ8\Q1?O2Q4wQ12Q10Q1DQ18Q4xQ8\Q1?O2Q1FO2O1Q4wQ12Q10Q18Q8\Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ8\Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S8]Q19Q1:O1O2Q8]n0100000020101S8^Q19Q1:O1O2O4Q4mQ10Q10Q8\Q8^O4n0100000020101S8_O3Q4jQ10Q10Q8_O3S8`Q4}Q8`Q8[O2S8aQ12Q10Q50Q1AQ8aO2Q4}fFQ51Q8aQ1AO2O2Q51Q4wQ4}fFQ8aO2Q52O2Q1AO2n0100000020101O7Q8CO3f0Q8DQ11Q4`Q4bfEfDQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ5YQ8En0100000020000S8bO3S8cQ1CO2Q1AQ8cn0100000020001S8dQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q8bO3Q1=O2S8eQ1=O2Q18Q8eQ1FO2O2Q4mQ10Q10Q4oQ8eQ1?O2Q4wQ12Q10Q1DQ18Q4xQ8eQ1?O2Q1FO2O1Q4wQ12Q10Q18Q8eQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ8eQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S8fQ19Q1:O1O2Q8fn0100000020101S8gQ19Q1:O1O2O4Q4mQ10Q10Q8eQ8gO4n0100000020101S8hO3Q4jQ10Q10Q8hO3S8iQ4}Q8iQ8dO2S8jQ12Q10Q50Q1AQ8jO2Q4}fEQ51Q8jQ1AO2O2Q51Q4wQ4}fEQ8jO2Q52O2Q1AO2n0100000020101O7Q87O3eQ8DQ11Q4`Q4bfEfDQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ5YQ8On0100000020000S8kO3S8lQ1CO2Q1AQ8ln0100000020001S8mQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q8kO3Q1=O2S8nQ1=O2Q18Q8nQ1FO2O2Q4mQ10Q10Q4oQ8nQ1?O2Q4wQ12Q10Q1DQ18Q4xQ8nQ1?O2Q1FO2O1Q4wQ12Q10Q18Q8nQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ8nQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S8oQ19Q1:O1O2Q8on0100000020101S8pQ19Q1:O1O2O4Q4mQ10Q10Q8nQ8pO4n0100000020101S8qO3Q4jQ10Q10Q8qO3S8rQ4}Q8rQ8mO2S8sQ12Q10Q50Q1AQ8sO2Q4}fEQ51Q8sQ1AO2O2Q51Q4wQ4}fEQ8sO2Q52O2Q1AO2n0100000020101O7Q87O3en0112601020101pB2126n0112601020101pB2126Q11Q4`Q4afCfBQ1AQ1Ff?O5Q4bfCfBQ1AQ1NQ1?Q4cQ4dQ4cfCO2O7S8tO3epB0123f@f0f8O7pB0124f0O1Q11Q10f?Q1CO3S8uQ4eQ10Q1CQ7xQ11Q12Q13Q1FQ1CO2Q14O3Q7yQ12Q12Q11Q4`Q4bfEfDQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ4nQ4mQ10Q10Q7{Q12Q10Q1EQ1CQ1AO2Q1AQ1Cn0100000020000S8vO4n0100000020001S8wO3S8xQ1CO2Q1AQ8xn0100000020001S8yQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q8wO3Q1=O2S8zQ1=O2Q18Q8zQ1FO2O2Q4mQ10Q10Q4oQ8zQ1?O2Q4wQ12Q10Q1DQ18Q4xQ8zQ1?O2Q1FO2O1Q4wQ12Q10Q18Q8zQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ8zQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S8{Q19Q1:O1O2Q8{n0100000020101S8|Q19Q1:O1O2O4Q4mQ10Q10Q8zQ8|O4n0100000020101S8}O3Q4jQ10Q10Q8}O3S8~Q4}Q8~Q8yO2S90Q12Q10Q50Q1AQ90O2Q4}fEQ51Q90Q1AO2O2Q51Q4wQ4}fEQ90O2Q52O2Q1AO2n0100000020101O7Q87O3f0Q88Q12Q12Q11Q4`Q4bfFfEQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ57Q4mQ10Q10Q58Q8vO4S91n0100000020001S92O3S93Q1CO2Q1AQ93n0100000020001S94Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q92O3Q1=O2S95Q1=O2Q18Q95Q1FO2O2Q4mQ10Q10Q4oQ95Q1?O2Q4wQ12Q10Q1DQ18Q4xQ95Q1?O2Q1FO2O1Q4wQ12Q10Q18Q95Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ95Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S96Q19Q1:O1O2Q96n0100000020101S97Q19Q1:O1O2O4Q4mQ10Q10Q95Q97O4n0100000020101S98O3Q4jQ10Q10Q98O3S99Q4}Q99Q94O2S9:Q12Q10Q50Q1AQ9:O2Q4}fFQ51Q9:Q1AO2O2Q51Q4wQ4}fFQ9:O2Q52O2Q1AO2n0100000020101O7Q8CO3f0Q8DQ11Q4`Q4bfEfDQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ57Q4mQ10Q10Q4pQ8vO4S9;n0100000020000S9<O3S9=Q1CO2Q1AQ9=n0100000020001S9>Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q9<O3Q1=O2S9?Q1=O2Q18Q9?Q1FO2O2Q4mQ10Q10Q4oQ9?Q1?O2Q4wQ12Q10Q1DQ18Q4xQ9?Q1?O2Q1FO2O1Q4wQ12Q10Q18Q9?Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ9?Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S9@Q19Q1:O1O2Q9@n0100000020101S9AQ19Q1:O1O2O4Q4mQ10Q10Q9?Q9AO4n0100000020101S9BO3Q4jQ10Q10Q9BO3S9CQ4}Q9CQ9>O2S9DQ12Q10Q50Q1AQ9DO2Q4}fEQ51Q9DQ1AO2O2Q51Q4wQ4}fEQ9DO2Q52O2Q1AO2n0100000020101O7Q87O3eQ8DQ11Q4`Q4bfEfDQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ57Q4mQ10Q10Q1FQ8vO4S9En0100000020000S9FO3S9GQ1CO2Q1AQ9Gn0100000020001S9HQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q9FO3Q1=O2S9IQ1=O2Q18Q9IQ1FO2O2Q4mQ10Q10Q4oQ9IQ1?O2Q4wQ12Q10Q1DQ18Q4xQ9IQ1?O2Q1FO2O1Q4wQ12Q10Q18Q9IQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ9IQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S9JQ19Q1:O1O2Q9Jn0100000020101S9KQ19Q1:O1O2O4Q4mQ10Q10Q9IQ9KO4n0100000020101S9LO3Q4jQ10Q10Q9LO3S9MQ4}Q9MQ9HO2S9NQ12Q10Q50Q1AQ9NO2Q4}fEQ51Q9NQ1AO2O2Q51Q4wQ4}fEQ9NO2Q52O2Q1AO2n0100000020101O7Q87O3en0112601020101pB2126Q88Q12Q12Q11Q4`Q4bfFfEQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ5YQ91n0100000020001S9OO3S9PQ1CO2Q1AQ9Pn0100000020001S9QQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q9OO3Q1=O2S9RQ1=O2Q18Q9RQ1FO2O2Q4mQ10Q10Q4oQ9RQ1?O2Q4wQ12Q10Q1DQ18Q4xQ9RQ1?O2Q1FO2O1Q4wQ12Q10Q18Q9RQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ9RQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S9SQ19Q1:O1O2Q9Sn0100000020101S9TQ19Q1:O1O2O4Q4mQ10Q10Q9RQ9TO4n0100000020101S9UO3Q4jQ10Q10Q9UO3S9VQ4}Q9VQ9QO2S9WQ12Q10Q50Q1AQ9WO2Q4}fFQ51Q9WQ1AO2O2Q51Q4wQ4}fFQ9WO2Q52O2Q1AO2n0100000020101O7Q8CO3f0Q8DQ11Q4`Q4bfEfDQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ5YQ9;n0100000020000S9XO3S9YQ1CO2Q1AQ9Yn0100000020001S9ZQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q9XO3Q1=O2S9[Q1=O2Q18Q9[Q1FO2O2Q4mQ10Q10Q4oQ9[Q1?O2Q4wQ12Q10Q1DQ18Q4xQ9[Q1?O2Q1FO2O1Q4wQ12Q10Q18Q9[Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ9[Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S9\Q19Q1:O1O2Q9\n0100000020101S9]Q19Q1:O1O2O4Q4mQ10Q10Q9[Q9]O4n0100000020101S9^O3Q4jQ10Q10Q9^O3S9_Q4}Q9_Q9ZO2S9`Q12Q10Q50Q1AQ9`O2Q4}fEQ51Q9`Q1AO2O2Q51Q4wQ4}fEQ9`O2Q52O2Q1AO2n0100000020101O7Q87O3eQ8DQ11Q4`Q4bfEfDQ12Q10Q18Q4jQ10Q10Q12Q4kQ4lQ5YQ9En0100000020000S9aO3S9bQ1CO2Q1AQ9bn0100000020001S9cQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q9aO3Q1=O2S9dQ1=O2Q18Q9dQ1FO2O2Q4mQ10Q10Q4oQ9dQ1?O2Q4wQ12Q10Q1DQ18Q4xQ9dQ1?O2Q1FO2O1Q4wQ12Q10Q18Q9dQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ9dQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S9eQ19Q1:O1O2Q9en0100000020101S9fQ19Q1:O1O2O4Q4mQ10Q10Q9dQ9fO4n0100000020101S9gO3Q4jQ10Q10Q9gO3S9hQ4}Q9hQ9cO2S9iQ12Q10Q50Q1AQ9iO2Q4}fEQ51Q9iQ1AO2O2Q51Q4wQ4}fEQ9iO2Q52O2Q1AO2n0100000020101O7Q87O3en0112601020101pB2126n0112601020101pB2126Q11Q4`Q4afCfBQ1CQ1Ff?O5Q8tO3epB0123f@f0f8O7pB0124f0O1n200100000021100011000pB0124f0O1n200100000021100011000pB0124f0O1n200100000021100011000pB0124f0O1n200100000021100011000pB0123f6f0f4O7pB0124f0O1Q3\Q1VQ11Q10f6Q1=O3Q1VQ11Q10f6Q3[O3Q1VQ11Q10f6Q1?O3Q11Q10f6Q1IO3O2O2Q11Q4`Q4af:f9f8f7f6O5Q4bf:f9Q1AQ1NQ1?Q4cQ4dQ4cf:O2O7O3f0Q11Q10f7Q1=O3Q4eQ10Q1=Q10Q11Q12Q13f0f:O2Q14O3Q11Q4`Q4af=f<f;f1f9O5Q5uO3pB1123pB012<Q11Q12Q13Q1=f9O2Q14O3Q1VQ1dQ1hQ11Q4`Q4af=f<f;Q1=f9O5Q5uO3f6Q11Q10f;Q19Q1:O1O3Q4eQ10Q19Q1:O1Q10Q11Q12Q13Q1=f0O2Q14O3S9jQ11Q4`Q4af@f?f1Q1=f<O5Q5xO3pB1123pB012=Q11Q12Q13Q1=Q19Q1:O1O2Q14O3g00hiQ12Q3_Q12Q12p-0f0Q4_g00iEn0112600020000i2>1epB012>g00iaQ14f0O6S9kQ4_g00j=S9lQ11Q4`Q4af@f?Q19Q1:O1Q1=f<O5Q5xO3f0O2pB2124pB0123f<f0f2O7pB0124f0O1Q1VQ5wQ6sO2Q1VQ11Q10f<Q1=O3S9mQ1VQ6tQ6uO2S9nQ11Q4`Q4af?f>f=Q1=f;O5Q6qO3f0Q11Q10f=Q1=O3S9oQ4eQ10Q1=Q10Q9jQ11Q4`Q4afBfAf1Q1=f>O5Q6wO3pB1123pB012=Q11Q12Q13Q1=Q1=O2Q14O3Q9kQ4_Q9lQ11Q4`Q4afBfAQ1=Q1=f>O5Q6wO3f0O2pB2124pB0123f>f0f4O7pB0124f0O1Q1VQ6vQ7sO2S9pQ1VQ11Q10f>Q1?O3S9qQ1VQ7tQ7uO2S9rQ11Q4`Q4afAf@f?Q1=f=O5Q7rO3f0Q11Q10f?Q1?O3S9sQ4eQ10Q1?Q10Q9jQ11Q4`Q4afDfCf1Q1=f@O5Q7wO3pB1123pB012=Q11Q12Q13Q1=Q1?O2Q14O3Q9kQ4_Q9lQ11Q4`Q4afDfCQ1?Q1=f@O5Q7wO3f0O2pB2124pB0123f@f0f6O7pB0124f0O1Q1VQ7vQ8uO2S9tQ1VQ11Q10f@Q1AO3S9uQ11Q10f@Q1CO3S9vQ11Q4`Q4afCfBfAQ1=f?O5Q8tO3f0Q11Q10fAQ1AO3S9wQ4eQ10Q1AQ10Q9jQ11Q4`Q4afFfEf1Q1=fBO5Q4bfFfEQ1AQ1NQ1?Q4cQ4dQ4cfFO2O7S9xO3pB1123pB012=S9yQ11Q12Q13Q1=Q1AO2Q14O3Q1EQ1FfAO2S9zQ12Q12Q11Q4`Q4bfGfFQ12Q10Q18Q4jQ10Q10Q12Q4kQ18Q1=Q3[O2S9{Q4nQ4mQ10Q10Q12Q10Q1DQ18fCQ1FO2O1S9|Q4oQ1=Q1?O2S9}Q1=n0100000020000S9~Q7|O4n0100000020001S:0O3S:1Q1CO2Q1AQ:1n0100000020001S:2Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q:0O3Q1=O2S:3Q1=O2Q18Q:3Q1FO2O2Q4mQ10Q10Q4oQ:3Q1?O2Q4wQ12Q10Q1DQ18Q4xQ:3Q1?O2Q1FO2O1Q4wQ12Q10Q18Q:3Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ:3Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S:4Q19Q1:O1O2Q:4n0100000020101S:5Q19Q1:O1O2O4Q4mQ10Q10Q:3Q:5O4n0100000020101S:6O3Q4jQ10Q10Q:6O3S:7Q4}Q:7Q:2O2S:8Q12Q10Q50Q1AQ:8O2Q4}fGQ51Q:8Q1AO2O2Q51Q4wQ4}fGQ:8O2Q52O2Q1AO2n0100000020101O7Q4bfGfFQ1AQ1IQ1?Q4cQ12Q10Q53Q4}fGQ54O2Q51Q4wQ4}fGQ4cO2Q52O2Q1AO2n0100000020000O7S:9O3f0Q1DQ18fBQ1FO2O1S::Q12Q12Q11Q4`Q4bfHfGQ12Q10Q18Q4jQ10Q10Q12Q4kQ9{Q57Q4mQ10Q10Q12Q10f0Q9}Q1=n0100000020000S:;Q7|O4S:<n0100000020001S:=O3S:>Q1CO2Q1AQ:>n0100000020001S:?Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q:=O3Q1=O2S:@Q1=O2Q18Q:@Q1FO2O2Q4mQ10Q10Q4oQ:@Q1?O2Q4wQ12Q10Q1DQ18Q4xQ:@Q1?O2Q1FO2O1Q4wQ12Q10Q18Q:@Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ:@Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S:AQ19Q1:O1O2Q:An0100000020101S:BQ19Q1:O1O2O4Q4mQ10Q10Q:@Q:BO4n0100000020101S:CO3Q4jQ10Q10Q:CO3S:DQ4}Q:DQ:?O2S:EQ12Q10Q50Q1AQ:EO2Q4}fHQ51Q:EQ1AO2O2Q51Q4wQ4}fHQ:EO2Q52O2Q1AO2n0100000020101O7Q4bfHfGQ1AQ1IQ1?Q4cQ12Q10Q53Q4}fHQ54O2Q51Q4wQ4}fHQ4cO2Q52O2Q1AO2n0100000020000O7S:FO3f0Q4^Q4`Q4bfGfFQ1AQ1IQ1?Q4cQ4}fGQ1?O2O7O2S:GQ11Q4`Q4bfGfFQ12Q10Q18Q4jQ10Q10Q12Q4kQ9{Q57Q4mQ10Q10Q9}Q7|O4S:Hn0100000020000S:IO3S:JQ1CO2Q1AQ:Jn0100000020001S:KQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q:IO3Q1=O2S:LQ1=O2Q18Q:LQ1FO2O2Q4mQ10Q10Q4oQ:LQ1?O2Q4wQ12Q10Q1DQ18Q4xQ:LQ1?O2Q1FO2O1Q4wQ12Q10Q18Q:LQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ:LQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S:MQ19Q1:O1O2Q:Mn0100000020101S:NQ19Q1:O1O2O4Q4mQ10Q10Q:LQ:NO4n0100000020101S:OO3Q4jQ10Q10Q:OO3S:PQ4}Q:PQ:KO2S:QQ12Q10Q50Q1AQ:QO2Q4}fGQ51Q:QQ1AO2O2Q51Q4wQ4}fGQ:QO2Q52O2Q1AO2n0100000020101O7Q:9O3eQ:GQ11Q4`Q4bfGfFQ12Q10Q18Q4jQ10Q10Q12Q4kQ9{Q57Q4mQ10Q10Q1=Q7|O4S:Rn0100000020000S:SO3S:TQ1CO2Q1AQ:Tn0100000020001S:UQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q:SO3Q1=O2S:VQ1=O2Q18Q:VQ1FO2O2Q4mQ10Q10Q4oQ:VQ1?O2Q4wQ12Q10Q1DQ18Q4xQ:VQ1?O2Q1FO2O1Q4wQ12Q10Q18Q:VQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ:VQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S:WQ19Q1:O1O2Q:Wn0100000020101S:XQ19Q1:O1O2O4Q4mQ10Q10Q:VQ:XO4n0100000020101S:YO3Q4jQ10Q10Q:YO3S:ZQ4}Q:ZQ:UO2S:[Q12Q10Q50Q1AQ:[O2Q4}fGQ51Q:[Q1AO2O2Q51Q4wQ4}fGQ:[O2Q52O2Q1AO2n0100000020101O7Q:9O3en0112601020101pB2126Q::Q12Q12Q11Q4`Q4bfHfGQ12Q10Q18Q4jQ10Q10Q12Q4kQ9{Q5YQ:<n0100000020001S:\O3S:]Q1CO2Q1AQ:]n0100000020001S:^Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q:\O3Q1=O2S:_Q1=O2Q18Q:_Q1FO2O2Q4mQ10Q10Q4oQ:_Q1?O2Q4wQ12Q10Q1DQ18Q4xQ:_Q1?O2Q1FO2O1Q4wQ12Q10Q18Q:_Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ:_Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S:`Q19Q1:O1O2Q:`n0100000020101S:aQ19Q1:O1O2O4Q4mQ10Q10Q:_Q:aO4n0100000020101S:bO3Q4jQ10Q10Q:bO3S:cQ4}Q:cQ:^O2S:dQ12Q10Q50Q1AQ:dO2Q4}fHQ51Q:dQ1AO2O2Q51Q4wQ4}fHQ:dO2Q52O2Q1AO2n0100000020101O7Q:FO3f0Q:GQ11Q4`Q4bfGfFQ12Q10Q18Q4jQ10Q10Q12Q4kQ9{Q5YQ:Hn0100000020000S:eO3S:fQ1CO2Q1AQ:fn0100000020001S:gQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q:eO3Q1=O2S:hQ1=O2Q18Q:hQ1FO2O2Q4mQ10Q10Q4oQ:hQ1?O2Q4wQ12Q10Q1DQ18Q4xQ:hQ1?O2Q1FO2O1Q4wQ12Q10Q18Q:hQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ:hQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S:iQ19Q1:O1O2Q:in0100000020101S:jQ19Q1:O1O2O4Q4mQ10Q10Q:hQ:jO4n0100000020101S:kO3Q4jQ10Q10Q:kO3S:lQ4}Q:lQ:gO2S:mQ12Q10Q50Q1AQ:mO2Q4}fGQ51Q:mQ1AO2O2Q51Q4wQ4}fGQ:mO2Q52O2Q1AO2n0100000020101O7Q:9O3eQ:GQ11Q4`Q4bfGfFQ12Q10Q18Q4jQ10Q10Q12Q4kQ9{Q5YQ:Rn0100000020000S:nO3S:oQ1CO2Q1AQ:on0100000020001S:pQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q:nO3Q1=O2S:qQ1=O2Q18Q:qQ1FO2O2Q4mQ10Q10Q4oQ:qQ1?O2Q4wQ12Q10Q1DQ18Q4xQ:qQ1?O2Q1FO2O1Q4wQ12Q10Q18Q:qQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ:qQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S:rQ19Q1:O1O2Q:rn0100000020101S:sQ19Q1:O1O2O4Q4mQ10Q10Q:qQ:sO4n0100000020101S:tO3Q4jQ10Q10Q:tO3S:uQ4}Q:uQ:pO2S:vQ12Q10Q50Q1AQ:vO2Q4}fGQ51Q:vQ1AO2O2Q51Q4wQ4}fGQ:vO2Q52O2Q1AO2n0100000020101O7Q:9O3en0112601020101pB2126n0112601020101pB2126Q11Q4`Q4afEfDQ1AQ1=fAO5Q4bfEfDQ1AQ1NQ1?Q4cQ4dQ4cfEO2O7S:wO3epB0123fBf0f8O7pB0124f0O1Q11Q10fAQ1CO3S:xQ4eQ10Q1CQ9yQ11Q12Q13Q1=Q1CO2Q14O3Q9zQ12Q12Q11Q4`Q4bfGfFQ12Q10Q18Q4jQ10Q10Q12Q4kQ9{Q4nQ4mQ10Q10Q9~Q8vO4n0100000020001S:yO3S:zQ1CO2Q1AQ:zn0100000020001S:{Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q:yO3Q1=O2S:|Q1=O2Q18Q:|Q1FO2O2Q4mQ10Q10Q4oQ:|Q1?O2Q4wQ12Q10Q1DQ18Q4xQ:|Q1?O2Q1FO2O1Q4wQ12Q10Q18Q:|Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ:|Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S:}Q19Q1:O1O2Q:}n0100000020101S:~Q19Q1:O1O2O4Q4mQ10Q10Q:|Q:~O4n0100000020101S;0O3Q4jQ10Q10Q;0O3S;1Q4}Q;1Q:{O2S;2Q12Q10Q50Q1AQ;2O2Q4}fGQ51Q;2Q1AO2O2Q51Q4wQ4}fGQ;2O2Q52O2Q1AO2n0100000020101O7Q:9O3f0Q::Q12Q12Q11Q4`Q4bfHfGQ12Q10Q18Q4jQ10Q10Q12Q4kQ9{Q57Q4mQ10Q10Q:;Q8vO4S;3n0100000020001S;4O3S;5Q1CO2Q1AQ;5n0100000020001S;6Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q;4O3Q1=O2S;7Q1=O2Q18Q;7Q1FO2O2Q4mQ10Q10Q4oQ;7Q1?O2Q4wQ12Q10Q1DQ18Q4xQ;7Q1?O2Q1FO2O1Q4wQ12Q10Q18Q;7Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ;7Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S;8Q19Q1:O1O2Q;8n0100000020101S;9Q19Q1:O1O2O4Q4mQ10Q10Q;7Q;9O4n0100000020101S;:O3Q4jQ10Q10Q;:O3S;;Q4}Q;;Q;6O2S;<Q12Q10Q50Q1AQ;<O2Q4}fHQ51Q;<Q1AO2O2Q51Q4wQ4}fHQ;<O2Q52O2Q1AO2n0100000020101O7Q:FO3f0Q:GQ11Q4`Q4bfGfFQ12Q10Q18Q4jQ10Q10Q12Q4kQ9{Q57Q4mQ10Q10Q9}Q8vO4S;=n0100000020000S;>O3S;?Q1CO2Q1AQ;?n0100000020001S;@Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q;>O3Q1=O2S;AQ1=O2Q18Q;AQ1FO2O2Q4mQ10Q10Q4oQ;AQ1?O2Q4wQ12Q10Q1DQ18Q4xQ;AQ1?O2Q1FO2O1Q4wQ12Q10Q18Q;AQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ;AQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S;BQ19Q1:O1O2Q;Bn0100000020101S;CQ19Q1:O1O2O4Q4mQ10Q10Q;AQ;CO4n0100000020101S;DO3Q4jQ10Q10Q;DO3S;EQ4}Q;EQ;@O2S;FQ12Q10Q50Q1AQ;FO2Q4}fGQ51Q;FQ1AO2O2Q51Q4wQ4}fGQ;FO2Q52O2Q1AO2n0100000020101O7Q:9O3eQ:GQ11Q4`Q4bfGfFQ12Q10Q18Q4jQ10Q10Q12Q4kQ9{Q57Q4mQ10Q10Q1=Q8vO4S;Gn0100000020000S;HO3S;IQ1CO2Q1AQ;In0100000020001S;JQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q;HO3Q1=O2S;KQ1=O2Q18Q;KQ1FO2O2Q4mQ10Q10Q4oQ;KQ1?O2Q4wQ12Q10Q1DQ18Q4xQ;KQ1?O2Q1FO2O1Q4wQ12Q10Q18Q;KQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ;KQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S;LQ19Q1:O1O2Q;Ln0100000020101S;MQ19Q1:O1O2O4Q4mQ10Q10Q;KQ;MO4n0100000020101S;NO3Q4jQ10Q10Q;NO3S;OQ4}Q;OQ;JO2S;PQ12Q10Q50Q1AQ;PO2Q4}fGQ51Q;PQ1AO2O2Q51Q4wQ4}fGQ;PO2Q52O2Q1AO2n0100000020101O7Q:9O3en0112601020101pB2126Q::Q12Q12Q11Q4`Q4bfHfGQ12Q10Q18Q4jQ10Q10Q12Q4kQ9{Q5YQ;3n0100000020001S;QO3S;RQ1CO2Q1AQ;Rn0100000020001S;SQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q;QO3Q1=O2S;TQ1=O2Q18Q;TQ1FO2O2Q4mQ10Q10Q4oQ;TQ1?O2Q4wQ12Q10Q1DQ18Q4xQ;TQ1?O2Q1FO2O1Q4wQ12Q10Q18Q;TQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ;TQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S;UQ19Q1:O1O2Q;Un0100000020101S;VQ19Q1:O1O2O4Q4mQ10Q10Q;TQ;VO4n0100000020101S;WO3Q4jQ10Q10Q;WO3S;XQ4}Q;XQ;SO2S;YQ12Q10Q50Q1AQ;YO2Q4}fHQ51Q;YQ1AO2O2Q51Q4wQ4}fHQ;YO2Q52O2Q1AO2n0100000020101O7Q:FO3f0Q:GQ11Q4`Q4bfGfFQ12Q10Q18Q4jQ10Q10Q12Q4kQ9{Q5YQ;=n0100000020000S;ZO3S;[Q1CO2Q1AQ;[n0100000020001S;\Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q;ZO3Q1=O2S;]Q1=O2Q18Q;]Q1FO2O2Q4mQ10Q10Q4oQ;]Q1?O2Q4wQ12Q10Q1DQ18Q4xQ;]Q1?O2Q1FO2O1Q4wQ12Q10Q18Q;]Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ;]Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S;^Q19Q1:O1O2Q;^n0100000020101S;_Q19Q1:O1O2O4Q4mQ10Q10Q;]Q;_O4n0100000020101S;`O3Q4jQ10Q10Q;`O3S;aQ4}Q;aQ;\O2S;bQ12Q10Q50Q1AQ;bO2Q4}fGQ51Q;bQ1AO2O2Q51Q4wQ4}fGQ;bO2Q52O2Q1AO2n0100000020101O7Q:9O3eQ:GQ11Q4`Q4bfGfFQ12Q10Q18Q4jQ10Q10Q12Q4kQ9{Q5YQ;Gn0100000020000S;cO3S;dQ1CO2Q1AQ;dn0100000020001S;eQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q;cO3Q1=O2S;fQ1=O2Q18Q;fQ1FO2O2Q4mQ10Q10Q4oQ;fQ1?O2Q4wQ12Q10Q1DQ18Q4xQ;fQ1?O2Q1FO2O1Q4wQ12Q10Q18Q;fQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ;fQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S;gQ19Q1:O1O2Q;gn0100000020101S;hQ19Q1:O1O2O4Q4mQ10Q10Q;fQ;hO4n0100000020101S;iO3Q4jQ10Q10Q;iO3S;jQ4}Q;jQ;eO2S;kQ12Q10Q50Q1AQ;kO2Q4}fGQ51Q;kQ1AO2O2Q51Q4wQ4}fGQ;kO2Q52O2Q1AO2n0100000020101O7Q:9O3en0112601020101pB2126n0112601020101pB2126Q11Q4`Q4afEfDQ1CQ1=fAO5Q:wO3epB0123fBf0f8O7pB0124f0O1n200100001021100011000pB0124f0O1n200100001021100011000pB0124f0O1n200100001021100011000pB0124f0O1n200100001021100011000pB0123f8f0f6O7pB0124f0O1Q1VQ11Q10f7Q3[O3Q1VQ11Q10f7Q1?O3Q11Q10f7Q1IO3O2O2Q1VQ11Q10f8Q3[O3Q1VQ4gQ11Q10f8Q1IO3O2Q11Q4`Q4af<f;f:f9f8O5Q4bf<f;Q1AQ1NQ1?Q4cQ4dQ4cf<O2O7O3f0Q11Q10f9Q3[O3Q4eQ10Q3[Q10Q11Q12Q13f0f<O2Q14O3Q11Q4`Q4af?f>f=f1f;O5Q6qO3pB1123pB012<Q11Q12Q13Q3[f;O2Q14O3Q1VQ11Q10f<Q19Q1:O1O3Q1VQ9mQ9nO2Q11Q4`Q4af?f>f=Q3[f;O5Q6qO3f8Q11Q10f=Q19Q1:O1O3Q4eQ10Q19Q1:O1Q10Q11Q12Q13Q3[f0O2Q14O3S;lQ11Q4`Q4afBfAf1Q3[f>O5Q6wO3pB1123pB012=Q11Q12Q13Q3[Q19Q1:O1O2Q14O3Q6xQ12Q12Q11Q4`Q4bfCfBQ12Q10Q18Q4jQ10Q10Q12Q4kQ18Q3[Q3[O2S;mQ4nQ4mQ10Q10Q12Q10Q6yQ4oQ3[Q1?O2S;nQ3[n0100000020000Q4qO4n0100000020000S;oO3S;pQ1CO2Q1AQ;pn0100000020001S;qQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q;oO3Q1=O2S;rQ1=O2Q18Q;rQ1FO2O2Q4mQ10Q10Q4oQ;rQ1?O2Q4wQ12Q10Q1DQ18Q4xQ;rQ1?O2Q1FO2O1Q4wQ12Q10Q18Q;rQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ;rQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S;sQ19Q1:O1O2Q;sn0100000020101S;tQ19Q1:O1O2O4Q4mQ10Q10Q;rQ;tO4n0100000020101S;uO3Q4jQ10Q10Q;uO3S;vQ4}Q;vQ;qO2S;wQ12Q10Q50Q1AQ;wO2Q4}fCQ51Q;wQ1AO2O2Q51Q4wQ4}fCQ;wO2Q52O2Q1AO2n0100000020101O7Q75O3f0Q76Q12Q12Q11Q4`Q4bfDfCQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ57Q4mQ10Q10Q12Q10f0Q;nQ3[n0100000020000S;xQ4qO4S;yn0100000020000S;zO3S;{Q1CO2Q1AQ;{n0100000020001S;|Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q;zO3Q1=O2S;}Q1=O2Q18Q;}Q1FO2O2Q4mQ10Q10Q4oQ;}Q1?O2Q4wQ12Q10Q1DQ18Q4xQ;}Q1?O2Q1FO2O1Q4wQ12Q10Q18Q;}Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ;}Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S;~Q19Q1:O1O2Q;~n0100000020101S<0Q19Q1:O1O2O4Q4mQ10Q10Q;}Q<0O4n0100000020101S<1O3Q4jQ10Q10Q<1O3S<2Q4}Q<2Q;|O2S<3Q12Q10Q50Q1AQ<3O2Q4}fDQ51Q<3Q1AO2O2Q51Q4wQ4}fDQ<3O2Q52O2Q1AO2n0100000020101O7Q7AO3f0Q7BQ11Q4`Q4bfCfBQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ57Q4mQ10Q10Q;nQ4qO4S<4n0100000020000S<5O3S<6Q1CO2Q1AQ<6n0100000020001S<7Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q<5O3Q1=O2S<8Q1=O2Q18Q<8Q1FO2O2Q4mQ10Q10Q4oQ<8Q1?O2Q4wQ12Q10Q1DQ18Q4xQ<8Q1?O2Q1FO2O1Q4wQ12Q10Q18Q<8Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ<8Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S<9Q19Q1:O1O2Q<9n0100000020101S<:Q19Q1:O1O2O4Q4mQ10Q10Q<8Q<:O4n0100000020101S<;O3Q4jQ10Q10Q<;O3S<<Q4}Q<<Q<7O2S<=Q12Q10Q50Q1AQ<=O2Q4}fCQ51Q<=Q1AO2O2Q51Q4wQ4}fCQ<=O2Q52O2Q1AO2n0100000020101O7Q75O3eQ7BQ11Q4`Q4bfCfBQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ57Q4mQ10Q10Q3[Q4qO4S<>n0100000020000S<?O3S<@Q1CO2Q1AQ<@n0100000020001S<AQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q<?O3Q1=O2S<BQ1=O2Q18Q<BQ1FO2O2Q4mQ10Q10Q4oQ<BQ1?O2Q4wQ12Q10Q1DQ18Q4xQ<BQ1?O2Q1FO2O1Q4wQ12Q10Q18Q<BQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ<BQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S<CQ19Q1:O1O2Q<Cn0100000020101S<DQ19Q1:O1O2O4Q4mQ10Q10Q<BQ<DO4n0100000020101S<EO3Q4jQ10Q10Q<EO3S<FQ4}Q<FQ<AO2S<GQ12Q10Q50Q1AQ<GO2Q4}fCQ51Q<GQ1AO2O2Q51Q4wQ4}fCQ<GO2Q52O2Q1AO2n0100000020101O7Q75O3en0112601020101pB2126Q76Q12Q12Q11Q4`Q4bfDfCQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ5YQ;yn0100000020000S<HO3S<IQ1CO2Q1AQ<In0100000020001S<JQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q<HO3Q1=O2S<KQ1=O2Q18Q<KQ1FO2O2Q4mQ10Q10Q4oQ<KQ1?O2Q4wQ12Q10Q1DQ18Q4xQ<KQ1?O2Q1FO2O1Q4wQ12Q10Q18Q<KQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ<KQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S<LQ19Q1:O1O2Q<Ln0100000020101S<MQ19Q1:O1O2O4Q4mQ10Q10Q<KQ<MO4n0100000020101S<NO3Q4jQ10Q10Q<NO3S<OQ4}Q<OQ<JO2S<PQ12Q10Q50Q1AQ<PO2Q4}fDQ51Q<PQ1AO2O2Q51Q4wQ4}fDQ<PO2Q52O2Q1AO2n0100000020101O7Q7AO3f0Q7BQ11Q4`Q4bfCfBQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ5YQ<4n0100000020000S<QO3S<RQ1CO2Q1AQ<Rn0100000020001S<SQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q<QO3Q1=O2S<TQ1=O2Q18Q<TQ1FO2O2Q4mQ10Q10Q4oQ<TQ1?O2Q4wQ12Q10Q1DQ18Q4xQ<TQ1?O2Q1FO2O1Q4wQ12Q10Q18Q<TQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ<TQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S<UQ19Q1:O1O2Q<Un0100000020101S<VQ19Q1:O1O2O4Q4mQ10Q10Q<TQ<VO4n0100000020101S<WO3Q4jQ10Q10Q<WO3S<XQ4}Q<XQ<SO2S<YQ12Q10Q50Q1AQ<YO2Q4}fCQ51Q<YQ1AO2O2Q51Q4wQ4}fCQ<YO2Q52O2Q1AO2n0100000020101O7Q75O3eQ7BQ11Q4`Q4bfCfBQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ5YQ<>n0100000020000S<ZO3S<[Q1CO2Q1AQ<[n0100000020001S<\Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q<ZO3Q1=O2S<]Q1=O2Q18Q<]Q1FO2O2Q4mQ10Q10Q4oQ<]Q1?O2Q4wQ12Q10Q1DQ18Q4xQ<]Q1?O2Q1FO2O1Q4wQ12Q10Q18Q<]Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ<]Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S<^Q19Q1:O1O2Q<^n0100000020101S<_Q19Q1:O1O2O4Q4mQ10Q10Q<]Q<_O4n0100000020101S<`O3Q4jQ10Q10Q<`O3S<aQ4}Q<aQ<\O2S<bQ12Q10Q50Q1AQ<bO2Q4}fCQ51Q<bQ1AO2O2Q51Q4wQ4}fCQ<bO2Q52O2Q1AO2n0100000020101O7Q75O3en0112601020101pB2126n0112601020101pB2126Q11Q4`Q4afAf@Q19Q1:O1Q3[f=O5Q7rO3epB0123f>f0f2O7pB0124f0O1Q1VQ9oQ9pO2Q1VQ11Q10f>Q1=O3S<cQ1VQ9qQ9rO2S<dQ11Q4`Q4afAf@f?Q3[f=O5Q7rO3f0Q11Q10f?Q1=O3S<eQ4eQ10Q1=Q10Q;lQ11Q4`Q4afDfCf1Q3[f@O5Q7wO3pB1123pB012=Q11Q12Q13Q3[Q1=O2Q14O3Q7yQ12Q12Q11Q4`Q4bfEfDQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ4nQ4mQ10Q10Q12Q10Q7zQ;nQ3[n0100000020000Q5yO4n0100000020001S<fO3S<gQ1CO2Q1AQ<gn0100000020001S<hQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q<fO3Q1=O2S<iQ1=O2Q18Q<iQ1FO2O2Q4mQ10Q10Q4oQ<iQ1?O2Q4wQ12Q10Q1DQ18Q4xQ<iQ1?O2Q1FO2O1Q4wQ12Q10Q18Q<iQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ<iQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S<jQ19Q1:O1O2Q<jn0100000020101S<kQ19Q1:O1O2O4Q4mQ10Q10Q<iQ<kO4n0100000020101S<lO3Q4jQ10Q10Q<lO3S<mQ4}Q<mQ<hO2S<nQ12Q10Q50Q1AQ<nO2Q4}fEQ51Q<nQ1AO2O2Q51Q4wQ4}fEQ<nO2Q52O2Q1AO2n0100000020101O7Q87O3f0Q88Q12Q12Q11Q4`Q4bfFfEQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ57Q4mQ10Q10Q;xQ5yO4S<on0100000020000S<pO3S<qQ1CO2Q1AQ<qn0100000020001S<rQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q<pO3Q1=O2S<sQ1=O2Q18Q<sQ1FO2O2Q4mQ10Q10Q4oQ<sQ1?O2Q4wQ12Q10Q1DQ18Q4xQ<sQ1?O2Q1FO2O1Q4wQ12Q10Q18Q<sQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ<sQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S<tQ19Q1:O1O2Q<tn0100000020101S<uQ19Q1:O1O2O4Q4mQ10Q10Q<sQ<uO4n0100000020101S<vO3Q4jQ10Q10Q<vO3S<wQ4}Q<wQ<rO2S<xQ12Q10Q50Q1AQ<xO2Q4}fFQ51Q<xQ1AO2O2Q51Q4wQ4}fFQ<xO2Q52O2Q1AO2n0100000020101O7Q8CO3f0Q8DQ11Q4`Q4bfEfDQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ57Q4mQ10Q10Q;nQ5yO4S<yn0100000020000S<zO3S<{Q1CO2Q1AQ<{n0100000020001S<|Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q<zO3Q1=O2S<}Q1=O2Q18Q<}Q1FO2O2Q4mQ10Q10Q4oQ<}Q1?O2Q4wQ12Q10Q1DQ18Q4xQ<}Q1?O2Q1FO2O1Q4wQ12Q10Q18Q<}Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ<}Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S<~Q19Q1:O1O2Q<~n0100000020101S=0Q19Q1:O1O2O4Q4mQ10Q10Q<}Q=0O4n0100000020101S=1O3Q4jQ10Q10Q=1O3S=2Q4}Q=2Q<|O2S=3Q12Q10Q50Q1AQ=3O2Q4}fEQ51Q=3Q1AO2O2Q51Q4wQ4}fEQ=3O2Q52O2Q1AO2n0100000020101O7Q87O3eQ8DQ11Q4`Q4bfEfDQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ57Q4mQ10Q10Q3[Q5yO4S=4n0100000020000S=5O3S=6Q1CO2Q1AQ=6n0100000020001S=7Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q=5O3Q1=O2S=8Q1=O2Q18Q=8Q1FO2O2Q4mQ10Q10Q4oQ=8Q1?O2Q4wQ12Q10Q1DQ18Q4xQ=8Q1?O2Q1FO2O1Q4wQ12Q10Q18Q=8Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ=8Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S=9Q19Q1:O1O2Q=9n0100000020101S=:Q19Q1:O1O2O4Q4mQ10Q10Q=8Q=:O4n0100000020101S=;O3Q4jQ10Q10Q=;O3S=<Q4}Q=<Q=7O2S==Q12Q10Q50Q1AQ==O2Q4}fEQ51Q==Q1AO2O2Q51Q4wQ4}fEQ==O2Q52O2Q1AO2n0100000020101O7Q87O3en0112601020101pB2126Q88Q12Q12Q11Q4`Q4bfFfEQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ5YQ<on0100000020000S=>O3S=?Q1CO2Q1AQ=?n0100000020001S=@Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q=>O3Q1=O2S=AQ1=O2Q18Q=AQ1FO2O2Q4mQ10Q10Q4oQ=AQ1?O2Q4wQ12Q10Q1DQ18Q4xQ=AQ1?O2Q1FO2O1Q4wQ12Q10Q18Q=AQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ=AQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S=BQ19Q1:O1O2Q=Bn0100000020101S=CQ19Q1:O1O2O4Q4mQ10Q10Q=AQ=CO4n0100000020101S=DO3Q4jQ10Q10Q=DO3S=EQ4}Q=EQ=@O2S=FQ12Q10Q50Q1AQ=FO2Q4}fFQ51Q=FQ1AO2O2Q51Q4wQ4}fFQ=FO2Q52O2Q1AO2n0100000020101O7Q8CO3f0Q8DQ11Q4`Q4bfEfDQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ5YQ<yn0100000020000S=GO3S=HQ1CO2Q1AQ=Hn0100000020001S=IQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q=GO3Q1=O2S=JQ1=O2Q18Q=JQ1FO2O2Q4mQ10Q10Q4oQ=JQ1?O2Q4wQ12Q10Q1DQ18Q4xQ=JQ1?O2Q1FO2O1Q4wQ12Q10Q18Q=JQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ=JQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S=KQ19Q1:O1O2Q=Kn0100000020101S=LQ19Q1:O1O2O4Q4mQ10Q10Q=JQ=LO4n0100000020101S=MO3Q4jQ10Q10Q=MO3S=NQ4}Q=NQ=IO2S=OQ12Q10Q50Q1AQ=OO2Q4}fEQ51Q=OQ1AO2O2Q51Q4wQ4}fEQ=OO2Q52O2Q1AO2n0100000020101O7Q87O3eQ8DQ11Q4`Q4bfEfDQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ5YQ=4n0100000020000S=PO3S=QQ1CO2Q1AQ=Qn0100000020001S=RQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q=PO3Q1=O2S=SQ1=O2Q18Q=SQ1FO2O2Q4mQ10Q10Q4oQ=SQ1?O2Q4wQ12Q10Q1DQ18Q4xQ=SQ1?O2Q1FO2O1Q4wQ12Q10Q18Q=SQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ=SQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S=TQ19Q1:O1O2Q=Tn0100000020101S=UQ19Q1:O1O2O4Q4mQ10Q10Q=SQ=UO4n0100000020101S=VO3Q4jQ10Q10Q=VO3S=WQ4}Q=WQ=RO2S=XQ12Q10Q50Q1AQ=XO2Q4}fEQ51Q=XQ1AO2O2Q51Q4wQ4}fEQ=XO2Q52O2Q1AO2n0100000020101O7Q87O3en0112601020101pB2126n0112601020101pB2126Q11Q4`Q4afCfBQ1=Q3[f?O5Q8tO3epB0123f@f0f4O7pB0124f0O1Q1VQ9sQ9tO2S=YQ1VQ11Q10f@Q1?O3S=ZQ1VQ9uQ9vO2S=[Q11Q4`Q4afCfBfAQ3[f?O5Q8tO3f0Q11Q10fAQ1?O3S=\Q4eQ10Q1?Q10Q;lQ11Q4`Q4afFfEf1Q3[fBO5Q9xO3pB1123pB012=Q11Q12Q13Q3[Q1?O2Q14O3Q9zQ12Q12Q11Q4`Q4bfGfFQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ4nQ4mQ10Q10Q12Q10Q9|Q;nQ3[n0100000020000Q6zO4n0100000020001S=]O3S=^Q1CO2Q1AQ=^n0100000020001S=_Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q=]O3Q1=O2S=`Q1=O2Q18Q=`Q1FO2O2Q4mQ10Q10Q4oQ=`Q1?O2Q4wQ12Q10Q1DQ18Q4xQ=`Q1?O2Q1FO2O1Q4wQ12Q10Q18Q=`Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ=`Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S=aQ19Q1:O1O2Q=an0100000020101S=bQ19Q1:O1O2O4Q4mQ10Q10Q=`Q=bO4n0100000020101S=cO3Q4jQ10Q10Q=cO3S=dQ4}Q=dQ=_O2S=eQ12Q10Q50Q1AQ=eO2Q4}fGQ51Q=eQ1AO2O2Q51Q4wQ4}fGQ=eO2Q52O2Q1AO2n0100000020101O7Q:9O3f0Q::Q12Q12Q11Q4`Q4bfHfGQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ57Q4mQ10Q10Q;xQ6zO4S=fn0100000020001S=gO3S=hQ1CO2Q1AQ=hn0100000020001S=iQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q=gO3Q1=O2S=jQ1=O2Q18Q=jQ1FO2O2Q4mQ10Q10Q4oQ=jQ1?O2Q4wQ12Q10Q1DQ18Q4xQ=jQ1?O2Q1FO2O1Q4wQ12Q10Q18Q=jQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ=jQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S=kQ19Q1:O1O2Q=kn0100000020101S=lQ19Q1:O1O2O4Q4mQ10Q10Q=jQ=lO4n0100000020101S=mO3Q4jQ10Q10Q=mO3S=nQ4}Q=nQ=iO2S=oQ12Q10Q50Q1AQ=oO2Q4}fHQ51Q=oQ1AO2O2Q51Q4wQ4}fHQ=oO2Q52O2Q1AO2n0100000020101O7Q:FO3f0Q:GQ11Q4`Q4bfGfFQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ57Q4mQ10Q10Q;nQ6zO4S=pn0100000020000S=qO3S=rQ1CO2Q1AQ=rn0100000020001S=sQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q=qO3Q1=O2S=tQ1=O2Q18Q=tQ1FO2O2Q4mQ10Q10Q4oQ=tQ1?O2Q4wQ12Q10Q1DQ18Q4xQ=tQ1?O2Q1FO2O1Q4wQ12Q10Q18Q=tQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ=tQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S=uQ19Q1:O1O2Q=un0100000020101S=vQ19Q1:O1O2O4Q4mQ10Q10Q=tQ=vO4n0100000020101S=wO3Q4jQ10Q10Q=wO3S=xQ4}Q=xQ=sO2S=yQ12Q10Q50Q1AQ=yO2Q4}fGQ51Q=yQ1AO2O2Q51Q4wQ4}fGQ=yO2Q52O2Q1AO2n0100000020101O7Q:9O3eQ:GQ11Q4`Q4bfGfFQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ57Q4mQ10Q10Q3[Q6zO4S=zn0100000020000S={O3S=|Q1CO2Q1AQ=|n0100000020001S=}Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q={O3Q1=O2S=~Q1=O2Q18Q=~Q1FO2O2Q4mQ10Q10Q4oQ=~Q1?O2Q4wQ12Q10Q1DQ18Q4xQ=~Q1?O2Q1FO2O1Q4wQ12Q10Q18Q=~Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ=~Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S>0Q19Q1:O1O2Q>0n0100000020101S>1Q19Q1:O1O2O4Q4mQ10Q10Q=~Q>1O4n0100000020101S>2O3Q4jQ10Q10Q>2O3S>3Q4}Q>3Q=}O2S>4Q12Q10Q50Q1AQ>4O2Q4}fGQ51Q>4Q1AO2O2Q51Q4wQ4}fGQ>4O2Q52O2Q1AO2n0100000020101O7Q:9O3en0112601020101pB2126Q::Q12Q12Q11Q4`Q4bfHfGQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ5YQ=fn0100000020001S>5O3S>6Q1CO2Q1AQ>6n0100000020001S>7Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q>5O3Q1=O2S>8Q1=O2Q18Q>8Q1FO2O2Q4mQ10Q10Q4oQ>8Q1?O2Q4wQ12Q10Q1DQ18Q4xQ>8Q1?O2Q1FO2O1Q4wQ12Q10Q18Q>8Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ>8Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S>9Q19Q1:O1O2Q>9n0100000020101S>:Q19Q1:O1O2O4Q4mQ10Q10Q>8Q>:O4n0100000020101S>;O3Q4jQ10Q10Q>;O3S><Q4}Q><Q>7O2S>=Q12Q10Q50Q1AQ>=O2Q4}fHQ51Q>=Q1AO2O2Q51Q4wQ4}fHQ>=O2Q52O2Q1AO2n0100000020101O7Q:FO3f0Q:GQ11Q4`Q4bfGfFQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ5YQ=pn0100000020000S>>O3S>?Q1CO2Q1AQ>?n0100000020001S>@Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q>>O3Q1=O2S>AQ1=O2Q18Q>AQ1FO2O2Q4mQ10Q10Q4oQ>AQ1?O2Q4wQ12Q10Q1DQ18Q4xQ>AQ1?O2Q1FO2O1Q4wQ12Q10Q18Q>AQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ>AQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S>BQ19Q1:O1O2Q>Bn0100000020101S>CQ19Q1:O1O2O4Q4mQ10Q10Q>AQ>CO4n0100000020101S>DO3Q4jQ10Q10Q>DO3S>EQ4}Q>EQ>@O2S>FQ12Q10Q50Q1AQ>FO2Q4}fGQ51Q>FQ1AO2O2Q51Q4wQ4}fGQ>FO2Q52O2Q1AO2n0100000020101O7Q:9O3eQ:GQ11Q4`Q4bfGfFQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ5YQ=zn0100000020000S>GO3S>HQ1CO2Q1AQ>Hn0100000020001S>IQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q>GO3Q1=O2S>JQ1=O2Q18Q>JQ1FO2O2Q4mQ10Q10Q4oQ>JQ1?O2Q4wQ12Q10Q1DQ18Q4xQ>JQ1?O2Q1FO2O1Q4wQ12Q10Q18Q>JQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ>JQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S>KQ19Q1:O1O2Q>Kn0100000020101S>LQ19Q1:O1O2O4Q4mQ10Q10Q>JQ>LO4n0100000020101S>MO3Q4jQ10Q10Q>MO3S>NQ4}Q>NQ>IO2S>OQ12Q10Q50Q1AQ>OO2Q4}fGQ51Q>OQ1AO2O2Q51Q4wQ4}fGQ>OO2Q52O2Q1AO2n0100000020101O7Q:9O3en0112601020101pB2126n0112601020101pB2126Q11Q4`Q4afEfDQ1?Q3[fAO5Q:wO3epB0123fBf0f6O7pB0124f0O1Q1VQ9wQ:xO2S>PQ1VQ11Q10fBQ1AO3S>QQ11Q10fBQ1CO3S>RQ11Q4`Q4afEfDfCQ3[fAO5Q:wO3f0Q11Q10fCQ1AO3S>SQ4eQ10Q1AQ10Q;lQ11Q4`Q4afHfGf1Q3[fDO5Q4bfHfGQ1AQ1NQ1?Q4cQ4dQ4cfHO2O7S>TO3pB1123pB012=S>UQ11Q12Q13Q3[Q1AO2Q14O3Q1EQ1FfCO2Q12Q12Q11Q4`Q4bfIfHQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ4nQ4mQ10Q10Q12Q10Q1DQ18fEQ1FO2O1Q;nQ3[n0100000020000Q7|O4n0100000020001S>VO3S>WQ1CO2Q1AQ>Wn0100000020001S>XQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q>VO3Q1=O2S>YQ1=O2Q18Q>YQ1FO2O2Q4mQ10Q10Q4oQ>YQ1?O2Q4wQ12Q10Q1DQ18Q4xQ>YQ1?O2Q1FO2O1Q4wQ12Q10Q18Q>YQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ>YQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S>ZQ19Q1:O1O2Q>Zn0100000020101S>[Q19Q1:O1O2O4Q4mQ10Q10Q>YQ>[O4n0100000020101S>\O3Q4jQ10Q10Q>\O3S>]Q4}Q>]Q>XO2S>^Q12Q10Q50Q1AQ>^O2Q4}fIQ51Q>^Q1AO2O2Q51Q4wQ4}fIQ>^O2Q52O2Q1AO2n0100000020101O7Q4bfIfHQ1AQ1IQ1?Q4cQ12Q10Q53Q4}fIQ54O2Q51Q4wQ4}fIQ4cO2Q52O2Q1AO2n0100000020000O7S>_O3f0Q1DQ18fDQ1FO2O1S>`Q12Q12Q11Q4`Q4bfJfIQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ57Q4mQ10Q10Q;xQ7|O4S>an0100000020001S>bO3S>cQ1CO2Q1AQ>cn0100000020001S>dQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q>bO3Q1=O2S>eQ1=O2Q18Q>eQ1FO2O2Q4mQ10Q10Q4oQ>eQ1?O2Q4wQ12Q10Q1DQ18Q4xQ>eQ1?O2Q1FO2O1Q4wQ12Q10Q18Q>eQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ>eQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S>fQ19Q1:O1O2Q>fn0100000020101S>gQ19Q1:O1O2O4Q4mQ10Q10Q>eQ>gO4n0100000020101S>hO3Q4jQ10Q10Q>hO3S>iQ4}Q>iQ>dO2S>jQ12Q10Q50Q1AQ>jO2Q4}fJQ51Q>jQ1AO2O2Q51Q4wQ4}fJQ>jO2Q52O2Q1AO2n0100000020101O7Q4bfJfIQ1AQ1IQ1?Q4cQ12Q10Q53Q4}fJQ54O2Q51Q4wQ4}fJQ4cO2Q52O2Q1AO2n0100000020000O7S>kO3f0Q4^Q4`Q4bfIfHQ1AQ1IQ1?Q4cQ4}fIQ1?O2O7O2S>lQ11Q4`Q4bfIfHQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ57Q4mQ10Q10Q;nQ7|O4S>mn0100000020000S>nO3S>oQ1CO2Q1AQ>on0100000020001S>pQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q>nO3Q1=O2S>qQ1=O2Q18Q>qQ1FO2O2Q4mQ10Q10Q4oQ>qQ1?O2Q4wQ12Q10Q1DQ18Q4xQ>qQ1?O2Q1FO2O1Q4wQ12Q10Q18Q>qQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ>qQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S>rQ19Q1:O1O2Q>rn0100000020101S>sQ19Q1:O1O2O4Q4mQ10Q10Q>qQ>sO4n0100000020101S>tO3Q4jQ10Q10Q>tO3S>uQ4}Q>uQ>pO2S>vQ12Q10Q50Q1AQ>vO2Q4}fIQ51Q>vQ1AO2O2Q51Q4wQ4}fIQ>vO2Q52O2Q1AO2n0100000020101O7Q>_O3eQ>lQ11Q4`Q4bfIfHQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ57Q4mQ10Q10Q3[Q7|O4S>wn0100000020000S>xO3S>yQ1CO2Q1AQ>yn0100000020001S>zQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q>xO3Q1=O2S>{Q1=O2Q18Q>{Q1FO2O2Q4mQ10Q10Q4oQ>{Q1?O2Q4wQ12Q10Q1DQ18Q4xQ>{Q1?O2Q1FO2O1Q4wQ12Q10Q18Q>{Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ>{Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S>|Q19Q1:O1O2Q>|n0100000020101S>}Q19Q1:O1O2O4Q4mQ10Q10Q>{Q>}O4n0100000020101S>~O3Q4jQ10Q10Q>~O3S?0Q4}Q?0Q>zO2S?1Q12Q10Q50Q1AQ?1O2Q4}fIQ51Q?1Q1AO2O2Q51Q4wQ4}fIQ?1O2Q52O2Q1AO2n0100000020101O7Q>_O3en0112601020101pB2126Q>`Q12Q12Q11Q4`Q4bfJfIQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ5YQ>an0100000020001S?2O3S?3Q1CO2Q1AQ?3n0100000020001S?4Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q?2O3Q1=O2S?5Q1=O2Q18Q?5Q1FO2O2Q4mQ10Q10Q4oQ?5Q1?O2Q4wQ12Q10Q1DQ18Q4xQ?5Q1?O2Q1FO2O1Q4wQ12Q10Q18Q?5Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ?5Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S?6Q19Q1:O1O2Q?6n0100000020101S?7Q19Q1:O1O2O4Q4mQ10Q10Q?5Q?7O4n0100000020101S?8O3Q4jQ10Q10Q?8O3S?9Q4}Q?9Q?4O2S?:Q12Q10Q50Q1AQ?:O2Q4}fJQ51Q?:Q1AO2O2Q51Q4wQ4}fJQ?:O2Q52O2Q1AO2n0100000020101O7Q>kO3f0Q>lQ11Q4`Q4bfIfHQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ5YQ>mn0100000020000S?;O3S?<Q1CO2Q1AQ?<n0100000020001S?=Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q?;O3Q1=O2S?>Q1=O2Q18Q?>Q1FO2O2Q4mQ10Q10Q4oQ?>Q1?O2Q4wQ12Q10Q1DQ18Q4xQ?>Q1?O2Q1FO2O1Q4wQ12Q10Q18Q?>Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ?>Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S??Q19Q1:O1O2Q??n0100000020101S?@Q19Q1:O1O2O4Q4mQ10Q10Q?>Q?@O4n0100000020101S?AO3Q4jQ10Q10Q?AO3S?BQ4}Q?BQ?=O2S?CQ12Q10Q50Q1AQ?CO2Q4}fIQ51Q?CQ1AO2O2Q51Q4wQ4}fIQ?CO2Q52O2Q1AO2n0100000020101O7Q>_O3eQ>lQ11Q4`Q4bfIfHQ12Q10Q18Q4jQ10Q10Q12Q4kQ;mQ5YQ>wn0100000020000S?DO3S?EQ1CO2Q1AQ?En0100000020001S?FQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q?DO3Q1=O2S?GQ1=O2Q18Q?GQ1FO2O2Q4mQ10Q10Q4oQ?GQ1?O2Q4wQ12Q10Q1DQ18Q4xQ?GQ1?O2Q1FO2O1Q4wQ12Q10Q18Q?GQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ?GQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S?HQ19Q1:O1O2Q?Hn0100000020101S?IQ19Q1:O1O2O4Q4mQ10Q10Q?GQ?IO4n0100000020101S?JO3Q4jQ10Q10Q?JO3S?KQ4}Q?KQ?FO2S?LQ12Q10Q50Q1AQ?LO2Q4}fIQ51Q?LQ1AO2O2Q51Q4wQ4}fIQ?LO2Q52O2Q1AO2n0100000020101O7Q>_O3en0112601020101pB2126n0112601020101pB2126Q11Q4`Q4afGfFQ1AQ3[fCO5Q4bfGfFQ1AQ1NQ1?Q4cQ4dQ4cfGO2O7S?MO3epB0123fDf0f8O7pB0124f0O1Q11Q10fCQ1CO3S?NQ4eQ10Q1CQ>UQ11Q12Q13Q3[Q1CO2Q14O3Q9kQ4_Q9lQ11Q4`Q4afHfGQ1CQ3[fDO5Q>TO3f0O2pB2124pB0123fDf0f8O7pB0124f0O1n200100001021100011000pB0124f0O1n200100001021100011000pB0124f0O1n200100001021100011000pB0124f0O1n200100001021100011000pB0123f:f0f8O7pB0124f0O1Q1VQ5vQ11Q10f9Q1IO3O2Q1VQ1fQ3]Q11Q4`Q4af>f=f<f;f:O5Q4iO3f0Q6rQ4eQ10Q1?Q10Q11Q12Q13f0f>O2Q14O3Q11Q4`Q4afAf@f?f1f=O5Q7rO3pB1123pB012<S?OQ11Q12Q13Q1?f=O2Q14O3Q1VQ11Q10f>Q19Q1:O1O3S?PQ1VQ<cQ<dO2S?QQ11Q4`Q4afAf@f?Q1?f=O5Q7rO3f:Q11Q10f?Q19Q1:O1O3S?RQ4eQ10Q19Q1:O1Q10Q11Q12Q13Q1?f0O2Q14O3S?SQ11Q4`Q4afDfCf1Q1?f@O5Q7wO3pB1123pB012=Q11Q12Q13Q1?Q19Q1:O1O2Q14O3Q9kQ4_Q9lQ11Q4`Q4afDfCQ19Q1:O1Q1?f@O5Q7wO3f0O2pB2124pB0123f@f0f2O7pB0124f0O1Q1VQ<eQ=YO2S?TQ1VQ11Q10f@Q1=O3S?UQ1VQ=ZQ=[O2S?VQ11Q4`Q4afCfBfAQ1?f?O5Q8tO3f0Q11Q10fAQ1=O3S?WQ4eQ10Q1=Q10Q?SQ11Q4`Q4afFfEf1Q1?fBO5Q9xO3pB1123pB012=Q11Q12Q13Q1?Q1=O2Q14O3Q9kQ4_Q9lQ11Q4`Q4afFfEQ1=Q1?fBO5Q9xO3f0O2pB2124pB0123fBf0f4O7pB0124f0O1Q1VQ=\Q>PO2S?XQ1VQ11Q10fBQ1?O3S?YQ1VQ>QQ>RO2S?ZQ11Q4`Q4afEfDfCQ1?fAO5Q:wO3f0Q2pQ4eQ10Q1?Q10Q?SQ11Q4`Q4afHfGf1Q1?fDO5Q>TO3pB1123pB012=Q11Q12Q13Q1?Q1?O2Q14O3Q9kQ4_Q9lQ11Q4`Q4afHfGQ1?Q1?fDO5Q>TO3f0O2pB2124pB0123fDf0f6O7pB0124f0O1Q1VQ>SQ?NO2S?[Q1VQ2yQ11Q10fDQ1CO3S?\Q11Q4`Q4afGfFfEQ1?fCO5Q?MO3f0Q2}Q4eQ10Q1AQ10Q?SQ11Q4`Q4afJfIf1Q1?fFO5Q4bfJfIQ1AQ1NQ1?Q4cQ4dQ4cfJO2O7S?]O3pB1123pB012=S?^Q11Q12Q13Q1?Q1AO2Q14O3Q1EQ1FfEO2S?_Q12Q12Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQ18Q1?Q3[O2S?`Q4nQ4mQ10Q10Q12Q10Q1DQ18fGQ1FO2O1S?aQ4oQ1?Q1?O2S?bQ1?n0100000020000S?cQ7|O4n0100000020001S?dO3S?eQ1CO2Q1AQ?en0100000020001S?fQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q?dO3Q1=O2S?gQ1=O2Q18Q?gQ1FO2O2Q4mQ10Q10Q4oQ?gQ1?O2Q4wQ12Q10Q1DQ18Q4xQ?gQ1?O2Q1FO2O1Q4wQ12Q10Q18Q?gQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ?gQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S?hQ19Q1:O1O2Q?hn0100000020101S?iQ19Q1:O1O2O4Q4mQ10Q10Q?gQ?iO4n0100000020101S?jO3Q4jQ10Q10Q?jO3S?kQ4}Q?kQ?fO2S?lQ12Q10Q50Q1AQ?lO2Q4}fKQ51Q?lQ1AO2O2Q51Q4wQ4}fKQ?lO2Q52O2Q1AO2n0100000020101O7Q4bfKfJQ1AQ1IQ1?Q4cQ12Q10Q53Q4}fKQ54O2Q51Q4wQ4}fKQ4cO2Q52O2Q1AO2n0100000020000O7S?mO3f0Q1DQ18fFQ1FO2O1S?nQ12Q12Q11Q4`Q4bfLfKQ12Q10Q18Q4jQ10Q10Q12Q4kQ?`Q57Q4mQ10Q10Q12Q10f0Q?bQ1?n0100000020000S?oQ7|O4S?pn0100000020001S?qO3S?rQ1CO2Q1AQ?rn0100000020001S?sQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q?qO3Q1=O2S?tQ1=O2Q18Q?tQ1FO2O2Q4mQ10Q10Q4oQ?tQ1?O2Q4wQ12Q10Q1DQ18Q4xQ?tQ1?O2Q1FO2O1Q4wQ12Q10Q18Q?tQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ?tQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S?uQ19Q1:O1O2Q?un0100000020101S?vQ19Q1:O1O2O4Q4mQ10Q10Q?tQ?vO4n0100000020101S?wO3Q4jQ10Q10Q?wO3S?xQ4}Q?xQ?sO2S?yQ12Q10Q50Q1AQ?yO2Q4}fLQ51Q?yQ1AO2O2Q51Q4wQ4}fLQ?yO2Q52O2Q1AO2n0100000020101O7Q4bfLfKQ1AQ1IQ1?Q4cQ12Q10Q53Q4}fLQ54O2Q51Q4wQ4}fLQ4cO2Q52O2Q1AO2n0100000020000O7S?zO3f0Q4^Q4`Q4bfKfJQ1AQ1IQ1?Q4cQ4}fKQ1?O2O7O2S?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQ?`Q57Q4mQ10Q10Q?bQ7|O4S?|n0100000020000S?}O3S?~Q1CO2Q1AQ?~n0100000020001S@0Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q?}O3Q1=O2S@1Q1=O2Q18Q@1Q1FO2O2Q4mQ10Q10Q4oQ@1Q1?O2Q4wQ12Q10Q1DQ18Q4xQ@1Q1?O2Q1FO2O1Q4wQ12Q10Q18Q@1Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ@1Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S@2Q19Q1:O1O2Q@2n0100000020101S@3Q19Q1:O1O2O4Q4mQ10Q10Q@1Q@3O4n0100000020101S@4O3Q4jQ10Q10Q@4O3S@5Q4}Q@5Q@0O2S@6Q12Q10Q50Q1AQ@6O2Q4}fKQ51Q@6Q1AO2O2Q51Q4wQ4}fKQ@6O2Q52O2Q1AO2n0100000020101O7Q?mO3eQ?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQ?`Q57Q4mQ10Q10Q1?Q7|O4S@7n0100000020000S@8O3S@9Q1CO2Q1AQ@9n0100000020001S@:Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q@8O3Q1=O2S@;Q1=O2Q18Q@;Q1FO2O2Q4mQ10Q10Q4oQ@;Q1?O2Q4wQ12Q10Q1DQ18Q4xQ@;Q1?O2Q1FO2O1Q4wQ12Q10Q18Q@;Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ@;Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S@<Q19Q1:O1O2Q@<n0100000020101S@=Q19Q1:O1O2O4Q4mQ10Q10Q@;Q@=O4n0100000020101S@>O3Q4jQ10Q10Q@>O3S@?Q4}Q@?Q@:O2S@@Q12Q10Q50Q1AQ@@O2Q4}fKQ51Q@@Q1AO2O2Q51Q4wQ4}fKQ@@O2Q52O2Q1AO2n0100000020101O7Q?mO3en0112601020101pB2126Q?nQ12Q12Q11Q4`Q4bfLfKQ12Q10Q18Q4jQ10Q10Q12Q4kQ?`Q5YQ?pn0100000020001S@AO3S@BQ1CO2Q1AQ@Bn0100000020001S@CQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q@AO3Q1=O2S@DQ1=O2Q18Q@DQ1FO2O2Q4mQ10Q10Q4oQ@DQ1?O2Q4wQ12Q10Q1DQ18Q4xQ@DQ1?O2Q1FO2O1Q4wQ12Q10Q18Q@DQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ@DQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S@EQ19Q1:O1O2Q@En0100000020101S@FQ19Q1:O1O2O4Q4mQ10Q10Q@DQ@FO4n0100000020101S@GO3Q4jQ10Q10Q@GO3S@HQ4}Q@HQ@CO2S@IQ12Q10Q50Q1AQ@IO2Q4}fLQ51Q@IQ1AO2O2Q51Q4wQ4}fLQ@IO2Q52O2Q1AO2n0100000020101O7Q?zO3f0Q?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQ?`Q5YQ?|n0100000020000S@JO3S@KQ1CO2Q1AQ@Kn0100000020001S@LQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q@JO3Q1=O2S@MQ1=O2Q18Q@MQ1FO2O2Q4mQ10Q10Q4oQ@MQ1?O2Q4wQ12Q10Q1DQ18Q4xQ@MQ1?O2Q1FO2O1Q4wQ12Q10Q18Q@MQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ@MQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S@NQ19Q1:O1O2Q@Nn0100000020101S@OQ19Q1:O1O2O4Q4mQ10Q10Q@MQ@OO4n0100000020101S@PO3Q4jQ10Q10Q@PO3S@QQ4}Q@QQ@LO2S@RQ12Q10Q50Q1AQ@RO2Q4}fKQ51Q@RQ1AO2O2Q51Q4wQ4}fKQ@RO2Q52O2Q1AO2n0100000020101O7Q?mO3eQ?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQ?`Q5YQ@7n0100000020000S@SO3S@TQ1CO2Q1AQ@Tn0100000020001S@UQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q@SO3Q1=O2S@VQ1=O2Q18Q@VQ1FO2O2Q4mQ10Q10Q4oQ@VQ1?O2Q4wQ12Q10Q1DQ18Q4xQ@VQ1?O2Q1FO2O1Q4wQ12Q10Q18Q@VQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ@VQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S@WQ19Q1:O1O2Q@Wn0100000020101S@XQ19Q1:O1O2O4Q4mQ10Q10Q@VQ@XO4n0100000020101S@YO3Q4jQ10Q10Q@YO3S@ZQ4}Q@ZQ@UO2S@[Q12Q10Q50Q1AQ@[O2Q4}fKQ51Q@[Q1AO2O2Q51Q4wQ4}fKQ@[O2Q52O2Q1AO2n0100000020101O7Q?mO3en0112601020101pB2126n0112601020101pB2126Q11Q4`Q4afIfHQ1AQ1?fEO5Q4bfIfHQ1AQ1NQ1?Q4cQ4dQ4cfIO2O7S@\O3epB0123fFf0f8O7pB0124f0O1Q31Q4eQ10Q1CQ?^Q11Q12Q13Q1?Q1CO2Q14O3Q?_Q12Q12Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQ?`Q4nQ4mQ10Q10Q?cQ8vO4n0100000020001S@]O3S@^Q1CO2Q1AQ@^n0100000020001S@_Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q@]O3Q1=O2S@`Q1=O2Q18Q@`Q1FO2O2Q4mQ10Q10Q4oQ@`Q1?O2Q4wQ12Q10Q1DQ18Q4xQ@`Q1?O2Q1FO2O1Q4wQ12Q10Q18Q@`Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ@`Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S@aQ19Q1:O1O2Q@an0100000020101S@bQ19Q1:O1O2O4Q4mQ10Q10Q@`Q@bO4n0100000020101S@cO3Q4jQ10Q10Q@cO3S@dQ4}Q@dQ@_O2S@eQ12Q10Q50Q1AQ@eO2Q4}fKQ51Q@eQ1AO2O2Q51Q4wQ4}fKQ@eO2Q52O2Q1AO2n0100000020101O7Q?mO3f0Q?nQ12Q12Q11Q4`Q4bfLfKQ12Q10Q18Q4jQ10Q10Q12Q4kQ?`Q57Q4mQ10Q10Q?oQ8vO4S@fn0100000020001S@gO3S@hQ1CO2Q1AQ@hn0100000020001S@iQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q@gO3Q1=O2S@jQ1=O2Q18Q@jQ1FO2O2Q4mQ10Q10Q4oQ@jQ1?O2Q4wQ12Q10Q1DQ18Q4xQ@jQ1?O2Q1FO2O1Q4wQ12Q10Q18Q@jQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ@jQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S@kQ19Q1:O1O2Q@kn0100000020101S@lQ19Q1:O1O2O4Q4mQ10Q10Q@jQ@lO4n0100000020101S@mO3Q4jQ10Q10Q@mO3S@nQ4}Q@nQ@iO2S@oQ12Q10Q50Q1AQ@oO2Q4}fLQ51Q@oQ1AO2O2Q51Q4wQ4}fLQ@oO2Q52O2Q1AO2n0100000020101O7Q?zO3f0Q?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQ?`Q57Q4mQ10Q10Q?bQ8vO4S@pn0100000020001S@qO3S@rQ1CO2Q1AQ@rn0100000020001S@sQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q@qO3Q1=O2S@tQ1=O2Q18Q@tQ1FO2O2Q4mQ10Q10Q4oQ@tQ1?O2Q4wQ12Q10Q1DQ18Q4xQ@tQ1?O2Q1FO2O1Q4wQ12Q10Q18Q@tQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ@tQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001S@uQ19Q1:O1O2Q@un0100000020101S@vQ19Q1:O1O2O4Q4mQ10Q10Q@tQ@vO4n0100000020101S@wO3Q4jQ10Q10Q@wO3S@xQ4}Q@xQ@sO2S@yQ12Q10Q50Q1AQ@yO2Q4}fKQ51Q@yQ1AO2O2Q51Q4wQ4}fKQ@yO2Q52O2Q1AO2n0100000020101O7Q?mO3eQ?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQ?`Q57Q4mQ10Q10Q1?Q8vO4S@zn0100000020000S@{O3S@|Q1CO2Q1AQ@|n0100000020001S@}Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10Q@{O3Q1=O2S@~Q1=O2Q18Q@~Q1FO2O2Q4mQ10Q10Q4oQ@~Q1?O2Q4wQ12Q10Q1DQ18Q4xQ@~Q1?O2Q1FO2O1Q4wQ12Q10Q18Q@~Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQ@~Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SA0Q19Q1:O1O2QA0n0100000020101SA1Q19Q1:O1O2O4Q4mQ10Q10Q@~QA1O4n0100000020101SA2O3Q4jQ10Q10QA2O3SA3Q4}QA3Q@}O2SA4Q12Q10Q50Q1AQA4O2Q4}fKQ51QA4Q1AO2O2Q51Q4wQ4}fKQA4O2Q52O2Q1AO2n0100000020101O7Q?mO3en0112601020101pB2126Q?nQ12Q12Q11Q4`Q4bfLfKQ12Q10Q18Q4jQ10Q10Q12Q4kQ?`Q5YQ@fn0100000020001SA5O3SA6Q1CO2Q1AQA6n0100000020001SA7Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QA5O3Q1=O2SA8Q1=O2Q18QA8Q1FO2O2Q4mQ10Q10Q4oQA8Q1?O2Q4wQ12Q10Q1DQ18Q4xQA8Q1?O2Q1FO2O1Q4wQ12Q10Q18QA8Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQA8Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SA9Q19Q1:O1O2QA9n0100000020101SA:Q19Q1:O1O2O4Q4mQ10Q10QA8QA:O4n0100000020101SA;O3Q4jQ10Q10QA;O3SA<Q4}QA<QA7O2SA=Q12Q10Q50Q1AQA=O2Q4}fLQ51QA=Q1AO2O2Q51Q4wQ4}fLQA=O2Q52O2Q1AO2n0100000020101O7Q?zO3f0Q?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQ?`Q5YQ@pn0100000020001SA>O3SA?Q1CO2Q1AQA?n0100000020001SA@Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QA>O3Q1=O2SAAQ1=O2Q18QAAQ1FO2O2Q4mQ10Q10Q4oQAAQ1?O2Q4wQ12Q10Q1DQ18Q4xQAAQ1?O2Q1FO2O1Q4wQ12Q10Q18QAAQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQAAQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SABQ19Q1:O1O2QABn0100000020101SACQ19Q1:O1O2O4Q4mQ10Q10QAAQACO4n0100000020101SADO3Q4jQ10Q10QADO3SAEQ4}QAEQA@O2SAFQ12Q10Q50Q1AQAFO2Q4}fKQ51QAFQ1AO2O2Q51Q4wQ4}fKQAFO2Q52O2Q1AO2n0100000020101O7Q?mO3eQ?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQ?`Q5YQ@zn0100000020000SAGO3SAHQ1CO2Q1AQAHn0100000020001SAIQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QAGO3Q1=O2SAJQ1=O2Q18QAJQ1FO2O2Q4mQ10Q10Q4oQAJQ1?O2Q4wQ12Q10Q1DQ18Q4xQAJQ1?O2Q1FO2O1Q4wQ12Q10Q18QAJQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQAJQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SAKQ19Q1:O1O2QAKn0100000020101SALQ19Q1:O1O2O4Q4mQ10Q10QAJQALO4n0100000020101SAMO3Q4jQ10Q10QAMO3SANQ4}QANQAIO2SAOQ12Q10Q50Q1AQAOO2Q4}fKQ51QAOQ1AO2O2Q51Q4wQ4}fKQAOO2Q52O2Q1AO2n0100000020101O7Q?mO3en0112601020101pB2126n0112601020101pB2126Q11Q4`Q4afIfHQ1CQ1?fEO5Q@\O3epB0123fFf0f8O7pB0124f0O1n200100001021100011000pB0124f0O1n200100001021100011000pB0124f0O1n200100001021100011000pB0124f0O1n200100001021100011000pB0123f<f0f:O7pB0124f0O1Q11Q10f;Q1IO3Q4eQ10Q1IQ?OQ11Q12Q13Q1If=O2Q14O3Q1VQ?PQ?QQ11Q4`Q4afAf@f?Q1If=O5Q7rO3f:Q?RQ4eQ10Q19Q1:O1Q10Q11Q12Q13Q1If0O2Q14O3SAPQ11Q4`Q4afDfCf1Q1If@O5Q7wO3pB1123pB012=Q11Q12Q13Q1IQ19Q1:O1O2Q14O3Q9kQ4_Q9lQ11Q4`Q4afDfCQ19Q1:O1Q1If@O5Q7wO3f0O2pB2124pB0123f@f0f2O7pB0124f0O1Q?TQ1VQ?UQ?VQ11Q4`Q4afCfBfAQ1If?O5Q8tO3f0Q?WQ4eQ10Q1=Q10QAPQ11Q4`Q4afFfEf1Q1IfBO5Q9xO3pB1123pB012=Q11Q12Q13Q1IQ1=O2Q14O3Q9kQ4_Q9lQ11Q4`Q4afFfEQ1=Q1IfBO5Q9xO3f0O2pB2124pB0123fBf0f4O7pB0124f0O1Q?XQ1VQ?YQ?ZQ11Q4`Q4afEfDfCQ1IfAO5Q:wO3f0Q2pQ4eQ10Q1?Q10QAPQ11Q4`Q4afHfGf1Q1IfDO5Q>TO3pB1123pB012=Q11Q12Q13Q1IQ1?O2Q14O3Q9kQ4_Q9lQ11Q4`Q4afHfGQ1?Q1IfDO5Q>TO3f0O2pB2124pB0123fDf0f6O7pB0124f0O1Q?[Q1VQ2yQ?\Q11Q4`Q4afGfFfEQ1IfCO5Q?MO3f0Q2}Q4eQ10Q1AQ10QAPQ11Q4`Q4afJfIf1Q1IfFO5Q?]O3pB1123pB012=SAQQ11Q12Q13Q1IQ1AO2Q14O3Q?_Q12Q12Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQ18Q1IQ3[O2SARQ4nQ4mQ10Q10Q12Q10Q?aQ4oQ1IQ1?O2SASQ1In0100000020000SATQ7|O4n0100000020001SAUO3SAVQ1CO2Q1AQAVn0100000020001SAWQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QAUO3Q1=O2SAXQ1=O2Q18QAXQ1FO2O2Q4mQ10Q10Q4oQAXQ1?O2Q4wQ12Q10Q1DQ18Q4xQAXQ1?O2Q1FO2O1Q4wQ12Q10Q18QAXQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQAXQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SAYQ19Q1:O1O2QAYn0100000020101SAZQ19Q1:O1O2O4Q4mQ10Q10QAXQAZO4n0100000020101SA[O3Q4jQ10Q10QA[O3SA\Q4}QA\QAWO2SA]Q12Q10Q50Q1AQA]O2Q4}fKQ51QA]Q1AO2O2Q51Q4wQ4}fKQA]O2Q52O2Q1AO2n0100000020101O7Q?mO3f0Q?nQ12Q12Q11Q4`Q4bfLfKQ12Q10Q18Q4jQ10Q10Q12Q4kQARQ57Q4mQ10Q10Q12Q10f0QASQ1In0100000020000SA^Q7|O4SA_n0100000020001SA`O3SAaQ1CO2Q1AQAan0100000020001SAbQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QA`O3Q1=O2SAcQ1=O2Q18QAcQ1FO2O2Q4mQ10Q10Q4oQAcQ1?O2Q4wQ12Q10Q1DQ18Q4xQAcQ1?O2Q1FO2O1Q4wQ12Q10Q18QAcQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQAcQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SAdQ19Q1:O1O2QAdn0100000020101SAeQ19Q1:O1O2O4Q4mQ10Q10QAcQAeO4n0100000020101SAfO3Q4jQ10Q10QAfO3SAgQ4}QAgQAbO2SAhQ12Q10Q50Q1AQAhO2Q4}fLQ51QAhQ1AO2O2Q51Q4wQ4}fLQAhO2Q52O2Q1AO2n0100000020101O7Q?zO3f0Q?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQARQ57Q4mQ10Q10QASQ7|O4SAin0100000020000SAjO3SAkQ1CO2Q1AQAkn0100000020001SAlQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QAjO3Q1=O2SAmQ1=O2Q18QAmQ1FO2O2Q4mQ10Q10Q4oQAmQ1?O2Q4wQ12Q10Q1DQ18Q4xQAmQ1?O2Q1FO2O1Q4wQ12Q10Q18QAmQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQAmQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SAnQ19Q1:O1O2QAnn0100000020101SAoQ19Q1:O1O2O4Q4mQ10Q10QAmQAoO4n0100000020101SApO3Q4jQ10Q10QApO3SAqQ4}QAqQAlO2SArQ12Q10Q50Q1AQArO2Q4}fKQ51QArQ1AO2O2Q51Q4wQ4}fKQArO2Q52O2Q1AO2n0100000020101O7Q?mO3eQ?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQARQ57Q4mQ10Q10Q1IQ7|O4SAsn0100000020000SAtO3SAuQ1CO2Q1AQAun0100000020001SAvQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QAtO3Q1=O2SAwQ1=O2Q18QAwQ1FO2O2Q4mQ10Q10Q4oQAwQ1?O2Q4wQ12Q10Q1DQ18Q4xQAwQ1?O2Q1FO2O1Q4wQ12Q10Q18QAwQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQAwQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SAxQ19Q1:O1O2QAxn0100000020101SAyQ19Q1:O1O2O4Q4mQ10Q10QAwQAyO4n0100000020101SAzO3Q4jQ10Q10QAzO3SA{Q4}QA{QAvO2SA|Q12Q10Q50Q1AQA|O2Q4}fKQ51QA|Q1AO2O2Q51Q4wQ4}fKQA|O2Q52O2Q1AO2n0100000020101O7Q?mO3en0112601020101pB2126Q?nQ12Q12Q11Q4`Q4bfLfKQ12Q10Q18Q4jQ10Q10Q12Q4kQARQ5YQA_n0100000020001SA}O3SA~Q1CO2Q1AQA~n0100000020001SB0Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QA}O3Q1=O2SB1Q1=O2Q18QB1Q1FO2O2Q4mQ10Q10Q4oQB1Q1?O2Q4wQ12Q10Q1DQ18Q4xQB1Q1?O2Q1FO2O1Q4wQ12Q10Q18QB1Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQB1Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SB2Q19Q1:O1O2QB2n0100000020101SB3Q19Q1:O1O2O4Q4mQ10Q10QB1QB3O4n0100000020101SB4O3Q4jQ10Q10QB4O3SB5Q4}QB5QB0O2SB6Q12Q10Q50Q1AQB6O2Q4}fLQ51QB6Q1AO2O2Q51Q4wQ4}fLQB6O2Q52O2Q1AO2n0100000020101O7Q?zO3f0Q?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQARQ5YQAin0100000020000SB7O3SB8Q1CO2Q1AQB8n0100000020001SB9Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QB7O3Q1=O2SB:Q1=O2Q18QB:Q1FO2O2Q4mQ10Q10Q4oQB:Q1?O2Q4wQ12Q10Q1DQ18Q4xQB:Q1?O2Q1FO2O1Q4wQ12Q10Q18QB:Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQB:Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SB;Q19Q1:O1O2QB;n0100000020101SB<Q19Q1:O1O2O4Q4mQ10Q10QB:QB<O4n0100000020101SB=O3Q4jQ10Q10QB=O3SB>Q4}QB>QB9O2SB?Q12Q10Q50Q1AQB?O2Q4}fKQ51QB?Q1AO2O2Q51Q4wQ4}fKQB?O2Q52O2Q1AO2n0100000020101O7Q?mO3eQ?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQARQ5YQAsn0100000020000SB@O3SBAQ1CO2Q1AQBAn0100000020001SBBQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QB@O3Q1=O2SBCQ1=O2Q18QBCQ1FO2O2Q4mQ10Q10Q4oQBCQ1?O2Q4wQ12Q10Q1DQ18Q4xQBCQ1?O2Q1FO2O1Q4wQ12Q10Q18QBCQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQBCQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SBDQ19Q1:O1O2QBDn0100000020101SBEQ19Q1:O1O2O4Q4mQ10Q10QBCQBEO4n0100000020101SBFO3Q4jQ10Q10QBFO3SBGQ4}QBGQBBO2SBHQ12Q10Q50Q1AQBHO2Q4}fKQ51QBHQ1AO2O2Q51Q4wQ4}fKQBHO2Q52O2Q1AO2n0100000020101O7Q?mO3en0112601020101pB2126n0112601020101pB2126Q11Q4`Q4afIfHQ1AQ1IfEO5Q@\O3epB0123fFf0f8O7pB0124f0O1Q31Q4eQ10Q1CQAQQ11Q12Q13Q1IQ1CO2Q14O3Q?_Q12Q12Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQARQ4nQ4mQ10Q10QATQ8vO4n0100000020001SBIO3SBJQ1CO2Q1AQBJn0100000020001SBKQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QBIO3Q1=O2SBLQ1=O2Q18QBLQ1FO2O2Q4mQ10Q10Q4oQBLQ1?O2Q4wQ12Q10Q1DQ18Q4xQBLQ1?O2Q1FO2O1Q4wQ12Q10Q18QBLQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQBLQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SBMQ19Q1:O1O2QBMn0100000020101SBNQ19Q1:O1O2O4Q4mQ10Q10QBLQBNO4n0100000020101SBOO3Q4jQ10Q10QBOO3SBPQ4}QBPQBKO2SBQQ12Q10Q50Q1AQBQO2Q4}fKQ51QBQQ1AO2O2Q51Q4wQ4}fKQBQO2Q52O2Q1AO2n0100000020101O7Q?mO3f0Q?nQ12Q12Q11Q4`Q4bfLfKQ12Q10Q18Q4jQ10Q10Q12Q4kQARQ57Q4mQ10Q10QA^Q8vO4SBRn0100000020001SBSO3SBTQ1CO2Q1AQBTn0100000020001SBUQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QBSO3Q1=O2SBVQ1=O2Q18QBVQ1FO2O2Q4mQ10Q10Q4oQBVQ1?O2Q4wQ12Q10Q1DQ18Q4xQBVQ1?O2Q1FO2O1Q4wQ12Q10Q18QBVQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQBVQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SBWQ19Q1:O1O2QBWn0100000020101SBXQ19Q1:O1O2O4Q4mQ10Q10QBVQBXO4n0100000020101SBYO3Q4jQ10Q10QBYO3SBZQ4}QBZQBUO2SB[Q12Q10Q50Q1AQB[O2Q4}fLQ51QB[Q1AO2O2Q51Q4wQ4}fLQB[O2Q52O2Q1AO2n0100000020101O7Q?zO3f0Q?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQARQ57Q4mQ10Q10QASQ8vO4SB\n0100000020001SB]O3SB^Q1CO2Q1AQB^n0100000020001SB_Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QB]O3Q1=O2SB`Q1=O2Q18QB`Q1FO2O2Q4mQ10Q10Q4oQB`Q1?O2Q4wQ12Q10Q1DQ18Q4xQB`Q1?O2Q1FO2O1Q4wQ12Q10Q18QB`Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQB`Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SBaQ19Q1:O1O2QBan0100000020101SBbQ19Q1:O1O2O4Q4mQ10Q10QB`QBbO4n0100000020101SBcO3Q4jQ10Q10QBcO3SBdQ4}QBdQB_O2SBeQ12Q10Q50Q1AQBeO2Q4}fKQ51QBeQ1AO2O2Q51Q4wQ4}fKQBeO2Q52O2Q1AO2n0100000020101O7Q?mO3eQ?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQARQ57Q4mQ10Q10Q1IQ8vO4SBfn0100000020000SBgO3SBhQ1CO2Q1AQBhn0100000020001SBiQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QBgO3Q1=O2SBjQ1=O2Q18QBjQ1FO2O2Q4mQ10Q10Q4oQBjQ1?O2Q4wQ12Q10Q1DQ18Q4xQBjQ1?O2Q1FO2O1Q4wQ12Q10Q18QBjQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQBjQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SBkQ19Q1:O1O2QBkn0100000020101SBlQ19Q1:O1O2O4Q4mQ10Q10QBjQBlO4n0100000020101SBmO3Q4jQ10Q10QBmO3SBnQ4}QBnQBiO2SBoQ12Q10Q50Q1AQBoO2Q4}fKQ51QBoQ1AO2O2Q51Q4wQ4}fKQBoO2Q52O2Q1AO2n0100000020101O7Q?mO3en0112601020101pB2126Q?nQ12Q12Q11Q4`Q4bfLfKQ12Q10Q18Q4jQ10Q10Q12Q4kQARQ5YQBRn0100000020001SBpO3SBqQ1CO2Q1AQBqn0100000020001SBrQ4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QBpO3Q1=O2SBsQ1=O2Q18QBsQ1FO2O2Q4mQ10Q10Q4oQBsQ1?O2Q4wQ12Q10Q1DQ18Q4xQBsQ1?O2Q1FO2O1Q4wQ12Q10Q18QBsQ3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQBsQ1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SBtQ19Q1:O1O2QBtn0100000020101SBuQ19Q1:O1O2O4Q4mQ10Q10QBsQBuO4n0100000020101SBvO3Q4jQ10Q10QBvO3SBwQ4}QBwQBrO2SBxQ12Q10Q50Q1AQBxO2Q4}fLQ51QBxQ1AO2O2Q51Q4wQ4}fLQBxO2Q52O2Q1AO2n0100000020101O7Q?zO3f0Q?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQARQ5YQB\n0100000020001SByO3SBzQ1CO2Q1AQBzn0100000020001SB{Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QByO3Q1=O2SB|Q1=O2Q18QB|Q1FO2O2Q4mQ10Q10Q4oQB|Q1?O2Q4wQ12Q10Q1DQ18Q4xQB|Q1?O2Q1FO2O1Q4wQ12Q10Q18QB|Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQB|Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SB}Q19Q1:O1O2QB}n0100000020101SB~Q19Q1:O1O2O4Q4mQ10Q10QB|QB~O4n0100000020101SC0O3Q4jQ10Q10QC0O3SC1Q4}QC1QB{O2SC2Q12Q10Q50Q1AQC2O2Q4}fKQ51QC2Q1AO2O2Q51Q4wQ4}fKQC2O2Q52O2Q1AO2n0100000020101O7Q?mO3eQ?{Q11Q4`Q4bfKfJQ12Q10Q18Q4jQ10Q10Q12Q4kQARQ5YQBfn0100000020000SC3O3SC4Q1CO2Q1AQC4n0100000020001SC5Q4uQ10Q10Q12Q4kQ17Q18Q4oQ4uQ10Q10QC3O3Q1=O2SC6Q1=O2Q18QC6Q1FO2O2Q4mQ10Q10Q4oQC6Q1?O2Q4wQ12Q10Q1DQ18Q4xQC6Q1?O2Q1FO2O1Q4wQ12Q10Q18QC6Q3[O2Q19Q1:O1Q12Q10Q1DQ18Q4xQC6Q1=O2Q1FO2O1Q3[Q19Q1:O1n0100000020000n0100000020001SC7Q19Q1:O1O2QC7n0100000020101SC8Q19Q1:O1O2O4Q4mQ10Q10QC6QC8O4n0100000020101SC9O3Q4jQ10Q10QC9O3SC:Q4}QC:QC5O2SC;Q12Q10Q50Q1AQC;O2Q4}fKQ51QC;Q1AO2O2Q51Q4wQ4}fKQC;O2Q52O2Q1AO2n0100000020101O7Q?mO3en0112601020101pB2126n0112601020101pB2126Q11Q4`Q4afIfHQ1CQ1IfEO5Q@\O3epB0123fFf0f8O7pB0124f0O1n200100001021100011000pB0124f0O1n200100001021100011000pB0124f0O1n200100001021100011000pB0124f0O1n200100001021100011000pB0123f<f0f:O7pB0124f0O1n200100000021100011000pB0124f0O1n200100000021100011000pB0124f0O1n200100000021100011000pB0124f0O1n200100000021100011000i2?3HctpB212?i2@3HbdpB212@pB0123i2A2ntpB012ApB012<pB012=i2B1hpB012Bi2C1wpB012Co").
Qed.

(** The C's [rb != (size_t)w * 4] can never send control to [done]. *)
Corollary front_rowbytes_guard_dead : forall w h bd ct nt,
  ihdr_ct_bd_ok ct bd = true ->
  pi_rowbytes (png_read_transform_info w h bd ct nt) = 4 * w.
Proof.
  intros. rewrite p3_post_is_rgba8 by assumption. cbn [pi_rowbytes].
  apply png_rowbytes_32.
Qed.

(** And the two the harness reads back. *)
Corollary front_post_bd_ct : forall w h bd ct nt,
  ihdr_ct_bd_ok ct bd = true ->
  pi_bit_depth (png_read_transform_info w h bd ct nt) = 8
  /\ pi_color_type (png_read_transform_info w h bd ct nt) = PNG_CT_RGB_ALPHA
  /\ pi_channels (png_read_transform_info w h bd ct nt) = 4.
Proof. intros. rewrite p3_post_is_rgba8 by assumption. now cbn. Qed.

(** ** §6.5  Adam7, geometry only — scope decision D9

    [png_set_interlace_handling] makes [png_read_image] ([pngread.c:695])
    run all seven passes into the caller's row pointers, so what comes back
    is the FULL de-interlaced image at the IHDR's [w] x [h] — not a pass.
    The only thing about Adam7 that can therefore reach [cd_front] is the
    pass GEOMETRY, and the only fact about the geometry that is load
    bearing is that the seven passes PARTITION the image.  That is proved
    here; the pass CONTENTS, i.e. the read-side de-interlace round-trip,
    are out of scope by D9 and are not needed by anything below.

    [Chunk.pass_rows] / [Chunk.pass_cols] are the transcription of
    [png.h:2439-2465]'s [PNG_PASS_ROWS] / [PNG_PASS_COLS]; the classic
    tables are pinned by [Chunk.adam7_tables]. *)

Definition adam7_pixels (w h : Z) : Z :=
  fold_right Z.add 0
    (map (fun p => pass_rows h p * pass_cols w p) [0;1;2;3;4;5;6]).

Lemma half_split : forall n, 0 <= n -> (n + 1) / 2 + n / 2 = n.
Proof.
  intros n Hn.
  pose proof (Z_div_mod_eq_full n 2) as Hm.
  pose proof (Z.mod_pos_bound n 2 ltac:(lia)) as Hb.
  assert (Hr : n mod 2 = 0 \/ n mod 2 = 1) by lia.
  destruct Hr as [E|E].
  - replace (n + 1) with (1 + (n / 2) * 2) by lia.
    rewrite Z.div_add by lia. change (1 / 2) with 0. lia.
  - replace (n + 1) with (0 + (n / 2 + 1) * 2) by lia.
    rewrite Z.div_add by lia. change (0 / 2) with 0. lia.
Qed.

(** [ceil(x/2k) + ceil((x-k)/2k) = ceil(x/k)]: halving a pass in the slow
    direction splits its rows (or columns) exactly. *)
Lemma div_split : forall k x, 0 < k -> 0 <= x ->
  (x + 2 * k - 1) / (2 * k) + (x + k - 1) / (2 * k) = (x + k - 1) / k.
Proof.
  intros k x Hk Hx.
  replace (2 * k) with (k * 2) by ring.
  rewrite <- !(Z.div_div _ k 2) by lia.
  replace (x + k * 2 - 1) with ((x + k - 1) + 1 * k) by ring.
  rewrite Z.div_add by lia.
  apply half_split. apply Z.div_pos; lia.
Qed.

(** The three instances the seven passes need, with the literals the
    Adam7 tables actually produce. *)
Lemma div_split_8 : forall x, 0 <= x -> (x + 7) / 8 + (x + 3) / 8 = (x + 3) / 4.
Proof.
  intros x Hx. pose proof (div_split 4 x ltac:(lia) Hx) as X.
  replace (x + 2 * 4 - 1) with (x + 7) in X by lia.
  replace (x + 4 - 1) with (x + 3) in X by lia.
  replace (2 * 4) with 8 in X by lia. exact X.
Qed.

Lemma div_split_4 : forall x, 0 <= x -> (x + 3) / 4 + (x + 1) / 4 = (x + 1) / 2.
Proof.
  intros x Hx. pose proof (div_split 2 x ltac:(lia) Hx) as X.
  replace (x + 2 * 2 - 1) with (x + 3) in X by lia.
  replace (x + 2 - 1) with (x + 1) in X by lia.
  replace (2 * 2) with 4 in X by lia. exact X.
Qed.

Lemma div_split_2 : forall x, 0 <= x -> (x + 1) / 2 + x / 2 = x.
Proof.
  intros x Hx. pose proof (div_split 1 x ltac:(lia) Hx) as X.
  replace (x + 2 * 1 - 1) with (x + 1) in X by lia.
  replace (x + 1 - 1) with x in X by lia.
  replace (2 * 1) with 2 in X by lia.
  now rewrite Z.div_1_r in X.
Qed.

Lemma adam7_pass_rows : forall h,
  map (pass_rows h) [0;1;2;3;4;5;6]
  = [(h + 7) / 8; (h + 7) / 8; (h + 3) / 8;
     (h + 3) / 4; (h + 1) / 4; (h + 1) / 2; h / 2].
Proof.
  intro h. cbn [map]. unfold pass_rows.
  change (Z.shiftl 1 (pass_row_shift 0)) with 8;
  change (Z.shiftl 1 (pass_row_shift 1)) with 8;
  change (Z.shiftl 1 (pass_row_shift 2)) with 8;
  change (Z.shiftl 1 (pass_row_shift 3)) with 4;
  change (Z.shiftl 1 (pass_row_shift 4)) with 4;
  change (Z.shiftl 1 (pass_row_shift 5)) with 2;
  change (Z.shiftl 1 (pass_row_shift 6)) with 2;
  change (pass_start_row 0) with 0;
  change (pass_start_row 1) with 0;
  change (pass_start_row 2) with 4;
  change (pass_start_row 3) with 0;
  change (pass_start_row 4) with 2;
  change (pass_start_row 5) with 0;
  change (pass_start_row 6) with 1.
  replace (h + (8 - 1) - 0) with (h + 7) by lia;
  replace (h + (8 - 1) - 4) with (h + 3) by lia;
  replace (h + (4 - 1) - 0) with (h + 3) by lia;
  replace (h + (4 - 1) - 2) with (h + 1) by lia;
  replace (h + (2 - 1) - 0) with (h + 1) by lia;
  replace (h + (2 - 1) - 1) with h by lia.
  reflexivity.
Qed.

Lemma adam7_pass_cols : forall w,
  map (pass_cols w) [0;1;2;3;4;5;6]
  = [(w + 7) / 8; (w + 3) / 8; (w + 3) / 4;
     (w + 1) / 4; (w + 1) / 2; w / 2; w].
Proof.
  intro w. cbn [map]. unfold pass_cols.
  change (Z.shiftl 1 (pass_col_shift 0)) with 8;
  change (Z.shiftl 1 (pass_col_shift 1)) with 8;
  change (Z.shiftl 1 (pass_col_shift 2)) with 4;
  change (Z.shiftl 1 (pass_col_shift 3)) with 4;
  change (Z.shiftl 1 (pass_col_shift 4)) with 2;
  change (Z.shiftl 1 (pass_col_shift 5)) with 2;
  change (Z.shiftl 1 (pass_col_shift 6)) with 1;
  change (pass_start_col 0) with 0;
  change (pass_start_col 1) with 4;
  change (pass_start_col 2) with 0;
  change (pass_start_col 3) with 2;
  change (pass_start_col 4) with 0;
  change (pass_start_col 5) with 1;
  change (pass_start_col 6) with 0.
  replace (w + (8 - 1) - 0) with (w + 7) by lia;
  replace (w + (8 - 1) - 4) with (w + 3) by lia;
  replace (w + (4 - 1) - 0) with (w + 3) by lia;
  replace (w + (4 - 1) - 2) with (w + 1) by lia;
  replace (w + (2 - 1) - 0) with (w + 1) by lia;
  replace (w + (2 - 1) - 1) with w by lia;
  replace (w + (1 - 1) - 0) with w by lia.
  rewrite Z.div_1_r. reflexivity.
Qed.

Theorem adam7_partitions_image : forall w h,
  0 <= w -> 0 <= h -> adam7_pixels w h = w * h.
Proof.
  intros w h Hw Hh.
  pose proof (div_split_8 w Hw) as Hw8. pose proof (div_split_4 w Hw) as Hw4.
  pose proof (div_split_2 w Hw) as Hw2. pose proof (div_split_8 h Hh) as Hh8.
  pose proof (div_split_4 h Hh) as Hh4. pose proof (div_split_2 h Hh) as Hh2.
  pose proof (adam7_pass_rows h) as Hr. pose proof (adam7_pass_cols w) as Hc.
  unfold adam7_pixels. cbn [map fold_right] in *.
  injection Hr as R0 R1 R2 R3 R4 R5 R6.
  injection Hc as C0 C1 C2 C3 C4 C5 C6.
  rewrite R0, R1, R2, R3, R4, R5, R6, C0, C1, C2, C3, C4, C5, C6.
  set (a0 := (h + 7) / 8) in *; set (a1 := (h + 3) / 8) in *;
  set (a2 := (h + 3) / 4) in *; set (a3 := (h + 1) / 4) in *;
  set (a4 := (h + 1) / 2) in *; set (a5 := h / 2) in *;
  set (b0 := (w + 7) / 8) in *; set (b1 := (w + 3) / 8) in *;
  set (b2 := (w + 3) / 4) in *; set (b3 := (w + 1) / 4) in *;
  set (b4 := (w + 1) / 2) in *; set (b5 := w / 2) in *.
  replace a2 with (a0 + a1) by lia.
  replace a4 with (a0 + a1 + a3) by lia.
  replace b2 with (b0 + b1) by lia.
  replace b4 with (b0 + b1 + b3) by lia.
  replace h with (a0 + a1 + a3 + a5) by lia.
  replace w with (b0 + b1 + b3 + b5) by lia.
  ring.
Qed.

(** ** §6.6  [cd_front]

    Everything above lands here.  The shape is [mkShape w h 8 6] at the
    IHDR's own dimensions, by [p3_post_is_rgba8]; the buffer is
    [rb * h = 4 * w * h] bytes, which is [Harness.sh_total] of that
    shape. *)

(** [C harness], verbatim: [!w || !h || h > 100000000u / w].  All
    three operands are [png_uint_32] and [w != 0] on the third, so the
    division is the target's [divuw] and matches [Z.div] exactly. *)
Definition front_area_ok (w h : Z) : bool :=
  negb (w =? 0) && negb (h =? 0) && negb (100000000 / w <? h).

Definition front_shape (d : list Z) : option Shape :=
  (* [size < kHdr || png_sig_cmp(data, 0, kHdr)] *)
  if Z.of_nat (length d) <? kHdr then None
  else if negb (png_read_sig_ok d) then None
  else match rd_ihdr d with
       | None => None
       | Some (w, h, bd, ct, comp, filt, il) =>
           (* [png.c:2666] [png_error "Invalid IHDR data"] *)
           if negb (png_check_IHDR_ok w h bd ct il comp filt) then None
           (* [!w || !h || h > 100000000u / w] *)
           else if negb (front_area_ok w h) then None
           (* [png_read_update_info] -> [p3_post_is_rgba8] *)
           else Some (mkShape w h 8 PNG_CT_RGB_ALPHA)
       end.

Lemma front_shape_RS_de : forall d s, front_shape d = Some s -> RS_de s.
Proof.
  intros d s H. unfold front_shape in H.
  destruct (Z.of_nat (length d) <? kHdr); [discriminate|].
  destruct (negb (png_read_sig_ok d)); [discriminate|].
  destruct (rd_ihdr d) as [[[[[[[w h] bd] ct] comp] filt] il]|] eqn:Hi;
    [|discriminate].
  destruct (png_check_IHDR_ok w h bd ct il comp filt) eqn:Hc;
    cbn [negb] in H; [|discriminate].
  destruct (front_area_ok w h) eqn:Ha; cbn [negb] in H; [|discriminate].
  injection H as <-.
  pose proof (rd_ihdr_range _ _ _ _ _ _ _ _ Hi) as [Hw Hh].
  unfold front_area_ok in Ha.
  apply andb_prop in Ha as [Ha Hd]; apply andb_prop in Ha as [Ha0 Ha1].
  apply negb_true_iff, Z.eqb_neq in Ha0.
  apply negb_true_iff, Z.eqb_neq in Ha1.
  apply negb_true_iff, Z.ltb_ge in Hd.
  unfold RS_de, PNG_CT_RGB_ALPHA; cbn [sh_w sh_h sh_bd sh_ct].
  repeat split; lia.
Qed.

(** The buffer the C then allocates:
    [total = rb * h = 4 * w * h], which is [Harness.sh_total] of the shape
    [front_shape] reports.  This is the equation [codec_front_wf] is about. *)
Lemma front_total : forall w h,
  sh_total (mkShape w h 8 PNG_CT_RGB_ALPHA) = 4 * w * h.
Proof.
  intros w h. unfold sh_total. cbn [sh_w sh_h sh_bd sh_ct].
  replace (channels_of PNG_CT_RGB_ALPHA) with 4 by reflexivity.
  replace (8 / 8) with 1 by reflexivity. ring.
Qed.

(** Four post-transformation tuples pinned against records the DELIVERED
    binary produced, one per interesting input class.  Each is
    [(w, h, bit_depth, color_type, channels, pixel_depth, rowbytes)] read
    out of [info_ptr] at the return of [png_read_update_info]. *)
Example post_pin_pngtest :          (* pngtest.png: 91x69 RGBA8, ADAM7    *)
  png_read_transform_info 91 69 8 CT_RGB_ALPHA 0
  = mkPostInfo 91 69 8 6 4 32 364.
Proof. vm_compute. reflexivity. Qed.

Example post_pin_palette_trns :     (* suite_iftbbn3p08.png: 32x32 P8+tRNS *)
  png_read_transform_info 32 32 8 CT_PALETTE 1
  = mkPostInfo 32 32 8 6 4 32 128.
Proof. vm_compute. reflexivity. Qed.

Example post_pin_gray16 :           (* suite_ibasn0g16.png: 32x32 G16, ADAM7 *)
  png_read_transform_info 32 32 16 CT_GRAY 0
  = mkPostInfo 32 32 8 6 4 32 128.
Proof. vm_compute. reflexivity. Qed.

Example post_pin_gray1 :            (* g1_ct0_bd01_*: 9x9 gray, 1 bit       *)
  png_read_transform_info 9 9 1 CT_GRAY 0 = mkPostInfo 9 9 8 6 4 32 36.
Proof. vm_compute. reflexivity. Qed.

(** The PIXELS.  [Harness.codec_front_wf] constrains their LENGTH and
    nothing else, and [Harness.codec_ed_id] is universally quantified over
    them, so no downstream obligation depends on their values.  On the
    sub-domain where all five transformations are provably the identity —
    a non-interlaced 8-bit RGBA input with correct CRCs and an IEND, which
    is exactly what P2's encoder produces and what the previous
    [front_raw] covered — the canonical pixels really are [dec_raw]'s, and
    that is what is returned; elsewhere the model supplies a length-correct
    buffer rather than inventing [pngrtran.c]'s sample arithmetic.  Both
    branches satisfy the length obligation, which is the whole contract. *)
Definition front_exact (d : list Z) (s : Shape) : option (list Z) :=
  match dec_raw d s with
  | None => None
  | Some pix => if Z.of_nat (length pix) =? sh_total s then Some pix else None
  end.

(** COST NOTE: this is a [repeat], i.e. a term, not a computation.  At the
    top of [RS_de] it stands for 4 x 10^8 bytes, so [cd_front] is NOT
    something to put under [vm_compute] on a large input; every downstream
    obligation goes through [front_pixels_length] instead, which never
    looks inside it. *)
Definition front_fill (s : Shape) : list Z := repeat 0 (Z.to_nat (sh_total s)).

Definition front_pixels (d : list Z) (s : Shape) : list Z :=
  match front_exact d s with
  | Some pix => pix
  | None => front_fill s
  end.

Lemma front_pixels_length : forall d s,
  0 <= sh_total s -> Z.of_nat (length (front_pixels d s)) = sh_total s.
Proof.
  intros d s Hs. unfold front_pixels, front_exact.
  destruct (dec_raw d s) as [pix|].
  - destruct (Z.of_nat (length pix) =? sh_total s) eqn:E.
    + now apply Z.eqb_eq.
    + unfold front_fill. rewrite repeat_length. lia.
  - unfold front_fill. rewrite repeat_length. lia.
Qed.

Definition front_raw (d : list Z) : option (Shape * list Z) :=
  match front_shape d with
  | None => None
  | Some s => Some (s, front_pixels d s)
  end.

(** On the old sub-domain nothing changed: the pixels are still exactly
    [dec_raw]'s at the input's own shape. *)
Lemma front_raw_exact : forall d s pix,
  front_shape d = Some s -> front_exact d s = Some pix ->
  front_raw d = Some (s, pix).
Proof.
  intros d s pix Hs He. unfold front_raw, front_pixels.
  now rewrite Hs, He.
Qed.

(** VALIDATION against the DELIVERED binary, not against a reading of the
    C.  A front end drives
    the release binary under qemu GDB-RSP with only P3 live,
    breakpointing every guard in [roundtrip_decode_encode] by ADDRESS
    (the harness translation unit carries no DWARF; libpng does) and
    reading [info_ptr] / [png_ptr] through the DWARF offsets, over 672
    inputs: 243 from the real corpus (a test corpus
    plus [contrib/pngsuite]) and 429 injected — all fifteen legal
    colour-type x bit-depth pairs, each with and without tRNS and each
    non-interlaced and Adam7; Adam7 edge geometry down to 1x1, 1x8, 8x1
    and shapes whose early passes are empty; ancillary chunks before IDAT;
    54 chunk-before-IHDR cases; and the negative battery (zero and
    out-of-range dimensions, both user limits, illegal bit depths and
    colour types, bad compression/filter/interlace bytes, short IHDRs, no
    IHDR, missing PLTE, truncations at every boundary, no IEND at all,
    garbage after IEND, corrupt CRCs everywhere, empty and split IDATs,
    broken zlib).  The model that answers is [Extraction]-compiled from
    THIS file (front/models/frontq); no [vm_compute] is involved.

    Results, all zero-mismatch:

      - DOMAIN SOUNDNESS, the bar: 389 records carried all the way to
        [assert_roundtrip], and [front_shape] returns [Some (w, h, 8, 6)]
        at the binary's own [w], [h] on 389/389.  There is no input in the
        corpus or the stress set that the binary decodes and this model
        declines.  (Restricting [front_shape] back to its old sub-domain
        breaks 329 of those 389, which is the size of the gap closed.)
      - [png_read_transform_info]: 478 records reached the return of
        [png_read_update_info]; the model's [(w,h,bd,ct,channels,
        pixel_depth,rowbytes)] equals [info_ptr]'s on 478/478, and the
        only post-tuple that occurs over the whole set is
        [(8, 6, 4, 32)] with [rowbytes = 4 * width].  The rowbytes guard
        fired 0 times, and [png_get_IHDR] returned 0 zero times.
      - [p3_transformations]: [png_ptr->transformations] equals the
        model's on 478/478 (0x700D000 non-interlaced, 0x700D002 Adam7).
      - [rd_ihdr]: equals the binary's parsed IHDR on 493/493, including
        all 54 chunk-before-IHDR cases (66/67 of that group agree exactly;
        the one exception is a DUPLICATE IHDR, where libpng says "out of
        place" and this model reads the first one — an over-approximation).
      - Adam7: [pass_cols] equals [png_ptr->iwidth] and the full height
        equals [png_ptr->num_rows] at every one of the seven passes of
        every interlaced [png_read_image], 1434/1434 samples; and
        [adam7_pixels]/[pass_rows]/[pass_cols] agree with two independent
        transcriptions of the PNG spec's Adam7 tables over 2116 (w,h)
        pairs including the degenerate ones.
      - [front_raw]'s buffer length is [4*w*h] on 381/381 of the reachable
        records small enough to materialise.

    The 117 remaining over-approximations are itemised by the binary's own
    [png_error] text: 82 are [png_read_image] rejecting the IDAT payload,
    10 a truncation after the IHDR, 8 [png_read_start_row]'s "Out of
    memory", and the rest single container faults (missing PLTE, an
    unhandled critical chunk after the IHDR, IEND before IDAT, a duplicate
    IHDR, a bad PLTE).  Every one is the SAFE direction.

    Negative controls.  Perturbing the captured ground truth fires the
    matching check on every record offered (389/389, 478/478, 478/478,
    493/493).  Perturbing the MODEL is stronger: dropping
    [rti_scale16]'s 16->8, swapping two Adam7 pass columns, dropping
    [rti_filler]'s RGB arm and dropping the [!w] guard are all
    rejected by [coqc] — the proofs in this section, not the differential
    run, are what catch them.  Dropping libpng's [PNG_USER_WIDTH_MAX] /
    [PNG_USER_HEIGHT_MAX] compiles and mismatches nothing, and correctly
    so: it only widens the over-approximation, from 117 records to 125. *)

(** * §7  The instance *)

Definition PngCodec : Codec := mkCodec enc_raw dec_raw front_raw.

(** * §8  [codec_wf]

    Both halves.  [codec_ed_id] — the round-trip identity — is NOT proved
    here. *)

(** The encoder emits at least the 8-byte signature and a 25-byte IHDR
    chunk, so the [enc.len <= kHdr] arm of assert_roundtrip ([Harness.assert_rt]) is dead.
    (It emits at least 45: IEND is another 12, and there is always at least
    one IDAT.  33 is all the arm needs.) *)
Lemma encode_stream_ge_33 : forall w h bd ct il zout out,
  encode_stream w h bd ct il zout = Some out -> (33 <= length out)%nat.
Proof.
  intros w h bd ct il zout out H. unfold encode_stream in H.
  destruct (png_write_IHDR w h bd ct PNG_COMPRESSION_TYPE_BASE
                           PNG_FILTER_TYPE_BASE il) as [[hdr ihdr]|] eqn:E;
    [|discriminate].
  injection H as <-.
  pose proof (ihdr_payload_is_13 _ _ _ _ _ _ _ _ _ E) as Hi.
  (* [cbn] iota-reduces [png_signature ++ _] into its eight literal conses *)
  unfold encode_chunks; cbv zeta; cbn [concat length].
  rewrite length_app, Hi. lia.
Qed.

Theorem PngCodec_body : codec_body PngCodec.
Proof.
  intros pix s enc H. cbn [cd_enc PngCodec] in H.
  unfold enc_raw in H.
  destruct (png_write_IHDR (sh_w s) (sh_h s) (sh_bd s) (sh_ct s)
              PNG_COMPRESSION_TYPE_BASE PNG_FILTER_TYPE_BASE
              PNG_INTERLACE_NONE) as [[hdr ihdr]|]; [|discriminate].
  cbv zeta in H.
  destruct (png_zlib_stream _ _ _ _) as [zout|]; [|discriminate].
  pose proof (encode_stream_ge_33 _ _ _ _ _ _ _ H).
  unfold kHdr. lia.
Qed.

Theorem PngCodec_front_wf : codec_front_wf PngCodec.
Proof.
  intros d s pix H. cbn [cd_front PngCodec] in H.
  unfold front_raw in H.
  destruct (front_shape d) as [s0|] eqn:Hs; [|discriminate].
  injection H as <- <-.
  pose proof (front_shape_RS_de _ _ Hs) as Hrs.
  split; [exact Hrs|].
  apply front_pixels_length.
  apply Z.lt_le_incl, RS_de_total_pos, Hrs.
Qed.

Theorem PngCodec_wf : codec_wf PngCodec.
Proof. split; [exact PngCodec_body | exact PngCodec_front_wf]. Qed.

(** The Route-A hooks, instantiated.  [rt_viol_false] and
    [rt_arm_collapses] are already [Qed]'d in [Harness.v]; all they were
    waiting for is a [codec_wf] witness, which is supplied here.  What
    remains open is exactly one hypothesis. *)
Corollary PngCodec_rt_viol_false :
  codec_ed_id PngCodec -> forall d, rt_viol PngCodec d = false.
Proof. intro Hid. apply rt_viol_false; [exact PngCodec_wf | exact Hid]. Qed.

Corollary PngCodec_rt_arm_collapses :
  forall (A : Type) (fail cont : A),
    codec_ed_id PngCodec ->
    forall d, (if rt_viol PngCodec d then fail else cont) = cont.
Proof.
  intros A fail cont Hid d. now rewrite (PngCodec_rt_viol_false Hid).
Qed.

(** * §9  Geometry facts the round-trip proof will need

    Stated here because they are the ones that cross a file boundary: they
    relate [Harness.v]'s [sh_total] (the driver's own [w * ch * (bd/8) * h])
    to [Chunk.v]'s [wh_rowbytes] (libpng's [PNG_ROWBYTES]).  If these two
    ever disagreed, [enc_raw] would slice the pixel buffer into rows of the
    wrong width and every downstream byte would be wrong. *)

Lemma rowbytes_total : forall s hdr ihdr,
  In (sh_ct s) ed_cts -> (sh_bd s = 8 \/ sh_bd s = 16) ->
  png_write_IHDR (sh_w s) (sh_h s) (sh_bd s) (sh_ct s)
                 PNG_COMPRESSION_TYPE_BASE PNG_FILTER_TYPE_BASE
                 PNG_INTERLACE_NONE = Some (hdr, ihdr) ->
  wh_rowbytes hdr * sh_h s = sh_total s.
Proof.
  intros s hdr ihdr Hct Hbd H.
  unfold png_write_IHDR in H.
  rewrite (channels_agree _ _ Hct Hbd) in H.
  injection H as <- _. cbn [wh_rowbytes].
  unfold sh_total, png_rowbytes.
  unfold ed_cts, PNG_CT_GRAY, PNG_CT_RGB, PNG_CT_RGB_ALPHA,
         PNG_CT_GRAY_ALPHA in Hct; cbn [In] in Hct.
  unfold channels_of, PNG_CT_GRAY, PNG_CT_GRAY_ALPHA, PNG_CT_RGB,
         PNG_CT_RGB_ALPHA.
  destruct Hct as [E|[E|[E|[E|[]]]]]; rewrite <- E;
    destruct Hbd as [Eb|Eb]; rewrite Eb; cbn; lia.
Qed.

(** The pixel buffer the driver synthesises really does split into [h] rows
    of [wh_rowbytes] bytes with nothing left over — the precondition
    [rows_of] is used under. *)
Lemma rows_of_exact : forall s hdr ihdr pix,
  In (sh_ct s) ed_cts -> (sh_bd s = 8 \/ sh_bd s = 16) -> 0 <= sh_h s ->
  png_write_IHDR (sh_w s) (sh_h s) (sh_bd s) (sh_ct s)
                 PNG_COMPRESSION_TYPE_BASE PNG_FILTER_TYPE_BASE
                 PNG_INTERLACE_NONE = Some (hdr, ihdr) ->
  Z.of_nat (length pix) = sh_total s ->
  Z.of_nat (length (rows_of (Z.to_nat (sh_h s))
                            (Z.to_nat (wh_rowbytes hdr)) pix)) = sh_h s.
Proof.
  intros s hdr ihdr pix Hct Hbd Hh H Hlen.
  rewrite rows_of_length. lia.
Qed.

(** * §10  A closed-form pin on the container end of the composition

    Cheap, and it fails loudly if any of [png_write_IHDR], [chunk_bytes],
    [crc32_bytes], [split_idat], [optimize_cmf] or [png_write_IEND_bytes]
    drifts.  (The end-to-end pin on the FULL pipeline is done by
    differential testing against the release binary, not by
    [vm_compute].) *)

(** A 1x1 8-bit greyscale image: 8 signature + 25 IHDR + (12 + n) IDAT +
    12 IEND bytes. *)
Example encode_stream_1x1_gray_len :
  option_map (fun l => Z.of_nat (length l))
             (encode_stream 1 1 8 CT_GRAY PNG_INTERLACE_NONE
                            [120; 156; 99; 96; 0; 0; 0; 2; 0; 1])
  = Some 67.
Proof. vm_compute. reflexivity. Qed.

(** [optimize_cmf] really does rewrite the first two zlib bytes on the way
    into the IDAT: for a two-byte image 0x78 0x9C (CINFO 7, a 32768-byte
    window) becomes 0x08 0x99 — CINFO 0, i.e. a 256-byte window, which
    [deflateInit2_] itself can never produce ([deflate.c:430] forces
    [windowBits] 8 up to 9).  The FLG byte keeps its FLEVEL/FDICT bits
    (0x9C & 0xE0 = 0x80) and gets a fresh FCHECK: 0x0899 = 2201 = 71 * 31. *)
Example optimize_cmf_1x1 : optimize_cmf 120 156 2 = (8, 153).
Proof. vm_compute. reflexivity. Qed.

Example optimize_cmf_1x1_fcheck : (8 * 256 + 153) mod 31 = 0.
Proof. reflexivity. Qed.

(** And the whole D8 cluster, keyed on the IHDR parameters alone: a 1x1
    grey image is claimed at windowBits 9 with [Z_DEFAULT_STRATEGY]
    (because [png_write_start_row] cleared every filter bit but NONE),
    while a 64x64 RGBA16 image is claimed at 15 with [Z_FILTERED]. *)
Example d8_cluster_1x1_gray :
  (encode_data_size 1 1 8 CT_GRAY PNG_INTERLACE_NONE,
   encode_strategy CT_GRAY 8 1 1,
   option_map (fun p => deflate_claim_window_bits 15 p)
              (encode_data_size 1 1 8 CT_GRAY PNG_INTERLACE_NONE))
  = (Some 2, 0, Some 9).
Proof. vm_compute. reflexivity. Qed.

Example d8_cluster_64x64_rgba16 :
  (encode_data_size 64 64 16 CT_RGB_ALPHA PNG_INTERLACE_NONE,
   encode_strategy CT_RGB_ALPHA 16 64 64,
   option_map (fun p => deflate_claim_window_bits 15 p)
              (encode_data_size 64 64 16 CT_RGB_ALPHA PNG_INTERLACE_NONE))
  = (Some 32832, 1, Some 15).
Proof. vm_compute. reflexivity. Qed.

(** ** Fuel monotonicity for the two stream pumps

    [defl_pump] and [inf_pump] are the last two fuelled drivers in the
    tree, and they are the ones a whole-stream theorem trips over first:
    [png_zlib_stream] and [png_inflate_stream] both fail closed when the
    fuel binds, so every end-to-end statement carries "the fuel was
    enough" as a hypothesis.  Monotonicity is what lets that hypothesis be
    discharged at a convenient bound and then transported to
    [defl_fuel] / [inf_fuel].

    [defl_pump] has no [option]: its exhaustion sentinel is the return
    code [-98] (and [-99] is [DfUnmodelled], which is NOT a fuel
    artefact — it is fuel-independent and must stay reachable), so the
    hypothesis is stated on the code. *)
Lemma defl_pump_fuel_mono :
  forall f f' chunk flush s,
    (f <= f')%nat -> fst (defl_pump f chunk flush s) <> -98 ->
    defl_pump f' chunk flush s = defl_pump f chunk flush s.
Proof.
  induction f as [|f IH]; intros f' chunk flush s Hle Hne.
  - cbn [defl_pump fst] in Hne. congruence.
  - destruct f' as [|f']; [lia|].
    cbn [defl_pump] in Hne |- *.
    destruct (deflate flush (setD_strm (setZ_availout chunk (d_strm s)) s))
      as [code s1|]; [|reflexivity].
    destruct (Z.eqb (zs_availout (d_strm s1)) 0); [|reflexivity].
    apply IH; [lia | exact Hne].
Qed.

Lemma inf_pump_fuel_mono :
  forall f f' s z inp chunk acc r,
    (f <= f')%nat -> inf_pump f s z inp chunk acc = Some r ->
    inf_pump f' s z inp chunk acc = Some r.
Proof.
  induction f as [|f IH]; intros f' s z inp chunk acc r Hle H.
  - cbn [inf_pump] in H. discriminate H.
  - destruct f' as [|f']; [lia|].
    cbn [inf_pump] in H |- *.
    destruct (inf_call s z inp chunk) as [[[[[ret used] s1] z1] out]|];
      [|exact H].
    destruct (Z.eqb ret Z_STREAM_END || Z.ltb ret 0); [exact H|].
    destruct (Z.eqb used 0 && Nat.eqb (length out) 0); [exact H|].
    apply IH; [lia | exact H].
Qed.
