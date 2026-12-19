(** * Spec.PngModel.Codec — the seam: [encode_raw] / [decode_raw] as a [Codec].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.  This is the only file
    in [Spec/PngModel] that [Require Import]s the whole tree; everything
    below is composition, not new transcription.  Every C function it needs
    was transcribed by one of the five lanes and is called here by name.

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

    THE ENCODE PIPELINE, and which lane owns each step
    ([png_harness.c:246-268] [encode_raw]):

      pixels
        -> [rows_of]                       (this file: [pix + y*rb])
        -> [Filter.png_write_find_filter]  (filter lane, [pngwutil.c:2548])
        -> [Deflate.deflate] via [defl_pump] at the geometry
           [Chunk.idat_zparams] pins        (deflate lane + container lane)
        -> [Chunk.encode_stream]            (container lane: sig, IHDR,
           which applies [Chunk.optimize_cmf] and cuts IDAT at 8192)
        -> PNG bytes

    THE DECODE PIPELINE ([png_harness.c:273-304] [decode_raw]):

      PNG bytes
        -> [Chunk.parse_png]                (container lane)
        -> IHDR match + [Chunk.idat_stream] (container lane)
        -> [Inflate.inflate_model] via [inf_pump]  (decoder lane)
        -> [Filter.png_read_filter_row]     (filter lane)
        -> pixels

    CHECKSUMS.  Both ends go through [Checksum.crc32_ref] (which
    [Chunk.crc32_bytes] is now defined as) and [Checksum.adler32_z]; the
    braid identity [ChecksumThy.crc32_braid_eq] connects those to the
    braided loop the delivered binary actually runs.

    [cd_front] — the P3 front end — is §6: [png_check_IHDR], the
    pre-IHDR chunk scan, and [png_read_transform_info]'s
    post-transformation rowbytes arithmetic.  What §6 deliberately
    does NOT transcribe, and why that is sound, is stated there.

    NOTHING in this file is [Admitted]; there are no [Axiom]s,
    [Parameter]s or [Hypothesis]es. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel
  Require Import Base Checksum ChecksumThy Filter Chunk Inftrees ZBitsIn
                 ZBitsOut InflateFast Inflate Trees Deflate Harness.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_Codec () := KReplay.lz_vm "##QlI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2eq!s@49Datatypes4bool00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel5Codec=ihdr_ct_bd_okK!tQA1C!sF;9andb_prop!sI<4andb!sD<3orbC56Stdlib6ZArith6BinInt1Z3eqbK!vt?2!sD=8positive03!sKG2!u6=neg!tq>lt!tqA1!tLG1!xRthunk:CT_PALETTE!t-x6CT_RGB!t&x=CT_GRAY_ALPHA!t1x<!u5%!t0%!}U83and!}p;or00C!s[8iff!s?,7Classes9MorphismsDiff_impl_subrelationC4!yv&4Bool!s'$<orb_true_!swBB!sn-!}A$er!sU?:respectful!sM5>!sM+_Prop?or_iff_m!s<&!sW-Program6Basics4impl!#3L<unit!#3L-!td5F!u;/!tp?!sY,@!sY1f!sS@Freflexive!vA&_proxy!sY?I!sY,!sc0!s\7?R!x7'!s6%=iff_R!s\'!#3D;6eqb_eq!tT?N!sl+_partial_app!wX6!zA-6or_indK!zw;1!s@<2!#8XA2!zg6=neg!zh/!sG5orb_fals!{1:!z32@and!z41!v];2l!vy>ltb_ge!}Y9not!s_<7eqb_neq!v$=list01I!u_'9micromega:ZM!s1';!s|%Proof!#=y>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKindI!~BA!t\=4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2!u2F7!t<I1!z?<6option!t;H6!x><8B!sJ&!sH6!{/-CZ!sT$Checker_sou!#3_:eq01!srA=!sr0!sR6!{=&4f!z$5!t3%5False00I!#G:v8PostInfo!#HByGpng_read_transform_infoK!uC~fo!#E3y<!uC$owbytes!#6d78eq_ind_rC!{/;3s!#3W>prod00K!sFA1!#Hh=o!tH>fs!#8P<3add!sC<4lan!sD=3mul!t`>e!#Jg=div!#=c8!ve%!{u84True!vB4!sB/1!sz89!|U$_ind".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.
Local Open Scope bool_scope.

(** * §0  Cross-lane consistency

    Five lanes wrote thirteen files without seeing each other's.  Where two
    of them transcribed the same C fact under different names, the fact is
    pinned here rather than assumed.  Each of these is the integrator's
    receipt for one audit finding; all are [reflexivity] or a four-way case
    split, so they cost nothing and they fail loudly if a lane's file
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

(** [Harness.v]'s [channels_of] is [png_harness.c:230-238]'s own switch;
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
    Since the audit made [Chunk]'s copies aliases, this is [reflexivity] —
    which is exactly the point: there is now one definition. *)
Lemma encode_do_filter_is_filter_lane : forall ct bd w h,
  encode_do_filter ct bd w h = png_start_row_filters (png_ihdr_do_filter ct bd) w h.
Proof. reflexivity. Qed.

(** The container's CRC is the checksum lane's CRC is the braided loop the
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

    [encode_raw] ([png_harness.c:264]) hands libpng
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

    This is the loop [wp4d/streamcheck.py] validated: 434 reconstructed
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
    That round trip through the header byte is the reason the two lanes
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
    [harness/infcheck.py] agreed on. *)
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

(** [png_harness.c:246-268].  [None] is the C's [return 0]: a
    [png_create_*] failure or a [png_error] caught by [:253]'s [setjmp]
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

(** [png_harness.c:273-304].  [Some pix] is [return 1]; [None] is the clean
    [return 0] — the IHDR/rowbytes mismatch at [:288-292], or a
    [png_error] that is not an allocation failure. *)
Definition dec_raw (enc : list Z) (s : Shape) : option (list Z) :=
  match parse_png enc with
  | None => None
  | Some cs =>
      if negb (all_crcs_ok cs) then None else
      match read_ihdr cs with
      | None => None
      | Some (w, h, bd, ct, comp, filt, il) =>
          (* [:289] [png_get_IHDR] fails for an out-of-range IHDR; [:290]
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
              (* [:292] [if (rb * h != outsz) goto done]. *)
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

    [png_harness.c:360-400].  P3 decodes an ARBITRARY input PNG to
    canonical RGBA8 and round-trips those pixels.  Between [png_read_info]
    ([:373]) and [png_read_image] ([:393]) it installs five
    transformations and then asks libpng what shape the rows now have:

<<
      png_read_info(p, info);                            /* :373 */
      if (!png_get_IHDR(p, info, &w, &h, ...)) goto done;/* :375 */
      if (!w || !h || h > 100000000u / w) goto done;     /* :376 */
      png_set_expand(p);                    /* :378   pngrtran.c: 868 */
      png_set_scale_16(p);                  /* :379   pngrtran.c: 183 */
      png_set_gray_to_rgb(p);               /* :380   pngrtran.c: 951 */
      png_set_add_alpha(p, 0xffff, PNG_FILLER_AFTER);
                                            /* :381   pngtrans.c: 205 */
      png_set_interlace_handling(p);        /* :382   pngtrans.c:  99 */
      png_read_update_info(p, info);        /* :383   pngread.c:1116  */
      size_t rb = png_get_rowbytes(p, info);             /* :385 */
      if (rb != (size_t)w * 4) goto done;                /* :386 */
      ... png_read_image(p, rows);                       /* :393 */
      assert_roundtrip(p1, w, h, 8, PNG_COLOR_TYPE_RGB_ALPHA, 0, 1);  /* :395 */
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
    consequences, all recorded below: [:386]'s [rb != 4*w] guard is DEAD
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
    [Some] as soon as the signature, the IHDR chunk and [:376]'s area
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
    binary accepts: measured, 357/357 (see the validation note at the end
    of the section).

    WHAT IS FAITHFULLY MODELLED AND WAS NOT BEFORE: [png_check_IHDR]'s
    twelve rejections including libpng's [PNG_USER_WIDTH_MAX] /
    [PNG_USER_HEIGHT_MAX] of 1000000 (which fire long before [:376]'s area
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
    ([png_harness.c:370]) with [png_set_sig_bytes(p, 8)] ([:372]), so the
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
    ([pngget.c:872], i.e. [png_harness.c:375]).  Each failing test raises a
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
  ltac2:(KReplay.run1z (kr_t_Codec ()) [] "#0u`p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2g0000S10Q!s%-g000NS11g000hS12g001HS13f1f2O2g002kS14O3g003KS15g003nS16g004LS17Q!s%'g004iS18f3g005FS19g005dS1:O1O2S1;Q18f3Q!s=$6IS1<Q!s@$1S1=O2O2!sD'Q1<Q!sB->O1S1?!sG4!s=$@O1S1A!sB4!s=$BO1S1CO!u9%6nS1D!tw/7LS1Ef2g007iS1F!sg%2!sg$!t|$!s7,g008GS1G!tb,O1S1H!sI%E!tA'G!sB-If2O2O2!uk%JQ!tG&6!sw$g008lS1K!sc&Af3!so%6!tk'!sJ%:LS1L!tR&g00;hS1M!tc+g00=KS1N!tQ&f3Q!uz%O2O1S1Of0!wr$>mS1PQ11Q12Q1JQ14O3!s4'O!s4$O2Q!sG,!tN+!tT'4!v&,S1Q!s8&!wn+4Q!wY,4Q!wI,4Q!w9%Q!w4-!tq&!w&$;!wp+!v_,I!uz%!t8%R!ti$S1S!tg'!v[-3Q!vV-4!vV43Q!vQ'3Q!vL,3Q!vG,4!vG0T!t9&Ug00?HS1V!tA$0f5!up+3Q!s;/=O3S1W!s90?O3S1X!s90A!w,&!s3$CO!uQ%2O2f0!w1<6!w1/Y!s8&!w1+6!w1-6!w1-6!w1:5!w1&8!u?-2S1Z!s:+!w@/5!w@'!y60!w:-6!w:/7!w:46!w:+6!w:-6!w:-7!w:-!t3&5!uw38!tw/[!s8&!uw+8!uw-8!uw-8!uw&S1\!uz37!uz+7!t%/]!s:+!uz/!uL$O1S1^f!xa$!{z+\!v30^!|C5!u<19!t9/_!s8&!u<+9!u<-9!u<-9!u<+`!zN&a!wM1!uJ'8!uJ&[!ut+!u;/8!u;'b!sl&c!zT,:!{7,S1d!s>0!{:$e!s90!{:$f!s90!{:,:!{:+S1gO2S1h!{@/!v-1;!v-/i!s8&!v-+;!v--;!v--;!{=+!zO4!v$';!v$&i!sX+!v$/;O!z&,g00?bS1j!to9=!to,!s5&!tl+=!tl-=!tl&S1k!s5&CO2S1l!tr+V!t,'k!u'0l!yG&S1mO2g00@;S1n!tX9>!vI/o!s8&!t[+>!t[&S1p!s5&AO2S1qO2S1r!s8&!ta$s!ta5r!x}&t!s7's!s7&uO2f0O3i205lemmapB0120g00@lS1v!uB$lO2f!v:$mQ1jQ1t!s}-p!u`0q!u`+w!u`$ALS1xp-0!s%%i211BpB1121i221A!s1$2S1yg00B;S1z!sP+pB1000!t;$!s;&!s2$jO4S1{O4S1|Q1Vg00BbS1}Q!s_1121!s_2g00CSS1~O4S20O4S21g00D1S22g00DQS23!sf7jg00ED!sh%O2S24Q1{Q20Q!sT'!sK%Q24!s/$~Q1nO8O8S25!xH48f?!xE-26!s8&!xE$S2!sG'?O2S28O2S29!s8&AO2S2:!x9429!x$%2;!s7':!s7&<!}:/!si$C!sd&S2=Q2=g00F1S2>!v5+Fd!s1+GZO3S2?Q2=O4O=!xs%Q1v!xP$q!y9$2!tQ$wQ1uO2!up$;!tb-7!xv/28!xv'2@O2Q1xQ1yQ!wz$Q1}Q21Q22Q25!y\-!vF'@!vF/A!s8&=O2S2BO2S2C!s8&!vI$D!uQ+E!ui,@!vT$!s>&F!u%&!ts+C!s?&G!s7'D!s7&HO2S2IQ!sX%}Q2EQ2If0Q2F!s%$!vN&Q2?Q2FO4O6!t>0!w%,JQ2J!sT1J!vj127Q28!vj-VQ2@Q2<O2Q2=!vr&G!t}-A!vr0B!vr+K!vrB!vu/8fA!vr/L!s8&!vr$M!u0+N!uH,A!v}$!s>&OO2S2P!sC0!v},Q!v},!u%+L!sB&R!s7'M!s7&SO2S2TQ!sx%UQ!sc%}Q2PQ2U!s/$NQ2Tf0Q2O!s%$!vc/O!w9$2Q!s%$!s?/Q!wR1A!wR/VQ2V!sT1V!wR2AQ2B!wR01VQ2KQ2HO2!xw%2J!wZ&!uC%0!vh-3S2W!wKE!wN+8fB!wK/X!tr&Y!sF0=!u2+ZO2S2[!sC0!wY,\O2S2]!sC0!wY,^!wY30!tH-3S2_Q!t'%`Q!sn%aQ!sY%}Q2]Q2a!s/$[Q2`!s/$YQ2_f0Q2Z!s%$!vi/Z!wX%\!s%$!s?/\!s?%^!s%$!s?/^!wq1B!wq/bQ2b!sT1b!wq,g00HJS2c!{,/!wz11VQ2WQ2SO2!yt$!yq%2V!x&&Z!u},=O3S2d!w}K0fC!vX/e!u3,C!wr/fO2S2g!sC0!wr,hO2S2i!sC0!wr,j!z70e!tC,!tv$kO2S2lQ!si%mQ!sT%}Q2iQ2m!s/$gQ2lg00HjS2n!#:]6{!uT'e!vz1eO4Q2fQ2kf0O;Q2h!s%$!sG/h!x2%j!s%$!s?/j!x21C!x2/oQ2o!sT1o!|}-2c!{G&!x$5_Q!wY$2\O2!zJ%2b!x$&h!v0,?O3S2p!x$MD!x$/q!s;,=!#6>$r!u;,D!wu/sO2S2t!sC0!wu,u!u0+!sf&!sx$!th$vO2S2wQ!sI%}Q2tQ2wQ!w\Br!vL1rO4Q2sQ2v!w\%u!s%$!sG/u!wC1D!wC/xQ2x!sT1x!wC1!zS%!#5A1lQ!vq$!yp$2o!w;&u!uQ,AO3S2y!w;ME!w;/z!s;,!w;$!s5,?!wJ%{!uB,E!w,/|!tr%!sF&!sX$!tW$}O2S2~!vtC{!u}1{O4Q2|Q2}!vt$!t?/!v[+30Q30!s\030!v[1!xt%!#=J-wQ!v6$2x!vS%30!tz,CO3S31O2!tw920!si$x!sA2!#Fl$S32!w'5O7!w,3F!w,-33!s;,=O3S34!w0+F!zZ%35!s8/AO3S36O2S37!ui17O4!v=,F!v=,!sa,!uO$8f0O;!v8,!vf%!v8'2~Q31O2g00IeS39Q37Q38Q1VQ33!s+$4!s+$!yM$36Q3!#Q^$2O2!sO$9!uZ0G!uZ/:!s;,!uZ$;!uH+G!uZ&<O2S3=!s;,!u]$>!t7$:!s+$;!s+$<!s+$>!sN,!uJ$?O2S3@O2S3AO2S3BO2Q3=!t_'!sP$H!t\/C!s;,!t\$DO2S3E!s;,!t_$F!t8$C!s+$D!s+$F!su0!to$G!s6,!tW$HO2S3IO2S3JO2S3KO2Q3E!tW$!sM$I!tT/L!s;,!tT$M!t3$L!s+$M!t9,I!t^&N!s90!#Ts+I!tI$O2S3OO2S3PO2S3QO2Q3Lg00JAS3!#A0&J!tK/S!st,J!tN&T!s90?!#Kt+!s6$!t?,JQ!#V4'3UO2S3V!#Q1$31H!ym$3Q3Mg00J[S3WQ3SQ3VQ3RQ3TQ3Uf0O3O3!sL%f0O6i242H0!s6$4Q3FQ3WQ3LQ3Q!s/$MQ3P!s`$NQ3O!s`%!sb&4f0O6!t:'>!sS$CQ3K!s/$DQ3J!s/$FQ3I!se$GQ3H!se'!tK/!tE'8!sU$:Q3B!s/$;Q3A!s/$<Q3@!s/$>Q3?!sg2!tP&2123!s+Si252_!vH%5!t[&1f0O2n20010!s#$12!s/&!s^'!sR51!sR:!wz,3!x],!s;0!xZ$X!s90!yv$Y!s90!x],3Q!#d#-Q15Q1RQ1T!#_D'SQ1UO!#hK=ZQ!#c/$!#XO'5Q!#Z++5Q!#[r+5Q!#d184!#[g%Q!sM%4!#[g04O!#czA4!#cz-5!s`%!#cz,4!#cz'4!#cz,4!#cz,!tr'!#cz,!vG'5Q1FO3S3Z!s9$!#gt09!#m]+S3[!s\&X!sF,I!vs'S3\!#gw=]Q!#cj$!v]+7!v]-7!v]-7!v]:6!v]&Y!sM%6!v]16!v]C7!v]/8!v]47!v]+7!v]-7!v]-8!v]55Q1`Q1b!yY+aQ1cO!#ea<!#cx+2!s5&!v'+:!v'-:!v'-:Q!#bVC9!v6&_!sX%9!v619O!x^7:!x^$!s6$!#e=/!xN+f!sO,IO3S3]!up&!#e,;<!#Pb,3^!s8&!uU+<!uU-<!uU-<!uUE<!uU%3^!sX+!uU/<!uU0!wA/Df0!s>+1Q12f1g00K5S3_O3!#@r&`!sA&0Q3_!tN-f1!s`&S3a!#a3%3!#iu%f2Q!sg,g00KUf0O1f1!#5K/!s-%0i261bpB0126Q12Q3`pB1126f0!uV0>!x,&o!uV%>!uV1>O!|g$b!#cx$!tn$3b!t|&!#gf4Ef?!st%26!st%?!st&S3c!sw&?O2S3dO!u=%!vM,3c!uy/3d!s4$O2S3eO2Q!#gF5Ef@!t8&AO2S3fQ!#\m$HO2S3gO2S3h!t>&@O2S3i!t>5h!s7$S3!u;'3i!s7&k!#g$$!#C_$g00L6S3l!tn$d!#Ce%3eQ1jQ3j!st-f!u40g!u4+mO!#JP-Pg00LWS3n!#JU,!uN/EfA!uK$S3oQ2LO2S3pQ!#Zi$!uN$q!u<5p!u'&!#O'&3q!s7&s!|8/!v#$A!sd&S3tQ3t!#Fp0t!#I[,3l!uE$g!#FJ&PQ3mQ3kO!#IT$r!tK-o!uk/2L!uk+u!uk1Q!uf0!#4I-EfB!uf&vQ2X!tn+w!sI'8fB!uq$!s>&x!t]%!tO,v!s?&y!tR'X!s7&zO2S3{Q!sX$3nQ3wQ3{f0Q3xQ3!#P&03x!#PX-!vF$B!t>+|Q3|!sT1|!vF2!wm%!vF'1PQ3uQ3sO2Q3t!vN&yg00MIS3}Q1FfBO2S3~!v<B!v?+EfC!#4%%_O3S4!#iA,!#Z&+!sC'1O2S42!sH0!vV+43!tm,!tU$CO2S44Q!s[%5Q43O2S46Q3nQ42Q45!s/$0Q44f0Q41Q41!uz041!vP$43Q43!s?13!vi4C!tQ+7Q4!#M{047!#]l/MeS48!x|&!vm-1PQ3~Q3zO2!x:&|!vu%47Q3}fCQ1IO2S49!#Pp>PQ1xQ!#P[%!w30O7!v30DO2S4:!v`,D!w&4!#N%&!sE'!w#,<O2S4=!uV1=!#PS+!v&$D!}s'3}fD!u/&>!#PP,48!vP&!uu'46Q!uP$1jQ4;g00NES4?Q2qO1S4@!yZD!uK%EO2S4A!u+,E!uK4BO2S4C!sH0!uN,D!wO+4AQ4?Q2zO1S4!s{$FQ!sD$3nQ4CQ4F!#W1<!tk$4A!v;1AO4Q4BQ4Ef0O;Q4DQ4D!sG1D!yb$3}fE!vI&GQ4G!sI1G!yW0N^S4H!w{/!y\14:Q!vS$4<O2Q4>!vu&DQ4?!uq$0!un%3O1S4I!vzJFO2Q4?Q33O!|V$J!vb,F!vb/K!x<&J!t:,F!t:+L!zx;!vX,!#pR04JO4Q4KQ4L!vX$3}fF!v?&MQ4M!sQ1M!#4[,4H!xH&!v5-4FQ!uc$4GO2!$:N$O?g00O_S4NO1g00PKQ!s0'kQ10f!#Wv$QIQ10!s<$Qgg00RKS4O!s8'S6S4Pg00SUS4QQ4Qg00T5S4Rg00TUS4SQ!sQ&Q4PQ!sG$Q4RQ!s=Pg00U9S4T!sB;]S4U!uC%VHS4VQ10!#9X$4Wg00VkS4Xg00WR!s>$:O2S4YO4Q22O7g00X5S4Z!tZ9!t>8Q!t9$Q4Yg00XYS4[Q!t?&!zB'!t%&O6O7Q!t$YQ!s{,H!sv2!s_CX!s_'!y5$\!sb'7g00Y@Q4Q!ww$YbS4]!tg\W!s{&Q!sj^!tr%=!uS+!srd3[!srm1?!sr-!s[F!w+,!s$&8g00ZF!s_,R!|Q$Zhf0f2g00[ZS4^Q12Q1!#c2&2g00\4f0f!#K[&dg00\`!{-%f1O3O4i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!~h$:!so$P!#4w/0!tI&0f!zy,3g00]?S4_!#K/$!sH/HO3Q!s>-3}f!yz%O2!#O/+1!#OE+!s6'=!s61!#OO'!sF'?!#Dx%!s3$!#U%'O2!t7%pB112:f0fGf1O2i2;7__arith!uZ$;!#\/W4!#[O$!#[[$!#\%{!u~&!#[o0!ut'3Y!sO,!uj-!sQ,4!vg24!vg24!vg24!vg/4!s{-Q11g00]\S4`g00_<S4af8f7f6f5f4O5g00`iS4bf!#XY$Q1NQ1!$0u$<Q1BO1O1S4cg00bIS4dQ4cf8O2O7O3f0Q3Zg00ckS4e!zc%!s+$!#;Q$3f0f8O!#Sc+4`Q4af;f:f9f1f7O5Q4bf;f:!t@,4cQ!t-%;O2O7S4fO3!xi$3i2<2ct!wF$<!t,+Q1Ff7!t-+!uz'8!#`>68!vW28!#`;$4g!s90!#`;+8!#`;,!u12!tD%5Q4fO3f!#Ck$0!$@4,3Q!v$&!s6%!v,/!||+4O3S4h!s~,>f=!|B$f:!v2%>f=!v26>!v2%i!v2,=2bd!v2$=!t2/!#[+-!v8$EQ1Ff9O2!sH$!uE+bf?f>!s6$0Q18g00dIS4jQ!$Qv%2g00df!s4%O2S4kQ18Q1FQ3[O2S4lg00eFS4m!sU+Q!~|%IQ1=n!{~'20000Q1AO4S4nQ!sS1Q1DQ!$?L$FO2O1g00efS4o!u5$?O2S4pQ1F!sp3!s_%!#FD'Q!#v%$!$%C'!sU1S4qO4!s93rO3S4s!#r2%AQ4s!sG01S4tg00fCS4u!t{,4k!#\R$Q4oQ!s>+4rO3Q1=O2S4v!s-$!sG$v!uE%2!uc,4o!s<$?O2g00f`S4w!uv/g00g=S4x!sJ'!v+&Q!sL,!s{$3[O!$SK'!se/Q!s`&=!s`,3[!v+9!u^3y!y<-4y!sD-101S4z!#@S/!uC,vQ4z!vs0!sT${O3Q!yP+4{O3S4|g00g[S4}Q4|Q4tO2S4~!u0%g00h8S50!wE$~O2Q4}f?g00hUS51Q4~!#`+&5!u|$4}f?!sM%1!#g-$!$Uh,5!}R$AO2!t^1O7!{B+A!zO$!|Q$!vT%!tE&cO2S53!t'%51!sE$AO2S54!tF2cO2Q!t47000O7S55O3f!{/':!wG&S56!|u3@f?!x<-j!yo04l!{~-I!|:%57Q!|g4!{u6S58Q4qO4S59!s?3:O3S5;!{L+5;!xl25<Q!{GD5:!{G'5=!{G+5=!{G75!$IN$Q!{B1Q4x!s@+!{=65=!{=@!tC+!{=P5!$Ii,Q5>!zg25?!{=95=Q5?!{=45@!{=/5@O3S5AQ4}Q5AQ5<O2S5B!yl05B!{3%@Q51Q5B!{-4@!sH%!zt@!yA$!zt53!sf&!z^0@!z^DC!z^$4^!#8=-!t'-!{J$1?O2O7O2S5D!#8g8!zp6!z_/4p!zC&E!zC3FO3S5G!zC,G!wr3H!zCFF!zC+I!zC,I!zC8I!zC<I!zC=I!zCAI!zCXJ!zC/J!ym3K!zC:IQ5K!zC5L!zC0LO3S5M!zC$MQ5HO2S5N!zC1N!#6P%!zC$N!#6K5!sH$!zC=55O3eQ!x{Z1F!x{&O!x{3PO3S5Q!x{,Q!vR3R!x{FP!x{+S!x{,S!x{8S!x{<S!x{=S!x{AS!x{XT!x{/T!xM3U!x{:SQ5U!x{5V!x{0VO3S5W!x{$WQ5RO2S5X!x{1X!x{/X!x{7X!x{En0112601!s<%pB2126Q!#;+]=!#;+%YQ!#:W4ZO3S5[!y=,[!vl3\!y=FZ!y=+]!y=,]!y=8]!y=<]!y==]!y=A]!y=X^!y=/^!xg3_!y=:]Q5_!y=5`!y=0`O3S5a!y=$aQ5\O2S5b!y=1b!#:W-b!#:W6b!y=A!#9_$!#3;NYQ!#9#4cO3S5d!xk,d!vB3e!xkFc!xk+f!xk,f!xk8f!xk<f!xk=f!xkAf!xkXg!xk/g!x=3h!xk:fQ5h!xk5i!xk0iO3S5j!xk$jQ5eO2S5k!xk1k!#3&-k!#3&6k!#9#qYQ!#8n4lO3S5m!xj,m!vA3n!xjFl!xj+o!xj,o!xj8o!xj<o!xj=o!xjAo!xjXp!xj/p!x<3q!xj:oQ5q!xj5r!xj0rO3S5s!xj$sQ5nO2S5t!xj1t!xj/t!xj7t!#8nX!#9&7!#X='=!$0|+!#W@$5Q4b!s<%!#XC3=O2O7S5uO3e!#_d%:f0f2O7!s4$4!$03$V!#Y|+!#[+/9Q1?O3S5v!s90!#[++9!#[+/!$3S$g!tv0f;!tp'5u!#OT$!s_$;!t7$S5w!#[3&=!yo$!#Zq,@f?!#Zq$<!uT%!#IP&!uT1@!uT%x!#Zq&!#Zk6!$Xm&!#Zf%;O!#Zf3Af@!}#?!#Yr:=!{K+!#Yb?!$q_$!u3$!#Zy1S5y!#YX35zO3S5{!~$,{!{W3|!~$Fz!~$+}!~$,}!~$8}!~$<}!~$=}!~$A}!~$X~!~$/~!}R260!~$:}Q60!~$461!~$/61O3S62Q4}Q62Q5|O2S63!~$063!~$%AQ51Q63!~$4!sH&!#Q2?!y\$!#Q29A!#Q21A!#Q2B64!#Xj,!$;I$O1S65!zy3BfA!zy?!#J{-58Q5yO4S66!z1267O3S68!z1+68!w`269!z1E67!z1'6:!z1+6:!z176:!z1;!s@'!z166:!z1@!tC+!z1P6!$~K,Q6;!y[3<!z196:Q6<!z15=!z10=O3S6>!z1$>Q69O2S6?!z11!uy$}fB!z1$?!z14B!sH%!z1@!xl$!z1:B!z12B!z1D@!#X=0!{63!zu$!#X='6A!#6>K!#X=1!zC%B!zC3CO3S6D!zC,D!wr3E!zCFC!zC+F!zC,F!zC8F!zC<F!zC=F!zCAF!zCXG!zC/G!ym3H!zC:FQ6H!zC5I!zC0IO3S6J!zC$JQ6EO2S6K!zC1K!#5N-K!#5N6K!zC@64O3eQ!x{Z1F!x{&L!x{3MO3S6N!x{,N!vR3O!x{FM!x{+P!x{,P!x{8P!x{<P!x{=P!x{AP!x{XQ!x{/Q!xM3R!x{:PQ6R!x{5S!x{0SO3S6T!x{$TQ6OO2S6U!x{1U!x{/U!x{7U!x{E!#F97!#:WTYQ!#:F4VO3S6W!y+,W!v[3X!y+FV!y++Y!y+,Y!y+8Y!y+<Y!y+=Y!y+AY!y+XZ!y+/Z!xV3[!y+:YQ6[!y+5\!y+0\O3S6]!y+$]Q6XO2S6^!y+1^!#:F-^!#:F6^!y+A!#9N$!#3&NYQ!#8n4_O3S6`!xk,`!vB3a!xkF_!xk+b!xk,b!xk8b!xk<b!xk=b!xkAb!xkXc!xk/c!x=3d!xk:bQ6d!xk5e!xk0eO3S6f!xk$fQ6aO2S6g!xk1g!~q/g!~q7g!#8nqYQ!#8]4hO3S6i!xj,i!vA3j!xjFh!xj+k!xj,k!xj8k!xj<k!xj=k!xjAk!xjXl!xj/l!x<3m!xj:kQ6m!xj5n!xj0nO3S6o!xj$oQ6jO2S6p!xj1p!xj/p!xj7p!#8]X!#X+@?f>Q1=!#TY$5Q!#vv,!#UQ0?O2O7S6q!#X#+<f0f4!#X#8;!#Wo$6r!s90!#Wo+;!#Wo'S6s!sJ,<!s]&t!s90!s],<!s]&S6u!u60f!u5+6q!#XD,=!su&v!#XD&?Q!#XD1BfA!#XD$>!uq%!#IW&!uq1B!uq%w!#XD>!zd$!#XD+!{^$x!sF$!#<s,CfB!}B?!#XG:!$bC$O1S6y!#XJA!#LE$!u9$?!~33z!#XJ36{O3S6|!~F,|!{u3}!~FF{!~F+~!~F,~!~F8~!~F<~!~F=~!~FA~!~FW7!#X+,Q70!}p271!~F:~Q71!~F472!~F/72O3S73Q4}Q73Q6}O2S74!~F074!~F%CQ51Q74!~F4C!sH%!#Q??!y_$!#Q?9C!#Q?1C!#Q?B7!$26->!z&'7!#v03DfC!z|?!#XJ16zO4S77!z1278O3S79!z1+79!w`3:!z1E78!z1'7;!z1+7;!z177;!z1;!s@'!z167;!z1@!tC+!z1Q!#X+,Q7<!y[3=!z197;Q7=!z15>!z10>O3S7?!z1$?Q7:O2S7@!z11@!z1%D!z1$@!z14D!sH%!z1@!xl$!z1:D!z12D!z1DA!#XJ0!{63!zu$!#XJ'7B!#6AK!#XJ1!zC%C!zC3DO3S7E!zC,E!wr3F!zCFD!zC+G!zC,G!zC8G!zC<G!zC=G!zCAG!zCX!#X+,Q7H!ym3I!zC:GQ7I!zC5J!zC0JO3S7K!zC$KQ7FO2S7L!zC1L!#5N-L!#5N6L!zC@75O3eQ!x{Z1F!x{&M!x{3NO3S7O!x{,O!vR3P!x{FN!x{+Q!x{,Q!x{8Q!x{<Q!x{=Q!x{AQ!x{X!#X+,Q7R!xM3S!x{:QQ7S!x{5T!x{0TO3S7U!x{$UQ7PO2S7V!x{1V!x{/V!x{7V!x{E!#FW7!#:WTYQ!#:F4WO3S7X!y+,X!v[3Y!y+FW!y++Z!y+,Z!y+8Z!y+<Z!y+=Z!y+AZ!y+X!#X+,Q7[!xV3\!y+:ZQ7\!y+5]!y+0]O3S7^!y+$^Q7YO2S7_!y+1_!#:F-_!#:F6_!y+A!#9N$!#3&NYQ!#8n4`O3S7a!xk,a!vB3b!xkF`!xk+c!xk,c!xk8c!xk<c!xk=c!xkAc!xkX!#X+,Q7d!x=3e!xk:cQ7e!xk5f!xk0fO3S7g!xk$gQ7bO2S7h!xk1h!~q/h!~q7h!#8nqYQ!#8]4iO3S7j!xj,j!vA3k!xjFi!xj+l!xj,l!xj8l!xj<l!xj=l!xjAl!xjX!#X+,Q7m!x<3n!xj:lQ7n!xj5o!xj0oO3S7p!xj$pQ7kO2S7q!xj1q!xj/q!xj7q!#8]X!#XJ@Af@Q1?!#T_$5Q!#w',!#UW0AO2O7S7r!#XJ+>f0f6!#XJ8=Q!#WX,=!#WX&7!#X5,>!sH$S7t!s6,CO3S7u!tg0f!tf+7r!#W{,?!sc&!#W{'AQ!#W{1DfC!#W{$@!uJ%!#I0&!uJ1D!uJ%!#W{1S7x!#W~0!%YS&!#W~%?O2S7y!sF$!#<O,EfD!|v?!#W~:!%7d$O1S7z!$[777{!sU'E!u7$!#X%&A!sN3|!#X%11S7}O3S7~!}},~!sG280!}}F}!}}'81!}}+81!}}781!}};!s@'!}}681!}}@!tC+!}}P82!}}-8!|82S83!}}981Q83!}}484!}}/84O3S85Q4}Q85Q80O2S86!}}086!}}%EQ51Q86!}}4E!sH%!#Pv?!yb$!#Pv9E!#Pv1E!#PvB87!#X%,@!z,'88!{#3FfE!{#?!#X%17|O4S8!$O328:O3S8!$bd+8!$bd28!$bdE8!$bd'8!$bd+8!$bd78!$bd;8!$bd<8!$bd@8!$bdW8!$bd-8!$bd28!$bd98=Q8!$bd48!$bd/8@O3S8A!z1$AQ8<O2S8!$bd08!$bd%F!z1$!$bd4F!sH%!z1@!xl$!z1:F!z12F!z1D!$bd1!{63!zu$!#X%'8D!#6DK!#X%1!zC%!$Pc28FO3S8!$bd+8!$bd28!$bdE8!$bd'8!$bd+8!$bd78!$bd;8!$bd<8!$bd@8!$bdW8!$bd-8!$bd28!$bd98IQ8!$bd48!$bd/8LO3S8M!zC$MQ8HO2S8!$bd08N!#5N-N!#5N6!$bd@87O3eQ!x{Z1F!x{&!$Pt28PO3S8!$bd+8!$bd28!$bdE8!$bd'8!$bd+8!$bd78!$bd;8!$bd<8!$bd@8!$bdW8!$bd-8!$bd28!$bd98SQ8!$bd48!$bd/8VO3S8W!x{$WQ8RO2S8!$bd08X!x{/X!x{7X!x{E!#F67!#:WTYQ!#:F4YO3S8Z!y+,Z!v[3[!y+FY!y++\!y+,\!y+8\!y+<\!y+=\!y+A\!y+X]!y+/]!xV3^!y+:\Q8^!y+5_!y+0_O3S8`!y+$`Q8[O2S8a!y+1a!#:F-a!#:F6a!y+A!#9N$!#3&NYQ!#8n4bO3S8c!xk,c!vB3d!xkFb!xk+e!xk,e!xk8e!xk<e!xk=e!xkAe!xkXf!xk/f!x=3g!xk:eQ8g!xk5h!xk0hO3S8i!xk$iQ8dO2S8j!xk1j!~q/j!~q7j!#8nqYQ!#8]4kO3S8l!xj,l!vA3m!xjFk!xj+n!xj,n!xj8n!xj<n!xj=n!xjAn!xjXo!xj/o!x<3p!xj:nQ8p!xj5q!xj0qO3S8r!xj$rQ8mO2S8s!xj1s!xj/s!xj7s!#8]X!#X%@!#vQ&Ff?!#U]$!s7'!#U]0CO2O7S8t!#X%+@f0f8!#X%0!#Vw&CO3S8u!#Vw&CQ!#V'2!yo$4O3Q!#Uy_!#UM/!&:T&AQ1!#e}28v!#UM38wO3S8x!{I,x!sG3y!{IFw!{I+z!{I,z!{I8z!{I<z!{I=z!{IAz!{IX{!{I/{!zs3|!{I:zQ8|!{I5}!{I0}O3S8~!{I$~Q8yO2S90!{I090!{I-90!{I6!sH$!{IAf0Q!#TFb8vO4S9!vF11S92O3S93!y&+93!sG34!y&E92!y&'95!y&+95!y&795!y&;!s@'!y&695!y&@!tC+!y&P9!&fQ,Q96!xT297!y&995Q97!y&498!y&/98O3S99Q4}Q99Q94O2S9:!y&1:!#@~,9:!#@~5!sH$!#@~o!#S#0!x|%!#Y{00S9<O3S9=!x|,=!vS3>!x|F<!x|+?!x|,?!x|8?!x|<?!x|=?!x|A?!x|X!&X-,Q9@!xN3A!x|:?Q9A!x|5B!x|0BO3S9C!x|$CQ9>O2S9D!x|1D!#3$-D!#3$6D!#S#~!x{&!#G429FO3S9!#X|+9!#X|29!#X|E9!#X|'9!#X|+9!#X|79!#X|;9!#X|<9!#X|@9!#X|W9!#X|-9!#X|29!#X|99IQ9!#X|49!#X|/9LO3S9M!x{$MQ9HO2S9!#X|09!#X|-9!#X|69N!#S#~!#S#1!#9#4OO3S9P!y+,P!sG3Q!y+FO!y++R!y+,R!y+8R!y+<R!y+=R!y+AR!y+X!$1j,Q9S!xV3T!y+:RQ9T!y+5U!y+0UO3S9V!y+$VQ9QO2S9W!y+1W!#9#-W!#9#6W!#S#t!#8n4XO3S9Y!xk,Y!vB3Z!xkFX!xk+[!xk,[!xk8[!xk<[!xk=[!xkA[!xkX!$1Q,Q9\!x=3]!xk:[Q9]!xk5^!xk0^O3S9_!xk$_Q9ZO2S9`!xk1`!~q/`!~q7`!#S#s!#8]4aO3S9b!xj,b!vA3c!xjFa!xj+d!xj,d!xj8d!xj<d!xj=d!xjAd!xjX!$1P,Q9e!x<3f!xj:dQ9f!xj5g!xj0gO3S9h!xj$hQ9cO2S9i!xj1i!xj/i!xj7i!#S#{C!#S#&!#R`?!%oN,211000!s'$!sF~!sF,3f6!$^e33\!$+z+6Q!%7i06Q!%oH06Q!%oH,6!%oH'!u},:f9!%o@$!#U|$:f9!#U|5:!%n}'!so%7!tD%!%7s-!#U_&f0f!&y++!t3'=f<f;f1!%8g'!$,I,!%n]-=!%k<$!%n]&dQ1h!sj2!sJ%!%9T%!&5T$0!''i,!%mc?=!%mc+9j!s~,!%9p%=f<O5Q!%9Q=!''-/!''\$i2Q12Q3!$?k$2p-0f0Q4_g00iN!z:&!|}&i2>1!yt%>g00ijQ14f0O6S9k!sV%jFS9l!ta0!u9,!tg,f0O2!{+$!%w1%f<!%=q65wQ6sO2!$d1/=O3S9mQ1VQ6tQ6uO2S9n!t=,!$d0%=!$d07!sa$o!xY0!v\/!$d0%=f>O5Q!$ci=!$#?&4O3Q!ul$Q!ug/BfA!sI%!sm+!ub4>!$gT66vQ7sO2S9p!$5t/?O3S9qQ1VQ7tQ7!ue$r!t;,!$5r%=!$5r7!sa$s!$fo/!ue/!$5r%=f@O5Q7!ue@?!ue=DfC!t&$!sm,!ue4@!$8o67vQ8!uD$!$iW,@Q1AO3S9u!s6,CO3S9vQ!#5@-!v~$!#5?'!ug+A!sc&w!$8[/!ug/FfE!ug%B!~~%!$%b&!~~1FO2O7S9!|K2S9y!v11!$8[1AO2S9z!|K%!t@'bfGfFQ!#=O:18Q1!$-@$S9{!$8f;!&CN$O1S9|Q4o!wS'S9}!%Bp49~Q!$8L5:0O3S:1!#>G':!#JA2:2!#>GD:0!#>G&:3!#>G':3!#>G6:3!#>G:!s@'!#>G5:3!#>G?!tC+!#>GO:!'GW,Q:!#=q2:5!#>G8:3Q:5!#>G3:6!#>G-:6O3S:7Q4}Q:7Q:2O2S:!#Nl$!#>G&:8!#>G$GQ51Q:8!#>G3G!sH%!$1A?!yS$!$1A9G!$1A1G!$1AB:9!$8L,B!yk'::!zp3HfG!zp<9{Q!%tN6!zJ7:;!$'N$:<!w[3=O3S:>!zM,>!sG3?!zMF=!zM+@!zM,@!zM8@!zM<@!zM=@!zMA@!zMX!#]+,Q:A!yw3B!zM:@Q:B!zM5C!zM0CO3S:D!zM$DQ:?O2S:E!zM1E!zM%H!zM$E!zM4H!sH%!zM@!y0$!zM:H!zM2H!zMDF!$8h0!{R3!{9$1!$8h&:G!#6QH!z_29}!zC&H!z\3IO3S:J!zC,J!wr3K!zCFI!zC+L!zC,L!zC8L!zC<L!zC=L!zCAL!zCXM!zC/M!ym3N!zC:LQ:N!zC5O!zC0OO3S:P!zC$PQ:KO2S:Q!zC1Q!#5j-Q!#5j6Q!zC@:9O3eQ!x{Z1=!x{&R!x{3SO3S:T!x{,T!vR3U!x{FS!x{+V!x{,V!x{8V!x{<V!x{=V!x{AV!x{XW!x{/W!xM3X!x{:VQ:X!x{5Y!x{0YO3S:Z!x{$ZQ:UO2S:[!x{1[!x{/[!x{7[!x{E!#Rt7!#:sTYQ!#:F4\O3S:]!y+,]!sG3^!y+F\!y++_!y+,_!y+8_!y+<_!y+=_!y+A_!y+X`!y+/`!xV3a!y+:_Q:a!y+5b!y+0bO3S:c!y+$cQ:^O2S:d!y+1d!#:F-d!#:F6d!y+A!#9N$!#3&NYQ!#8n4eO3S:f!xk,f!vB3g!xkFe!xk+h!xk,h!xk8h!xk<h!xk=h!xkAh!xkXi!xk/i!x=3j!xk:hQ:j!xk5k!xk0kO3S:l!xk$lQ:gO2S:m!xk1m!~q/m!~q7m!#8nqYQ!#8]4nO3S:o!xj,o!vA3p!xjFn!xj+q!xj,q!xj8q!xj<q!xj=q!xjAq!xjXr!xj/r!x<3s!xj:qQ:s!xj5t!xj0tO3S:u!xj$uQ:pO2S:v!xj1v!xj/v!xj7v!#8]X!#dg@!$W8&=fA!#Uj$!s7'!#Uj0EO2O7S:w!#e-+B!$8h9A!#WY$:x!$8h+!#V82!$8h'!#V-P!#U{19~Q!$8C5:yO3S:z!z|,z!sG3{!z|Fy!z|+|!z|,|!z|8|!z|<|!z|=|!z|A|!z|X}!z|/}!zN3~!z|:|Q:~!z|4;0!z|/;0O3S;1Q4}Q;1Q:{O2S;2!z|0;2!z|-;2!z|6!sH$!z|Af0Q!#T=_:;!$+H$;!$7z2;4O3S;5!y&+;5!sG36!y&E;4!y&';7!y&+;7!y&7;7!y&;!s@'!y&6;7!y&@!tC+!y&P;!'tu,Q;8!xT39!y&9;7Q;9!y&5:!y&0:O3S;;!y&$;Q;6O2S;<!y&1<!#@Y,;<!#@Y5!sH$!#@Yo!#RZ0!x|%!#Z82;>O3S;?!x|,?!vS3@!x|F>!x|+A!x|,A!x|8A!x|<A!x|=A!x|AA!x|X!#YY,Q;B!xN3C!x|:AQ;C!x|5D!x|0DO3S;E!x|$EQ;@O2S;F!x|1F!#3$-F!#3$6F!#RZ~!x{&G!x{3HO3S;I!x{,I!vR3J!x{FH!x{+K!x{,K!x{8K!x{<K!x{=K!x{AK!x{XL!x{/L!xM3M!x{:KQ;M!x{5N!x{0NO3S;O!x{$OQ;JO2S;P!x{1P!x{/P!x{7P!#RZ~!#RZ1!#9#4QO3S;R!y+,R!sG3S!y+FQ!y++T!y+,T!y+8T!y+<T!y+=T!y+AT!y+X!$j+,Q;U!xV3V!y+:TQ;V!y+5W!y+0WO3S;X!y+$XQ;SO2S;Y!y+1Y!#9#-Y!#9#6Y!#RZt!#8n4ZO3S;!&M^+;!&M^2;!&M^E;!&M^';!&M^+;!&M^7;!&M^;;!&M^<;!&M^@;!&M^W;!&M^-;!&M^2;!&M^9;]Q;!&M^4;!&M^/;`O3S;a!xk$aQ;\O2S;!&M^0;b!~q/b!~q7b!#RZs!#8]4cO3S;!&M]+;!&M]2;!&M]E;!&M]';!&M]+;!&M]7;!&M];;!&M]<;!&M]@;!&M]W;!&M]-;!&M]2;!&M]9;fQ;!&M]4;!&M]/;iO3S;j!xj$jQ;eO2S;!&M]0;k!xj/k!xj7k!#RZ{C!#RZ&!#R;?!$7;'1!$7[A!sFu3f8!%>^<7!$8017Q!$80,7!$80,!sG'8!sW+4g!s9+!sM%!v7,<!'#N%8!#Ui$<f;!#Ui5<!$8U19!t$%!#UL$3[!xl$!#UL%f0f<O!$8U2?!&}P$!$3n'!$8U83[!&I'$!'$4/!%d++!s;$9mQ9n!u6/!$4r$!sa$!$4r%8!s`&!$7^+!$8l>3[!$8l+;!$4H0f1Q3[!$56A!}%,!u0'!%qtP18Q3!$IK$S;m!$/?56yQ4o!t4$?O2S;nQ3!#:A00Q!&}T5;oO3S;p!#51+p!~`3q!#51Eo!#51'r!#51+r!#517r!#51;r!#51<r!#51@r!#51W!#`G,Q;s!#4[2t!#519rQ;t!#514u!#51/uO3S;vQ4}Q;vQ;qO2S;w!#510w!#51$CQ51Q;w!#513C!sH%!#51<!%p^%!%\vP;m!$,~7!y@6S;x!&n4$;y!s?3zO3S;!&QB+;!&QB2;!&QBE;!&QB';!&QB+;!&QB7;!&QB;;!&QB<;!&QB@;!&QBW;!&QB-;!&QB2<!&QB9;}Q<!&QB4<!&QB/<1O3S<2Q4}Q<2Q;|O2S<!&QB0<!&QB%DQ51Q<!&QB4D!sH%!yF>!%]KP!y@2;n!x|%<!#3D2<5O3S<6!x|+<!&=601S<7!x|E<5!x|'<8!x|+<8!x|7<8!x|;!s@'!x|6<8!x|@!tC+!x|P<!#^c,Q<9!xN3:!x|9<8Q<:!x|5;!x|0;O3S<<!x|$<Q<7O2S<=!x|1=!#3D,<=!#3D5!sH$!#3D@e!x{[3[!x{&>!x{3?O3S<@!x{,@!vR3A!x{F?!x{+B!x{,B!x{8B!x{<B!x{=B!x{AB!x{X!'a4-<C!xM3D!x{:BQ<D!x{5E!x{0EO3S<F!x{$FQ<AO2S<G!x{1G!x{/G!x{7G!x{E!%oLe;mQ5YQ!#9#3<HO3S<!#_1+<!#_12<!#_1E<!#_1'<!#_1+<!#_17<!#_1;<!#_1<<!#_1@<!#_1W<!#_1-<!#_12<!#_19<KQ<!#_14<!#_1/<NO3S<O!y+$OQ<JO2S<!#_10<P!#9#-P!#9#6P!#9#rYQ!#8n4QO3S<!#^p+<!#^p2<!#^pE<!#^p'<!#^p+<!#^p7<!#^p;<!#^p<<!#^p@<!#^pW<!#^p-<!#^p2<!#^p9<TQ<!#^p4<!#^p/<WO3S<X!xk$XQ<SO2S<!#^p0<Y!~q/Y!~q7Y!#8nqYQ!#8]4ZO3S<!#^o+<!#^o2<!#^oE<!#^o'<!#^o+<!#^o7<!#^o;<!#^o<<!#^o@<!#^oW<!#^o-<!#^o2<!#^o9<]Q<!#^o4<!#^o/<`O3S<a!xj$aQ<\O2S<!#^o0<b!xj/b!xj7b!#8]X!%oLE!vc&3[!$^u'!%o2-!$bd39oQ9pO2!$_}/=O3S<c!sD$qQ9rO2S<d!t40f?!t-/!$_}-!sa$e!$bd/;!$_70!#TT$!$_}@3!$uo&!%?JT!#TD77z!#Mw6Q!&x531S<fO3S<g!|?,g!sG3h!|?Ff!|?+i!|?,i!|?8i!|?<i!|?=i!|?Ai!|?X!$;F,Q<j!{i3k!|?:iQ<k!|?5l!|?0lO3S<m!|?$mQ<hO2S<n!|?1n!|?%E!|?$n!|?4E!sH%!|?=!%??W!#Mw2x!&il$<o!#6C2pO3S<q!y&,q!vY3r!y&Fp!y&+s!y&,s!y&8s!y&<s!y&=s!y&As!y&X!#Yw,Q<t!xT3u!y&:sQ<u!y&5v!y&0vO3S<w!y&$wQ<rO2S<x!y&1x!y&%F!y&$x!y&4F!sH%!y&>!%,>P!#Su4!x|%!#Gr3zO3S<!#Ys+<!#Ys2<!#YsE<!#Ys'<!#Ys+<!#Ys7<!#Ys;<!#Ys<<!#Ys@<!#YsW<!#Ys-<!#Ys2=!#Ys9<}Q=!#Ys4=!#Ys/=1O3S=2Q4}Q=2Q<|O2S=!#Ys0=3!#3$,=!#Ys4E!sH%!#3$@e!x{[3[!x{%=!#H&2=5O3S=!#Yr+=!#Yr2=!#YrE=!#Yr'=!#Yr+=!#Yr7=!#Yr;=!#Yr<=!#Yr@=!#YrW=!#Yr-=!#Yr2=!#Yr9=8Q=!#Yr4=!#Yr/=;O3S=<!x{$<Q=7O2S=!#Yr0==!x{/=!x{7=!x{E!%??e!#HD%!#9#2=>O3S=!$9}+=!$9}2=!$9}E=!$9}'=!$9}+=!$9}7=!$9};=!$9}<=!$9}@=!$9}W=!$9}-=!$9}2=!$9}9=AQ=!$9}4=!$9}/=DO3S=E!y+$EQ=@O2S=!$9}0=F!#9#,=!$9}4F!sH%!#9#oYQ!#8n3=GO3S=H!xk,H!vB3I!xkFG!xk+J!xk,J!xk8J!xk<J!xk=J!xkAJ!xkX!%Jl,Q=K!x=3L!xk:JQ=L!xk5M!xk0MO3S=N!xk$NQ=IO2S=O!xk1O!~q/O!~q7O!#8nqYQ!#8]4PO3S=!%|w+=!%|w2=!%|wE=!%|w'=!%|w+=!%|w7=!%|w;=!%|w<=!%|w@=!%|wW=!%|w-=!%|w2=!%|w9=SQ=!%|w4=!%|w/=VO3S=W!xj$WQ=RO2S=!%|w0=!%|w-=!%|w6=!%|wY!%??E=Q3[!%??7!%4r39sQ9tO2S=Y!%23/?O3S=Z!sG$uQ9vO2S=[!t20fA!t1/!%21-!sa$\!%4r/!#Ss-!%21$3[fBO5Q9x!#Ss>!yA$!$ZUT!#Ss79|!#Ss7!&s^31S=]O3S=^!|=,^!sG3_!|=F]!|=+`!|=,`!|=8`!|=<`!|==`!|=A`!|=X!$n$,Q=a!{g3b!|=:`Q=b!|=5c!|=0cO3S=d!|=$dQ=_O2S=e!|=1e!|=%G!|=$e!|=4G!sH%!$79@!$ZoS!#Ss46zO4S=!$n<2=gO3S=h!y&,h!sG3i!y&Fg!y&+j!y&,j!y&8j!y&<j!y&=j!y&Aj!y&X!#YY,Q=k!xT3l!y&:jQ=l!y&5m!y&0mO3S=n!y&$nQ=iO2S=o!y&1o!y&%H!y&$o!y&4H!sH%!y&>!$HnP!#Ss4!x|%!$4g00S=qO3S=r!x|,r!vS3s!x|Fq!x|+t!x|,t!x|8t!x|<t!x|=t!x|At!x|X!#YS,Q=u!xN3v!x|:tQ=v!x|5w!x|0wO3S=x!x|$xQ=sO2S=y!x|1y!#3$-y!#3$6y!#3$Ce!x{[3[!x{&z!x{3{O3S=!',]+=!',]2=!',]E=!',]'=!',]+=!',]7=!',];=!',]<=!',]@=!',]W>!',]->0!xM2>!',]9=~Q>!',]4>!',]/>2O3S>3Q4}Q>3Q=}O2S>!',]0>4!x{->!',]4G!sH%!x{B!$Zoe!#HB%!#9#2>5O3S>!#Yy+>!#Yy2>!#YyE>!#Yy'>!#Yy+>!#Yy7>!#Yy;>!#Yy<>!#Yy@>!#YyW>!#Yy->!#Yy2>!#Yy9>8Q>!#Yy4>!#Yy/>;O3S><!y+$<Q>7O2S>!#Yy0>=!#9#,>!#Yy4H!sH%!#9#oYQ!#8n3>>O3S>!#Y`+>!#Y`2>!#Y`E>!#Y`'>!#Y`+>!#Y`7>!#Y`;>!#Y`<>!#Y`@>!#Y`W>!#Y`->!#Y`2>!#Y`9>AQ>!#Y`4>!#Y`/>DO3S>E!xk$EQ>@O2S>!#Y`0>!$l_->!$l_6>F!#8nqYQ!#8]3>GO3S>!#Y_+>!#Y_2>!#Y_E>!#Y_'>!#Y_+>!#Y_7>!#Y_;>!#Y_<>!#Y_@>!#Y_W>!#Y_->!#Y_2>!#Y_9>JQ>!#Y_4>!#Y_/>MO3S>N!xj$NQ>IO2S>!#Y_0>O!xj/O!xj7O!#8]X!$ZoE?Q3[!$Zo7!$Y939wQ:xO2S>P!#Ss+BQ1AO3S>Q!s6,CO3S>R!t40fC!t3/!#Su'C!sc&S!%_$/!#Su-HfG!#Su$D!$YQ$!%Oz&!$YQ0HO2O7S>T!%_$1>U!#T?0!%_$1!{I$!#;q0IfH!|@?!%^r:E!z&'!#TR6!%^a5>VO3S>!'`'+>!'`'2>!'`'E>!'`''>!'`'+>!'`'7>!'`';>!'`'<>!'`'@>!'`'W>!'`'->!'`'2>[!|t:YQ>!'`'4>!'`'/>\O3S>]!|t$]Q>XO2S>!'`'0>!'`'%I!|t$!'`'4I!sH%!|t=!y7'!%W:9I!%W:1I!%W:B>_!{r%D!+};%!vh$S>`!zT3JfI!zT?!#UY17|O4S>!'/\2>bO3S>!&Vz+>!&Vz2>!&VzE>!&Vz'>!&Vz+>!&Vz7>!&Vz;>!&Vz<>!&Vz@>!&VzW>!&Vz->!&Vz2>!&Vz9>eQ>!&Vz4>!&Vz/>hO3S>i!z1$iQ>dO2S>!&Vz0>!&Vz%J!z1$!&Vz4J!sH%!z1@!xl$!z1:J!z12J!z1Dk!z1$!%^E'!{63!zu$1!%^E&>l!#5qK!#Vx1!zC%!+;_00S>nO3S>!%Fi+>!%Fi2>!%FiE>!%Fi'>!%Fi+>!%Fi7>!%Fi;>!%Fi<>!%Fi@>!%FiW>!%Fi->!%Fi2>!%Fi9>qQ>!%Fi4>!%Fi/>tO3S>u!zC$uQ>pO2S>!%Fi0>v!#5N-v!#5N6!%Fi@>_O3eQ!x{Z3[!x{&w!x{3xO3S>y!x{,y!vR3z!x{Fx!x{+{!x{,{!x{8{!x{<{!x{={!x{A{!x{X!&Ug,Q>|!xM3}!x{:{Q>}!x{5~!x{0~O3S?0Q4}Q?0Q>zO2S?1!x{0?1!x{-?1!x{6!sH$!x{B!#E,7!#:WTYQ!#:F3?2O3S?!&V/+?!%322?!&V/E?!&V/'?!&V/+?!&V/7?!&V/;?!&V/<?!&V/@?!&V/W?!&V/-?!&V/2?!&V/9?5Q?!&V/4?!&V//?8O3S?9!y+$9Q?4O2S?!&V/0?:!#:F,?!&V/4J!sH%!y+>!#9N$!#3&NYQ!#8n3?;O3S?<!xk,!%dS2?=!xkF;!xk+>!xk,>!xk8>!xk<>!xk=>!xkA>!xkX!'0v,Q??!x=3@!xk:>Q?@!xk5A!xk0AO3S?B!xk$BQ?!v6$C!xk1C!~q/C!~q7C!#8nqYQ!#8]3?DO3S?!'`f+?!'`f2?!'`fE?!'`f'?!'`f+?!'`f7?!'`f;?!'`f<?!'`f@?!'`fW?!'`f-?!'`f2?!'`f9?GQ?!'`f4?!'`f/?JO3S?K!xj$KQ?FO2S?!'`f0?L!xj/L!xj7L!#8]X!#Vx@!%|m%3[fC!#U/$!%|~&!#U/0GO2O7S?M!#W?+D!%^E9C!#Vv$?N!%^E+!#UU2!yo$!&8b8HfGQ1C!#Vf&>TO!&8b4D!%4Q~!%4QS:!u}5VQ5v!v'&9!%3h'VQ1fQ3]!u`,>!&D=%:O5Q4iO3f0Q6r!$-l/!vR'f0f>O!%3K2A!&C8$!$\U'!%3K-S?O!w7,1?f=O!%3N2!'?Q+3S?PQ1VQ<cQ<dO2S?Q!t22!sg%!$]b%!,xW&?!sf/R!&EE>?!%3W+?S!t%,!&?$%?!&?$B!#74-!&?,>!tI'?!&?2@!$`o3<eQ=YO2S?T!$3}/=O3S?UQ1VQ=ZQ=[O2S?V!t@,!&?0%?!$3}7!sa$W!$`r/!uo/!&?0%?!$3}A1!&iS&!uj9Ff!+YY$!sm,!ue4B!$6d6=\Q>PO2S?X!#ao/?O3S?YQ1VQ>QQ>RO2S?Z!t;,!#am$1?!#am-2p!zi0!uX/!#a`$1?!}x+!uX=?!~gB?!sm/!~g8!#dI3>SQ?NO2S?[Q1VQ2!%kG$0fD!#4D%\Q!#5P-fEQ1?fCO5Q?M!uM%}!#d//!uM/JfI!uM%F!#5~$!#Ud&!#5~0J!#5~$]!#d/1?^!uo1!#d/1EO2S?!&MV%!t@'bfKfJQ!#=R:18!#gV$O2S?`!#d=;!#<^%1S?aQ4o!w9'S?b!+-W4?c!#dN6?dO3S?e!#>J+e!sG3f!#>JEd!#>J'g!#>J+g!#>J7g!#>J;g!#>J<g!#>J@g!#>JW!%Io,Q?h!#=t2i!#>J9gQ?i!#>J4j!#>J/jO3S?kQ4}Q?kQ?fO2S?lQ!#>J/l!#>J$KQ51Q?l!#>J3K!sH%!#]C?!yS$!#]C9K!#]C1K!#]CB?m!#dN,F!yk+n!zp3LfK!zp<?`!%=17!zJ8o!#WP$?!%C02?qO3S?!$5G+?!$5G2?!$5GE?!$5G'?!$5G+?!$5G7?!$5G;?!$5G<?!$5G@?!$5GW?!$5G-?!$5G2?!$5G9?tQ?!$5G4?!$5G/?wO3S?x!zM$xQ?sO2S?!$5G0?!$5G%L!zM$!$5G4L!sH%!zM@!y0$!zM:L!zM2L!zMDz!#dj0!{R3!{9$1!#dj&?{!#6QH!z_2?b!zC&|!z\3}O3S?!'dC+?!'dC2@!'dCE?!'dC'@!'dC+@!'dC7@!'dC;@!'dC<@1!zC@@!'dCW@2!zC-@!xV2S@!'dC9@1Q@!'dC4@4!zC/@4O3S@5Q4}Q@5Q@0O2S@!'dC0@6!#5j,@!'dC4K!sH%!zC=?mO3eQ!x{Z1?!x{%@!+$p2@8O3S@!+<8+@!+<82@!+<8E@!+<8'@!+<8+@!+<87@!+<8;@!+<8<@!+<8@@!+<8W@!+<8-@!+<82@!+<89@;Q@!+<84@!+<8/@>O3S@?!x{$?Q@:O2S@!+<80@@!x{/@!x{7@!x{E!#Rw7!#:sTYQ!#:F3@AO3S@B!y+,B!sG3C!y+FA!y++D!y+,D!y+8D!y+<D!y+=D!y+AD!y+X!,x;-@E!xV3F!y+:DQ@F!y+5G!y+0GO3S@H!y+$HQ@CO2S@I!y+1I!#:F,@I!#:F5!sH$!y+>!#9N$!#3&NYQ!#8n3@JO3S@K!xk,K!vB3L!xkFJ!xk+M!xk,M!xk8M!xk<M!xk=M!xkAM!xkX!&U[,Q@N!x=3O!xk:MQ@O!xk5P!xk0PO3S@Q!xk$QQ@LO2S@R!xk1R!~q/R!~q7R!#8nqYQ!#8]4SO3S@!&Uh+@!&Uh2@!&UhE@!&Uh'@!&Uh+@!&Uh7@!&Uh;@!&Uh<@!&Uh@@!&UhW@!&Uh-@!&Uh2@!&Uh9@VQ@!&Uh4@!&Uh/@YO3S@Z!xj$ZQ@UO2S@!&Uh0@[!xj/[!xj7[!#8]X!#dj@!$':&?fE!#Uj$!s7'!#Uj0IO2O7S@\!#dj+F!#ak331!#d]+!#V'2!#d]'!#UyP!#Un1?c!&C|6@]O3S@!$h3+@!$h32@!$h3E@!$h3'@!$h3+@!$h37@!$h3;@!$h3<@!$h3@@!$h3W@!$h3-@!$h32@!$h39@`Q@!$h34@!$h3/@cO3S@d!zo$dQ@_O2S@!$h30@e!zo/e!zo7e!zoDf0Q!#T0_?o!&8%$@!$V22@gO3S@!$h3+@!$h32@!$h3E@!$h3'@!$h3+@!$h37@!$h3;@!$h3<@!$h3@@!$h3W@!$h3-@!$h32@!$h39@jQ@!$h34@!$h3/@mO3S@n!y&$nQ@iO2S@!$h30@o!#@L-o!#@L6o!#@Lr!#RM0!x|%!#FJ3qO3S@!#Yj+@!#Yj2@!#YjE@!#Yj'@!#Yj+@!#Yj7@!#Yj;@!#Yj<@!#Yj@@!#YjW@!#Yj-@!#Yj2@!#Yj9@tQ@!#Yj4@!#Yj/@wO3S@x!x|$xQ@sO2S@!#Yj0@y!#3$-y!#3$6y!#RM~!x{&!$VT2@{O3S@!$h3+@!$h32@!$h3E@!$h3'@!$h3+@!$h37@!$h3;@!$h3<@!$h3@@!$h3WA!$h3-A0!xM2A!$h39@~QA!$h34A!$h3/A2O3SA3Q4}QA3Q@}O2SA!$h30A4!x{-A!$h34K!sH%!#RM~!#RM-!#9#3A5O3SA!$h3+A!$h32A!$h3EA!$h3'A!$h3+A!$h37A!$h3;A!$h3<A!$h3@A!$h3WA!$h3-A!$h32A!$h39A8QA!$h34A!$h3/A;O3SA<!y+$<QA7O2SA!$h30A=!#9#,A!$h34L!sH%!#RMq!#8n3A>O3SA!$h3+A!$h32A!$h3EA!$h3'A!$h3+A!$h37A!$h3;A!$h3<A!$h3@A!$h3WA!$h3-A!$h32A!$h39AAQA!$h34A!$h3/ADO3SAE!xk$EQA@O2SA!$h30AF!~q/F!~q7F!#RMt!#8]2AGO3SA!$h3+A!$h32A!$h3EA!$h3'A!$h3+A!$h37A!$h3;A!$h3<A!$h3@A!$h3WA!$h3-A!$h32A!$h39AJQA!$h34A!$h3/AMO3SAN!xj$NQAIO2SA!$h30AO!xj/O!xj7O!#RM{C!#RM&!#R-?!$6Q~!$6QC<f0f:!$9P5;Q1IO!&@L'IQ!$5</I!$5</?PQ!$4w5I!$4w-!$4e@I!$4e+AP!so,!$4e%I!$4eB!$>i,!$4eGI!$4eN!$4Z$?UQ!$4B5I!$4B-!$451!u?/!$45%I!$45B!'pe&!$45@I!$45N!$4&$?YQ!$3j5I!$3j=!u5/!$3j%I!$3jB!'sV&!$3j@I!$3jN!$3_'!$3R5I!$3R=!u5/!$3R%IfFO5Q!$333AQ!u81!$33'!$3%T!'v3$SAR!$3%5!$2r%!vA%SASQ1I!#8m2T!$2r6AUO3SAV!#9'+V!sG3W!#9'EU!#9''X!#9'+X!#9'7X!#9';X!#9'<X!#9'@X!#9'WY!#9'-Y!#8U2Z!#9'9XQAZ!#9'4[!#9'/[O3SA\Q4}QA\QAWO2SA]!#9'0]!#9'-]!#9'6]!#\atAR!$1k7!yC8^!#|Q$A_!vT3`O3SA!+xV+A!$\X2A!+xVEA!+xV'A!+xV+A!+xV7A!+xV;A!+xV<A!+xV@A!+xVWA!+xV-A!+xV2A!+xV9AcQA!+xV4A!+xV/AfO3SAg!yF$gQAbO2SA!+xV0Ah!#J|-h!#J|6h!#J|n!y@2AS!x|&i!y=3jO3SAk!x|,k!vS3l!x|Fj!x|+m!x|,m!x|8m!x|<m!x|=m!x|Am!x|X!+xJ,QAn!xN3o!x|:mQAo!x|5p!x|0pO3SAq!x|$qQAlO2SAr!x|1r!#3D-r!#3D6r!#K5m!#3=2I!x{&s!x{3tO3SAu!x{,u!vR3v!x{Ft!x{+w!x{,w!x{8w!x{<w!x{=w!x{Aw!x{Xx!x{/x!xM3y!x{:wQAy!x{5z!x{0zO3SA{!x{${QAvO2SA|!x{1|!x{/|!x{7|!#\}~!#\}'ARQ5YQ!#9#4}O3SA!$<O+A!$<O2B!$<OEA!$<O'B!$<O+B!$<O7B!$<O;B!$<O<B1!y+@B!$<OWB2!y+-B!w?2SB!$<O9B1QB!$<O4B!$<O/B4O3SB5Q4}QB5QB0O2SB!$<O0B6!#9#,B!$<O4L!sH%!#9#oYQ!#8n3B7O3SB!-&u+B!-&u2B!-&uEB!-&u'B!-&u+B!-&u7B!-&u;B!-&u<B!-&u@B!-&uWB!-&u-B!-&u2B!-&u9B:QB!-&u4B!-&u/B=O3SB>!xk$>QB9O2SB!-&u0B?!~q-B!-&u4K!sH%!#8nnYQ!#8]3B@O3SBA!xj,A!vA3B!xjF@!xj+C!xj,C!xj8C!xj<C!xj=C!xjAC!xjX!/7_-BD!x<3E!xj:CQBE!xj5F!xj0FO3SBG!xj$GQBBO2SBH!xj1H!xj/H!xj7HO!$0L}I!#\}D!$0,/!#R}2!$0,Y!#Rr1AT!$0,6BIO3SB!'l]+B!'l]2B!'l]EB!'l]'B!'l]+B!'l]7B!'l];B!'l]<B!'l]@B!'l]WB!'l]-B!'l]2B!'l]9BLQB!'l]4B!'l]/BOO3SBP!zP$PQBKO2SB!'l]0BQ!zP/Q!zP7Q!#RJ~!y#%^!#|2$B!&Zo2BSO3SB!$=z+B!$=z2B!$=zEB!$=z'B!$=z+B!$=z7B!$=z;B!$=z<B!$=z@B!$=zWB!$=z-B!$=z2B!$=z9BVQB!$=z4B!$=z/BYO3SBZ!y&$ZQBUO2SB!$=z0B[!#@,-[!#@,6[!#R-~S!x|&\!v23]O3SB!$</+B!$</2B!$</EB!$</'B!$</+B!$</7B!$</;B!$</<B!$</@B!$</WB!$</-B!$</2B!$</9B`QB!$</4B!$<//BcO3SBd!x|$dQB_O2SB!$</0B!$</-B!$</6Be!#R-~!x{&!$&#00SBgO3SB!$<$+B!$<$2B!$<$EB!$<$'B!$<$+B!$<$7B!$<$;B!$<$<B!$<$@B!$<$WB!$<$-B!$<$2B!$<$9BjQB!$<$4B!$<$/BmO3SBn!x{$nQBiO2SB!$<$0Bo!x{/o!x{7o!#R-~!#R-1!#9#4pO3SB!&X0+B!&X02B!&X0EB!&X0'B!&X0+B!&X07B!&X0;B!&X0<B!&X0@B!&X0WB!&X0-B!&X02B!&X09BsQB!&X04B!&X0/BvO3SBw!y+$wQBrO2SB!&X00Bx!#9#-x!#9#6x!#R-t!#8n4yO3SB!'ju+B!'ju2B!'juEB!'ju'B!'ju+B!'ju7B!'ju;B!'ju<B!'ju@B!'juWB!'ju-B!'ju2B!'ju9B|QB!'ju4C!'ju/C0O3SC1Q4}QC1QB{O2SC2!xk0C2!~q-C2!~q6!sH$!#R-p!#8]3C3O3SC4!xj+C!#J}2C5!xjEC3!xj'C6!xj+C6!xj7C6!xj;!s@'!xj6C6!xj@!tC+!xjPC!%LS,QC7!x<38!xj9C6QC8!xj59!xj09O3SC:!xj$:QC5O2SC;!xj1;!xj/;!xj7;O!$0,}I!$0,~!$0,v!sT+!+_~~!+_~3i2?3Hc!/UE$?i2@3Hbd!s3$@!tv%i2A2n!/MR$A!s+$<!$%U$i2B1h!s1$Bi2C1w!s1$Co").
Qed.

(** [:386]'s [rb != (size_t)w * 4] can never send control to [done]. *)
Corollary front_rowbytes_guard_dead : forall w h bd ct nt,
  ihdr_ct_bd_ok ct bd = true ->
  pi_rowbytes (png_read_transform_info w h bd ct nt) = 4 * w.
Proof.
  intros. rewrite p3_post_is_rgba8 by assumption. cbn [pi_rowbytes].
  apply png_rowbytes_32.
Qed.

(** And the two the harness reads back at [:395]. *)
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

(** [png_harness.c:376], verbatim: [!w || !h || h > 100000000u / w].  All
    three operands are [png_uint_32] and [w != 0] on the third, so the
    division is the target's [divuw] and matches [Z.div] exactly. *)
Definition front_area_ok (w h : Z) : bool :=
  negb (w =? 0) && negb (h =? 0) && negb (100000000 / w <? h).

Definition front_shape (d : list Z) : option Shape :=
  (* [:361] [size < kHdr || png_sig_cmp(data, 0, kHdr)] *)
  if Z.of_nat (length d) <? kHdr then None
  else if negb (png_read_sig_ok d) then None
  else match rd_ihdr d with
       | None => None
       | Some (w, h, bd, ct, comp, filt, il) =>
           (* [png.c:2666] [png_error "Invalid IHDR data"] *)
           if negb (png_check_IHDR_ok w h bd ct il comp filt) then None
           (* [:376] *)
           else if negb (front_area_ok w h) then None
           (* [:383] [png_read_update_info] -> [p3_post_is_rgba8] *)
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

(** The buffer the C then allocates at [:387]:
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

Example post_pin_gray1 :            (* g1_ct0_bd01_*: 9x9 G1              *)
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
    C.  [a working folder] drives
    [/harness/reference_binary] under qemu GDB-RSP with only P3 live,
    breakpointing every guard in [roundtrip_decode_encode] by ADDRESS
    (the harness translation unit carries no DWARF; libpng does) and
    reading [info_ptr] / [png_ptr] through the DWARF offsets, over 672
    inputs: 243 from the real corpus ([a working folder]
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
        [(8, 6, 4, 32)] with [rowbytes = 4 * width].  [:386]'s guard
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
    [rti_filler]'s RGB arm and dropping [:376]'s [!w] guard are all
    rejected by [coqc] — the proofs in this section, not the differential
    run, are what catch them.  Dropping libpng's [PNG_USER_WIDTH_MAX] /
    [PNG_USER_HEIGHT_MAX] compiles and mismatches nothing, and correctly
    so: it only widens the over-approximation, from 117 records to 125. *)

(** * §7  The instance *)

Definition PngCodec : Codec := mkCodec enc_raw dec_raw front_raw.

(** * §8  [codec_wf]

    Both halves.  [codec_ed_id] — the round-trip identity — is NOT proved
    here; it is the research core and belongs to another worker. *)

(** The encoder emits at least the 8-byte signature and a 25-byte IHDR
    chunk, so [assert_roundtrip]'s [enc.len <= kHdr] arm ([:315]) is dead.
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
    waiting for is a [codec_wf] witness, which is now supplied.  What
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

(** * §9  Geometry facts the round-trip lane will need

    Stated here because they are the ones that cross a lane boundary: they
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
    differential testing against [/harness/reference_binary], not by
    [vm_compute] — see [a working folder].) *)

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
