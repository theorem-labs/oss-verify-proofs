(* SPDX-License-Identifier: MIT *)
(** ff_get_buffer(avctx, frame, 0) for the Y216 case, top-down: STATEMENTS of the contracts of its callees (named
    premises in [ZERO12VCodec... FfGetBufferPremises.v]) and of the target obligation [FF_GET_BUFFER_OBLIGATION4].

    The function as compiled (0x97698, 232 instructions, read 2026-11-17):
      assert codec is a decoder (avctx->codec (+16) byte +59 bit 0) | hwaccel (+536) | codec_type (+12) = 0 |
      (unsigned) width (+112) <= INT_MAX - 8 | av_image_check_size2(FFALIGN(w, 8), h (+116), max_pixels (+792), -1, 0,
      avctx) >= 0 | pix_fmt (+136) >= 0 | if frame->width/height (+104/+108) <= 0: set from avctx (coded +120/+124,
      lowres +720) | frame->data[0..3] (+0..+32) all NULL | ff_decode_frame_props(avctx, frame) | sw_pix_fmt (+140) :=
      pix_fmt | avctx->get_buffer2 (+408)(avctx, frame, 0) (= fuzz_get_buffer2) | validate_avframe_allocation inlined:
      av_pix_fmt_count_planes(frame->format (+116)), av_pix_fmt_desc_get, data[i] != NULL (assert) for i < planes,
      data[i] := NULL for planes <= i < 8 | ff_attach_decode_data inlined: av_refstruct_unref(&frame->private_ref
      (+376)), av_refstruct_alloc_ext_c(40, 0, NULL, decode_data_free), private_ref := it | frame->width/height :=
      avctx's when they were set above and the decoder lacks FF_CODEC_CAP_EXPORTS_CROPPING (codec +56 bit 4).
      Failure exits (EINVAL: size check, pix_fmt < 0, data[] set; or a callee's negative code): av_log(avctx, 16, ..)
      then av_frame_unref(frame).
    Image reads not pinned by the old statements (descriptor, decoder struct, GOT words, .rodata tables) are pinned by
    one invariant, [Lang/ImgRo.IMG_RO FFGB_RO]; every contract below takes it in its precondition and returns it
    (it is preserved by any step that does not write those ranges: [ImgRo.img_ro_hsame], [img_ro_hframe_mr]).
    Callee-written cells come with [ncells] (not allocator-owned), as in [Gb2SpecN]. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YO0d YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz3.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2SpecN.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.

Definition RO (h : hstate) : Prop := IMG_RO FFGB_RO h.

(* ---------- av_image_check_size2(w, h, max_pixels, AV_PIX_FMT_NONE, 0, log_ctx), the positive case ----------
   With pix_fmt = -1 the stride is 8 w + 1024 (av_image_get_linesize fails); the checks are w, h > 0 (as int),
   stride < INT_MAX, stride * (h + 128) < INT_MAX (unsigned 64-bit), w * h <= max_pixels.  Returns 0, writes
   nothing outside its stack. *)
Variable CSstk : Z.
Definition size2_ok (w ht maxp : Z) : Prop :=
  1 <= w < 2 ^ 31 /\ 1 <= ht < 2 ^ 31 /\ (8 * w + 1024) * (ht + 128) < 2 ^ 31 - 1 /\ w * ht <= maxp < 2 ^ 63 - 1.
Definition S_check_size2_pos : scontract (Z * Z * Z * Z) :=
  SC CSstk (fun a => let '(w, ht, maxp, lc) := a in [w; ht; maxp; 2 ^ 64 - 1; 0; lc]) (fun _ _ _ => False)
     (fun h a => let '(w, ht, maxp, _) := a in size2_ok w ht maxp /\ RO h)
     (fun h _ h' r => r = 0 /\ hsame (fun _ => False) h h')
     s_noexit.
(* the refusal case (the EINVAL exit): any negative code; av_log through the context's class (imgutils_class).
   max_pixels = INT64_MAX switches the pixel-count test off, so [~ size2_ok] is the refusal condition only for
   max_pixels < INT64_MAX (at INT64_MAX with valid dimensions the function returns 0) *)
Variable CSpre : hstate -> Z -> Prop.
Definition S_check_size2_neg : scontract (Z * Z * Z * Z) :=
  SC CSstk (fun a => let '(w, ht, maxp, lc) := a in [w; ht; maxp; 2 ^ 64 - 1; 0; lc]) (fun _ _ _ => False)
     (fun h a => let '(w, ht, maxp, lc) := a in
        0 <= w < 2 ^ 31 /\ 0 <= ht < 2 ^ 31 /\ 0 <= maxp < 2 ^ 63 - 1 /\ ~ size2_ok w ht maxp /\ RO h /\ CSpre h lc)
     (fun h _ h' r => bv_swrap 64 r < 0 /\ hsame (fun _ => False) h h')
     s_noexit.

(* ---------- av_pix_fmt_count_planes(47): 3, reads only the descriptor ---------- *)
Variable CPstk : Z.
Definition S_count_planes : scontract Z :=
  SC CPstk (fun fmt => [fmt]) (fun _ _ _ => False)
     (fun h fmt => fmt = 47 /\ RO h)
     (fun h _ h' r => r = 3 /\ hsame (fun _ => False) h h')
     s_noexit.

(* ---------- av_refstruct_unref(objp) with *objp = NULL: returns at once, writes nothing ---------- *)
Variable RUstk : Z.
Definition S_rs_unref_null : scontract Z :=
  SC RUstk (fun p => [p]) (fun _ p x => p <= x < p + 8)
     (fun h p => 0 <= p /\ p + 8 <= 2 ^ 64 /\ h8 h p 0)
     (fun h _ h' _ => hsame (fun _ => False) h h')
     s_noexit.

(* ---------- ff_decode_frame_props(avctx, frame), the Y216 / no-side-data case ----------
   Writes frame fields inside FRAME_W2 only; the values it must give are GbSpec2.exact_ok's (flags |= the packet's
   DISCARD bit, colour fields and alpha mode from avctx, pts / duration from last_pkt_props, SAR from avctx if
   av_image_check_sar accepts it), stated here without the planes clause.  [FPpre]: what the implementation needs of
   the context (avctx->internal, last_pkt_props, the coded / decoded side-data arrays empty, avctx->codec_type video)
   -- a parameter until the implementation is written; it must be local below the ceiling. *)
Variables (sar_ok : Z -> Z -> Z -> Prop) (FPstk' : Z) (FPpre : hstate -> Z * Z -> Prop).
Definition frame_w2 (f a : Z) : Prop := exists o n, In (o, n) FRAME_W2 /\ f + o <= a < f + o + n.
Definition props_exact (h : hstate) (cf : Z * Z) (h' : hstate) : Prop :=
  let '(c, f) := cf in
  exists avci lpp fl pfl s w ht,
    fldL h 8 (c + 40) avci /\ fldL h 8 (avci + 56) lpp /\ fldL h 4 (f + 276) fl /\ fldL h 4 (lpp + 40) pfl /\
    fldL h 4 (c + 112) w /\ fldL h 4 (c + 116) ht /\ fldL h 8 (c + 128) s /\
    fldL h' 4 (f + 276) (Z.lor fl (Z.land pfl 4)) /\
    copied h h' [(c + 156, f + 280, 4); (c + 144, f + 284, 4); (c + 148, f + 288, 4); (c + 152, f + 292, 4);
                 (c + 160, f + 296, 4); (c + 860, f + 416, 4); (lpp + 8, f + 136, 8); (lpp + 64, f + 408, 8);
                 (f + 120, f + 120, 4)] /\
    (sar_ok w ht s -> fldL h' 8 (f + 124) s) /\ (~ sar_ok w ht s -> fldL h' 8 (f + 124) (2 ^ 32)).
Definition S_frame_props : scontract (Z * Z) :=
  SC FPstk' (fun cf => let '(c, f) := cf in [c; f]) (fun _ cf x => let '(_, f) := cf in frame_w2 f x)
     (fun h cf => let '(_, f) := cf in FPpre h cf /\ RO h /\ 0 <= f /\ f + 424 <= alloc_ceiling /\
        (forall x, frame_w2 f x -> writable_at zsegs (h_mem h) x /\ ~ owned B (h_L h) (h_A h) x))
     (fun h cf h' r => let '(_, f) := cf in r = 0 /\ hsame (frame_w2 f) h h' /\ props_exact h cf h' /\ RO h')
     s_noexit.

(* ---------- av_frame_unref(frame) on a frame that holds no references (every failure exit) ----------
   [FUpre]: the frame's reference fields are NULL (buf[0..7], extended_buf / nb_extended_buf, side_data /
   nb_side_data, opaque_ref, private_ref, hw_frames_ctx, metadata) -- a parameter until written out; then ALL 424
   bytes of the AVFrame take get_frame_defaults' values ([frame_dflt]: memset 0 and the stores; extended_data = the
   frame's own data array), nothing else changes, no allocator state change (the NULL unrefs return at once).
   [frame_dflt] implies the FRAME_W2 fields of GbFuzz2.frame_defaults ([FgbFail.dflt_fields]). *)
Definition fdef_chunks : list chunk :=
  [mkChunk 0 (CZero 96); mkChunk 104 (CZero 12); mkChunk 116 (CVal 4 (SLit (2 ^ 32 - 1))); mkChunk 120 (CZero 4);
   mkChunk 124 (CVal 8 (SLit (2 ^ 32))); mkChunk 132 (CZero 4); mkChunk 136 (CVal 8 (SLit (2 ^ 63)));
   mkChunk 144 (CVal 8 (SLit (2 ^ 63))); mkChunk 152 (CVal 8 (SLit (2 ^ 32))); mkChunk 160 (CZero 124);
   mkChunk 284 (CVal 4 (SLit 2)); mkChunk 288 (CVal 4 (SLit 2)); mkChunk 292 (CVal 4 (SLit 2)); mkChunk 296 (CZero 8);
   mkChunk 304 (CVal 8 (SLit (2 ^ 63))); mkChunk 312 (CZero 112)].
Definition frame_dflt (h : hstate) (f : Z) : Prop :=
  (forall E, Forall (chunk_ok zsegs E (h_mem h) f) fdef_chunks) /\ h8 h (f + 96) f.
Variables (FUstk : Z) (FUpre : hstate -> Z -> Prop).
Definition S_frame_unref_nobuf : scontract Z :=
  SC FUstk (fun f => [f]) (fun _ f x => f <= x < f + 424)
     (fun h f => FUpre h f /\ 0 <= f /\ f + 424 <= alloc_ceiling /\
        (forall i, 0 <= i < 424 -> writable_at zsegs (h_mem h) (f + i) /\ ~ owned B (h_L h) (h_A h) (f + i)))
     (fun h f h' _ => hsame (fun x => f <= x < f + 424) h h' /\ frame_dflt h' f /\
        (forall i, 0 <= i < 424 -> writable_at zsegs (h_mem h') (f + i)))
     s_noexit.

(* ---------- av_refstruct_alloc_ext_c(40, 0, NULL, decode_data_free): the FrameDecodeData block ----------
   Not stated here: the body proof uses the closed [Alloc/Rs.S_refstruct_alloc0] at the same entry
   ([ZERO12VCodecAlloc.zero12v_refstruct_alloc0], args (40, 0, decode_data_free, b, gv)).  Its precondition also asks
   max_alloc_size = INT_MAX, __malloc_replaced = 0 and the RefCount GOT word = gv; its frame clause exempts the
   allocator context ([CallKit.ctxX]). *)

(* ---------- the target: FF_GET_BUFFER_OBLIGATION4 ----------
   OBLIGATION3 (GbSpec3: failure = exact code, frame at defaults, layout / allocator state / model unchanged, memory
   outside GBfp_e2 unchanged) plus, on success, the allocation chain of the ten blocks in allocation order
   (fuzz_get_buffer2's three (data, AVBuffer, AVBufferRef) triples, then the FrameDecodeData refstruct), the
   resource bound advanced along it, and IMG_RO kept.  What the success rule's adapter needs
   (Link/SiteAlloc.as_ok): blocks kept, the count grows by at most ten (from the chain), the RK resource clause
   (RoomChain.RK_mchain applied to the chain), the pattern memory and hframe (GBok_e2 with hframe GBfp_e2), the new
   blocks with exact contents (GBok_e's buf_cells / ref_cells: AVBuffer data, size, refcount 1, free =
   av_buffer_default_free, opaque 0, flags 0, flags_internal 0; AVBufferRef buffer, data, size; FrameDecodeData
   header and zero body) -- all present in GBok_e2 -- and SAR: with the rule's check pinning avctx's SAR cell to
   {0, 1} = 2^32, [sar_ok w h 2^32] holds for every w, h, so exact_ok's first SAR branch applies. *)
Variable Achain : astate -> list (sptr * Z) -> astate -> Prop.
Definition ffgb_sizes (w ht : Z) : list Z := [sz0 w ht; 48; 24; sz12 w ht; 48; 24; sz12 w ht; 48; 24; 72].
Definition GBok_e4 (h : hstate) (cf : Z * Z) (h' : hstate) (x : gbx) : Prop :=
  GBok_e2 sar_ok h cf h' x /\ RO h' /\
  exists w ht, h4 h (fst cf + 112) w /\ h4 h (fst cf + 116) ht /\
  exists l, Achain (h_A h) l (h_A h') /\ map snd l = ffgb_sizes w ht /\
    forall b, res_ok (h_A h) b -> res_ok (h_A h') (fold_left rb_malloc (ffgb_sizes w ht) b).
Variables (GBstk : Z) (GBpre : hstate -> Z * Z -> Prop).
(* CLASS BOUNDARY "small dimensions": avctx->width, height in [0, 16384].  Not implied by the harness call state
   (whose only bounds are av_image_check_size2's and w * h <= 2^24); kept as an explicit precondition clause, not
   inside GBpre, because fuzz_get_buffer2's chain (Gb2Spec / Gb2SpecN preconditions, GbArith, the FlN / AlN / FpsN
   enumerations) needs it. *)
Definition dims_small (h : hstate) (c : Z) : Prop :=
  exists w ht, h4 h (c + 112) w /\ h4 h (c + 116) ht /\ 0 <= w <= 16384 /\ 0 <= ht <= 16384.
(* The frame clause of OBLIGATION4 is [CallKit.hframe_nl]: [FnLang.hframe] without its [layout_le] clause.  On the
   success path ten allocations happen (nine inside fuzz_get_buffer2, one refstruct); [layout_le] from the entry to the
   return is not derivable from the allocation steps' own [layout_le] facts without an allocator-model lemma ("malloc
   never removes an allocator region"), and no consumer uses it: [Link/SiteAlloc.asite_out_realG] destructs [as_ok]'s
   hframe and drops its [layout_le] clause (it never reaches [hret_core]); [Y216Impl3F] only transports the clause.
   On the failure side nothing is lost: [GBfail_fuzz3]'s [fail_same] gives [h_L h' = h_L h], so [hframe] follows
   ([FgbOkLem.hframe_of_nl_fail]).  Otherwise the same form as [Y216Spec.S_ff_get_buffer]. *)
Definition S_ff_get_buffer_nl (GBpre' : hstate -> Z * Z -> Prop) (GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop) :
  scontract (Z * Z * Z * Z) :=
  SC GBstk (fun a => let '(c, f, _, _) := a in [c; f; 0])
     (fun _ a x => let '(c, f, _, _) := a in GBfp_e2 (c, f) x)
     (fun h a => let '(c, f, w, ht) := a in GBpre' h (c, f) /\ h4 h (c + 112) w /\ h4 h (c + 116) ht)
     (fun h a h' r => let '(c, f, w, ht) := a in
        CallKit.hframe_nl (GBfp_e2 (c, f)) (GBX_e (c, f)) h h' /\ keeps_blocks h h' /\
        ((bv_swrap 64 r < 0 /\ GBfail_fuzz3 h (c, f) h' r) \/
         (r = 0 /\ exists x, gb_ok c f w ht x h' /\ (forall y, planes x y -> fresh_low h y) /\ GBok' h (c, f) h' x)))
     s_noexit.
Definition S_ff_get_buffer_fuzz4 : scontract (Z * Z * Z * Z) :=
  S_ff_get_buffer_nl (fun h cf => GBpre h cf /\ RO h /\ dims_small h (fst cf)) GBok_e4.
Definition FF_GET_BUFFER_OBLIGATION4 (API : AllocAPI B) : Prop :=
  s_holds API S_ff_get_buffer_fuzz4 FF_GET_BUFFER_PC.
(* ---------- fill_frame_props(avctx, frame), video, on a frame at get_frame_defaults (a callee of
   ff_decode_frame_props; 0x97514, 92 instructions) ----------
   Copies the colour fields, alpha mode, SAR and pix_fmt from the context into the frame fields that are still
   unspecified (all of them, on a defaulted frame), returns 0, no stack. *)
Definition ffp_cells (f a : Z) : Prop :=
  f + 116 <= a < f + 120 \/ f + 124 <= a < f + 132 \/ f + 280 <= a < f + 300 \/ f + 416 <= a < f + 420.
Definition ffp_copies (c f : Z) : list (Z * Z * Z) :=
  [(c + 144, f + 284, 4); (c + 148, f + 288, 4); (c + 152, f + 292, 4); (c + 156, f + 280, 4); (c + 160, f + 296, 4);
   (c + 860, f + 416, 4); (c + 128, f + 124, 8); (c + 136, f + 116, 4)].
Definition S_fill_frame_props : scontract (Z * Z) :=
  SC 0 (fun cf => let '(c, f) := cf in [c; f]) (fun _ cf x => let '(_, f) := cf in ffp_cells f x)
     (fun h cf => let '(c, f) := cf in
        0 <= c /\ c + 864 <= alloc_ceiling /\ 0 <= f /\ f + 420 <= alloc_ceiling /\
        (forall x, ffp_cells f x -> ~ (c + 12 <= x < c + 864)) /\
        h4 h (c + 12) 0 /\
        (exists v1 v2 v3 v4 v5 v6 s pf, h4 h (c + 144) v1 /\ h4 h (c + 148) v2 /\ h4 h (c + 152) v3 /\
           h4 h (c + 156) v4 /\ h4 h (c + 160) v5 /\ h4 h (c + 860) v6 /\ h8 h (c + 128) s /\ h4 h (c + 136) pf /\
           0 <= v1 < 2 ^ 31 /\ 0 <= v2 < 2 ^ 31 /\ 0 <= v3 < 2 ^ 31 /\ 0 <= v4 < 2 ^ 31 /\ 0 <= v5 < 2 ^ 31 /\
           0 <= v6 < 2 ^ 31 /\ 0 <= s < 2 ^ 64 /\ 0 <= pf < 2 ^ 31) /\
        h4 h (f + 116) (2 ^ 32 - 1) /\ h4 h (f + 124) 0 /\ h4 h (f + 280) 0 /\ h4 h (f + 284) 2 /\
        h4 h (f + 288) 2 /\ h4 h (f + 292) 2 /\ h4 h (f + 296) 0 /\ h4 h (f + 416) 0 /\
        (forall x, ffp_cells f x -> writable_at zsegs (h_mem h) x /\ ~ owned B (h_L h) (h_A h) x))
     (fun h cf h' r => let '(c, f) := cf in r = 0 /\ hsame (ffp_cells f) h h' /\ copied h h' (ffp_copies c f))
     s_noexit.
(* ---------- ff_get_buffer's EINVAL exit for invalid dimensions (restricted contract) ----------
   When av_image_check_size2(FFALIGN(w, 8), h, max_pixels, -1, 0, avctx) refuses, ff_get_buffer logs twice, calls
   av_frame_unref and returns AVERROR(EINVAL); the frame ends at get_frame_defaults, nothing else outside the stack
   changes.  The footprint is empty: avctx and the frame lie below the ceiling (hence outside any stack area) and
   apart from errno (precondition); the frame lies in a live block (so it is writable and not allocator-owned).
   The context fields read on the way (codec_type, codec, width, height, hwaccel, max_pixels), the decoder's
   is-decoder bit (through IMG_RO), and the callees' preconditions (av_log_pre, [CSpre] for the size check's log
   context, [FUpre] for av_frame_unref) are in the precondition. *)
Definition ffalign8 (w : Z) : Z := Z.land (w + 7) (2 ^ 31 - 8).
Variable EVstk : Z.
Variable LOGpre' : hstate -> Z -> Prop.
Definition S_ffgb_einval : scontract (Z * Z * Z * Z) :=
  SC EVstk (fun a => let '(c, f, _, _) := a in [c; f; 0])
     (fun _ _ _ => False)
     (fun h a => let '(c, f, w, ht) := a in
        RO h /\ 4096 <= c /\ c + 800 <= alloc_ceiling /\ 0 <= f /\ f + 424 <= alloc_ceiling /\
        (c + 800 <= f \/ f + 424 <= c + 12) /\
        (c + 800 <= errno_addr B \/ errno_addr B + 4 <= c) /\ (f + 424 <= errno_addr B \/ errno_addr B + 4 <= f) /\
        (c + 800 <= FFGB_DECODER \/ FFGB_DECODER + 192 <= c + 12) /\ (f + 424 <= FFGB_DECODER \/ FFGB_DECODER + 192 <= f) /\
        h4 h (c + 12) 0 /\ h8 h (c + 16) FFGB_DECODER /\ h4 h (c + 112) w /\ h4 h (c + 116) ht /\ h8 h (c + 536) 0 /\
        0 <= w <= 2 ^ 31 - 9 /\ 0 <= ht < 2 ^ 31 /\
        (exists maxp, h8 h (c + 792) maxp /\ 0 <= maxp < 2 ^ 63 - 1 /\ ~ size2_ok (ffalign8 w) ht maxp) /\
        CSpre h c /\ LOGpre' h c /\ FUpre h f /\ st_init_done (h_A h) = true /\
        (exists p n, In (p, n) (user_blocks (h_A h)) /\ ptr_addr (h_L h) p <= f /\ f + 424 <= ptr_addr (h_L h) p + n))
     (fun h a h' r => let '(_, f, _, _) := a in
        bv_swrap 64 r = -22 /\ hsame (fun x => f <= x < f + 424) h h' /\ frame_dflt h' f /\
        (forall i, 0 <= i < 424 -> writable_at zsegs (h_mem h') (f + i)))
     s_noexit.
End c.
End NativeWorldImage.
