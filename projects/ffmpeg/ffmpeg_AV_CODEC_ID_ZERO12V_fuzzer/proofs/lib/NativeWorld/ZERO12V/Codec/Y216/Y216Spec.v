(* Experiment 7 (harness-structures): contract STATEMENTS for decode_frame and its two callees, in
   FnForm2.scontract form (exp1's NdContract is the pattern).  Specs-style: no addresses; the callee entry points
   are parameters.  The definitions used (scontract, hstate, h4, h8, hrange, hsame, hframe, rng) are text-identical
   copies of VNULL's NativeWorld.FnPc.FnForm2 (Exp7.FnLang).

   C source (libavcodec/zero12v_y216dec.c at 5ab56a36302c):
     aligned_width = FFALIGN(avctx->width, 4);
     if (avpkt->size < 4 * avctx->height * aligned_width) { av_log(avctx, AV_LOG_ERROR, ...); return AVERROR(EINVAL); }
     if ((ret = ff_get_buffer(avctx, pic, 0)) < 0) return ret;
     ... rows/columns ...; *got_frame = 1; return avpkt->size;
   NOTE: the short-packet return is AVERROR(EINVAL) = -22 (source and binary: li a0,-22 at 0x94f28), not
   AVERROR_INVALIDDATA.

   Field offsets (this build): AVCodecContext.width +112, .height +116; AVPacket.data +24, .size +32;
   AVFrame.data[0..2] +0,+8,+16, .linesize[0..2] +64,+68,+72. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
Import ListNotations.
Open Scope Z_scope.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

(* ---------- C-level arithmetic ---------- *)
Definition falign4 (w : Z) : Z := Z.land (w + 3) (-4).              (* FFALIGN(width, 4) = (width + 3) & ~3 *)
Definition need_bytes (w h : Z) : Z := 4 * h * falign4 w.           (* 4 * height * aligned_width *)

(* ---------- the frame ff_get_buffer attaches ---------- *)
Record gbx := GBX { gd0 : Z; gd1 : Z; gd2 : Z; gl0 : Z; gl1 : Z; gl2 : Z; ge0 : Z; ge1 : Z; ge2 : Z }.
(* the three planes as address sets: [data[i], end[i]) *)
Definition planes (x : gbx) (a : Z) : Prop := gd0 x <= a < ge0 x \/ gd1 x <= a < ge1 x \/ gd2 x <= a < ge2 x.

(* what the caller of a successful ff_get_buffer(avctx, frame, 0) on a YUV422P16 context can rely on, in the
   heap view h' at return: the frame's data[0..2] and linesize[0..2] fields; each plane [data, end) is writable
   user memory (not allocator-owned) below the allocator's ceiling and holds height rows of its linesize (Y: 2 bytes
   per pixel, U/V: w/2 rounded up, 2 bytes each, so at most w bytes per row); the planes are pairwise disjoint; the
   context's width and height are as given and positive (ff_get_buffer fails through av_image_check_size2
   otherwise) *)
Definition gb_ok {rc : RunCeil} (c f w h : Z) (x : gbx) (h' : hstate) : Prop :=
  h8 h' f (gd0 x) /\ h8 h' (f + 8) (gd1 x) /\ h8 h' (f + 16) (gd2 x) /\
  h4 h' (f + 64) (gl0 x) /\ h4 h' (f + 68) (gl1 x) /\ h4 h' (f + 72) (gl2 x) /\
  0 <= gl0 x <= 2 ^ 24 /\ 0 <= gl1 x <= 2 ^ 24 /\ 0 <= gl2 x <= 2 ^ 24 /\
  4096 <= gd0 x /\ 4096 <= gd1 x /\ 4096 <= gd2 x /\
  ge0 x <= alloc_ceiling /\ ge1 x <= alloc_ceiling /\ ge2 x <= alloc_ceiling /\
  (1 <= h -> gd0 x + gl0 x * (h - 1) + 2 * w <= ge0 x /\ gd1 x + gl1 x * (h - 1) + w <= ge1 x /\
             gd2 x + gl2 x * (h - 1) + w <= ge2 x) /\
  hrange h' (gd0 x) (ge0 x - gd0 x) /\ hrange h' (gd1 x) (ge1 x - gd1 x) /\ hrange h' (gd2 x) (ge2 x - gd2 x) /\
  (ge0 x <= gd1 x \/ ge1 x <= gd0 x) /\ (ge0 x <= gd2 x \/ ge2 x <= gd0 x) /\ (ge1 x <= gd2 x \/ ge2 x <= gd1 x) /\
  1 <= w /\ 1 <= h /\ h4 h' (c + 112) w /\ h4 h' (c + 116) h.

(* an address inside a block that is live in h *)
Definition in_blk (h : hstate) (a : Z) : Prop :=
  exists bp n, In (bp, n) (user_blocks (h_A h)) /\ ptr_addr (h_L h) bp <= a < ptr_addr (h_L h) bp + n.
Section gb. Context {rc : RunCeil}.
(* an address ff_get_buffer may hand out as a plane: below the allocator's ceiling, not errno, and in no block that
   was live when it was called (exp8; replaces exp7's "planes lie in the exempt set GBX", which a call-independent
   exempt set cannot satisfy for the harness: see RESULT.md) *)
Definition fresh_low (h : hstate) (y : Z) : Prop :=
  y < alloc_ceiling /\ ~ (errno_addr B <= y < errno_addr B + 4) /\ ~ in_blk h y.
(* ---------- ff_get_buffer: the sub-contract (a HYPOTHESIS of y216's proof) ----------
   Parameters a provider instantiates:
     GBstk                stack bytes the call may use;
     GBpre h (c, f)       the call precondition (codec context, frame, the harness's get_buffer2, pools, ...);
     GBfp (c, f)          the call's footprint outside whole blocks (e.g. the AVFrame and AVCodecContext fields it
                          writes); GBX the frame's exempt set (see FnForm2.hframe);
     GBfail h (c,f) h' r  the failure post (r < 0);
     GBok' h (c,f) h' x   everything else the success post guarantees, beyond gb_ok (for the harness: the AVBuffer,
                          AVBufferRef and FrameDecodeData blocks, the AVFrame fields, avctx->sw_pix_fmt; see exp3).
   Fixed here: on success a0 = 0, gb_ok, and the planes are fresh_low (below the ceiling, not errno, in no block live
   at the call); in both outcomes FnForm2.hframe GBfp GBX (memory outside the footprint,
   the exempt set and allocator-owned bytes unchanged; blocks live before and after keep their address and contents
   outside the footprint) and no block live at entry is freed. *)
Variables (GBstk : Z) (GBpre : hstate -> Z * Z -> Prop) (GBfp GBX : Z * Z -> Z -> Prop)
          (GBfail : hstate -> Z * Z -> hstate -> Z -> Prop) (GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop).
Definition keeps_blocks (h h' : hstate) : Prop := forall b, In b (user_blocks (h_A h)) -> In b (user_blocks (h_A h')).
Definition S_ff_get_buffer : scontract (Z * Z * Z * Z) :=
  SC GBstk (fun a => let '(c, f, _, _) := a in [c; f; 0])
     (fun _ a x => let '(c, f, _, _) := a in GBfp (c, f) x)
     (fun h a => let '(c, f, w, ht) := a in GBpre h (c, f) /\ h4 h (c + 112) w /\ h4 h (c + 116) ht)
     (fun h a h' r => let '(c, f, w, ht) := a in
        hframe (GBfp (c, f)) (GBX (c, f)) h h' /\ keeps_blocks h h' /\
        ((bv_swrap 64 r < 0 /\ GBfail h (c, f) h' r) \/
         (r = 0 /\ exists x, gb_ok c f w ht x h' /\ (forall y, planes x y -> fresh_low h y) /\ GBok' h (c, f) h' x)))
     s_noexit.
End gb.

(* ---------- av_log: the sub-contract (a HYPOTHESIS) ----------
   LOGstk = 8256 in the checked old profile (proof-kit/contracts/ffmpeg/av-log/codec-context-zero-offset);
   LOGpre h c: its precondition on the context (class pointer, log offset 0, av_log_level = 0, ...).
   Post: nothing outside av_log's own stack area changes (heap view hsame with the empty footprint). *)
Variables (LOGstk : Z) (LOGpre : hstate -> Z -> Prop).
Definition S_av_log : scontract (Z * Z * Z) :=
  SC LOGstk (fun a => let '(c, lvl, fmt) := a in [c; lvl; fmt]) (fun _ _ _ => False)
     (fun h a => let '(c, lvl, _) := a in LOGpre h c /\ lvl = 16)
     (fun h _ h' _ => hsame (fun _ => False) h h')
     s_noexit.

(* ---------- decode_frame ----------
   Arguments (c, f, g, p, sz, w, ht, d): avctx, frame, got_frame, avpkt (the a0..a3 registers), and ghost values:
   avpkt->size, avctx->width, avctx->height, avpkt->data.
   Stack: 80 bytes of frame plus the larger callee stack.
   Footprint (sc_fp): the got_frame cell, the context/packet/frame fields and the packet data the contract mentions,
   and ff_get_buffer's footprint (all must lie outside the call's stack area).
   Pre: the fields hold the ghost values; width, height in [0, 16384] (av_image_check_size bounds); size >= 0;
        got_frame is 4 writable non-allocator bytes; the packet's size bytes from data are readable and below 2^47;
        the cells are pairwise disjoint and disjoint from ff_get_buffer's footprint and exempt set; the callees'
        preconditions hold (av_log's only for a short packet: exp8) (their locality, i.e. invariance under writes to the stack above the allocator ceiling,
        is a hypothesis of the implementation proof, not part of the statement).
   Post (r is the UNSIGNED value of a0, as FnForm2.to_fc passes it; negative returns are stated through the signed
   view bv_swrap 64 r), three outcomes:
     SHORT  size < 4*height*aligned_width: a0 = -22 (AVERROR(EINVAL)), the heap view unchanged;
     FAIL   otherwise, ff_get_buffer failed: a0 = its return r < 0, the heap view is ff_get_buffer's post;
     OK     otherwise: a0 = size, ff_get_buffer's success post holds of an intermediate view hg with frame x, the final
            view equals hg outside the got_frame cell and the three planes, got_frame holds 1, the planes stay
            writable (their contents are not specified). *)
Section y. Context {rc : RunCeil}.
Variables (GBstk : Z) (GBpre : hstate -> Z * Z -> Prop) (GBfp GBX : Z * Z -> Z -> Prop)
          (GBfail : hstate -> Z * Z -> hstate -> Z -> Prop) (GBok' : hstate -> Z * Z -> hstate -> gbx -> Prop).
Definition y216_cells (c g p : Z) (a : Z) : Prop := g <= a < g + 4 \/ c + 112 <= a < c + 120 \/ p + 24 <= a < p + 36.
(* the frame's data[0..2] and linesize[0..2] fields *)
Definition y216_fcells (f : Z) (a : Z) : Prop := f <= a < f + 24 \/ f + 64 <= a < f + 76.
Definition disj (a n b m : Z) : Prop := a + n <= b \/ b + m <= a.
Definition y216_pre (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) : Prop :=
  let '(c, f, g, p, sz, w, ht, d) := a in
  h4 h (c + 112) w /\ h4 h (c + 116) ht /\ 0 <= w <= 16384 /\ 0 <= ht <= 16384 /\
  h8 h (p + 24) d /\ h4 h (p + 32) sz /\ 0 <= sz < 2 ^ 31 /\
  hrange h g 4 /\ (g + 4 <= c + 112 \/ c + 120 <= g) /\ (g + 4 <= p + 24 \/ p + 36 <= g) /\
  (c + 120 <= p + 24 \/ p + 36 <= c + 112) /\ 0 <= c /\ 4096 <= p /\ p + 36 <= 2 ^ 47 /\ c + 120 <= 2 ^ 64 /\
  4096 <= d /\ d + sz <= 2 ^ 47 /\ (forall i, 0 <= i < sz -> exists b, mbyte zsegs (h_mem h) (d + i) = Some b) /\
  (forall x, (y216_cells c g p x \/ d <= x < d + sz) -> ~ GBfp (c, f) x /\ ~ GBX (c, f) x) /\
  st_init_done (h_A h) = true /\ (sz < need_bytes w ht -> LOGpre h c) /\ GBpre h (c, f) /\
  (* the got_frame cell lives above the allocator's ceiling (the caller's stack); the packet's size field and data
     lie in live blocks; the frame's fields are apart from the other cells, the packet data apart from all cells *)
  alloc_ceiling <= g /\ g + 4 <= 2 ^ 47 /\
  (forall x, (p + 32 <= x < p + 36 \/ d <= x < d + sz) -> in_blk h x) /\
  0 <= f /\ f + 76 <= 2 ^ 64 /\ (forall x, (y216_fcells f x \/ c + 112 <= x < c + 120) -> in_blk h x) /\
  disj f 24 g 4 /\ disj f 24 (c + 112) 8 /\ disj f 24 (p + 32) 4 /\
  disj (f + 64) 12 g 4 /\ disj (f + 64) 12 (c + 112) 8 /\ disj (f + 64) 12 (p + 32) 4 /\
  disj d sz g 4 /\ disj d sz (c + 112) 8 /\ disj d sz (p + 32) 4 /\ disj d sz f 24 /\ disj d sz (f + 64) 12.
Definition y216_ret (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) (h' : hstate) (r : Z) : Prop :=
  let '(c, f, g, p, sz, w, ht, d) := a in
  (sz < need_bytes w ht /\ bv_swrap 64 r = -22 /\ hsame (fun _ => False) h h') \/
  (need_bytes w ht <= sz /\ bv_swrap 64 r < 0 /\ hframe (GBfp (c, f)) (GBX (c, f)) h h' /\ keeps_blocks h h' /\ GBfail h (c, f) h' r) \/
  (need_bytes w ht <= sz /\ r = sz /\ exists hg x,
     hframe (GBfp (c, f)) (GBX (c, f)) h hg /\ keeps_blocks h hg /\ gb_ok c f w ht x hg /\
     (forall y, planes x y -> fresh_low h y) /\ GBok' h (c, f) hg x /\
     hsame (fun y => g <= y < g + 4 \/ planes x y) hg h' /\ h4 h' g 1 /\
     hrange h' (gd0 x) (ge0 x - gd0 x) /\ hrange h' (gd1 x) (ge1 x - gd1 x) /\ hrange h' (gd2 x) (ge2 x - gd2 x)).
Definition S_y216_decode : scontract (Z * Z * Z * Z * Z * Z * Z * Z) :=
  SC (80 + Z.max LOGstk GBstk) (fun a => let '(c, f, g, p, _, _, _, _) := a in [c; f; g; p])
     (fun _ a x => let '(c, f, g, p, sz, _, _, d) := a in
        y216_cells c g p x \/ y216_fcells f x \/ d <= x < d + sz \/ GBfp (c, f) x)
     y216_pre y216_ret s_noexit.
End y.

(* ---------- y216_decode_init ----------
   avctx->pix_fmt (+? see the implementation) := AV_PIX_FMT_YUV422P16 (= 47 in this build's enum), and
   avctx->bits_per_raw_sample := 14; returns 0.  Stated with the field offsets as arguments-free constants in the
   implementation file. *)
End NativeWorldImage.
