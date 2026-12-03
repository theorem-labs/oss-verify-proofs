(* Experiment 8, step 4 (statement only, NOT proved): the ff_get_buffer contract the next piece of work must
   implement for the ZERO12V Y216 fuzzer binary (ff_get_buffer at 0x97698, 232 instructions), i.e.
   Exp7.Y216Spec.S_ff_get_buffer instantiated for the fuzzer harness as in Exp8.TdecBridge, with the failure
   outcomes made exact for exp3's walk.  Each clause says which caller fact consumes it:
     [y216]  this experiment's proof of decode_frame (Exp7/Exp8 Y216Impl3(b), gbk);
     [walk]  exp3's post-call walk (RESULT.md of ../exp3-zero12v-callrule, section (d), read 05:11);
     [pass]  passed through unchanged to y216's own post (so: consumed by whoever consumes y216's post). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness.
Import ListNotations.
Open Scope Z_scope.

Definition FF_GET_BUFFER_PC : Z := CA_ff_get_buffer.
Definition AVERROR_EINVAL : Z := -22.
Definition AVERROR_ENOMEM : Z := -12.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.

(* ---- the stack: [y216] needs 80 + GBstk <= TDEC_STK = 4096 for exp3's bound (TdecBridge.GBstk_fit) ---- *)
Variable GBstk : Z.

(* ---- the precondition (on the view at the call; [y216] establishes it from y216_pre via GB_local) ----
   GBpre h (c, f): what the implementation needs from the harness at this call: avctx is the fuzzer's context
   (codec = zero12v decoder, codec_type VIDEO, pix_fmt = 47 set by y216_decode_init (Exp8.Y216Init),
   get_buffer2 = fuzz_get_buffer2, hwaccel NULL, internal->... DecodeContext with lcevc off, max_pixels, the
   coded/decoded side data arrays), the frame is unreferenced (data[0..3] = NULL, buf[] = NULL, private_ref = NULL,
   width/height <= 0 so ff_get_buffer sets them, side_data none), the alloc_pixels global below max_alloc_pixels,
   the allocator invariant.  It must depend only on memory below alloc_ceiling ([y216]: GB_local). *)
Variable GBpre : hstate -> Z * Z -> Prop.

(* ---- the failure post: exact codes ([walk]: a literal per outcome; never AVERROR_BUG / EAGAIN / EOF) ----
   EINVAL: av_image_check_size2 refusal, pix_fmt < 0, or data[] already set;
   ENOMEM: alloc_pixels budget exceeded in fuzz_video_get_buffer, av_buffer_allocz NULL, or the refstruct alloc NULL.
   On every failure exit ff_get_buffer calls av_frame_unref: the frame is back to the unreferenced defaults
   ([walk]: pict_type/flags reset) and no block allocated by the call stays live ([walk]: gs unchanged). *)
Definition GBfail_fuzz (h : hstate) (cf : Z * Z) (h' : hstate) (r : Z) : Prop :=
  (bv_swrap 64 r = AVERROR_EINVAL \/ bv_swrap 64 r = AVERROR_ENOMEM) /\
  (forall b, In b (user_blocks (h_A h')) -> In b (user_blocks (h_A h))).

(* the contract.  Clause by clause (S_ff_get_buffer, Exp7.Y216Spec):
   sc_a [c; f; 0]                       [y216] the call's argument registers (flags = 0);
   sc_fp GBfp_e (c, f): FRAME_W fields, avctx->sw_pix_fmt (c+140..144), alloc_pixels (8 bytes)
                                        [y216] must lie outside y216's stack area (sc_fp of y216 includes it);
                                        [walk] the havocked set;
   sc_pre GBpre /\ avctx->width/height  [y216] h4 (c+112) w, h4 (c+116) ht at the call;
   post, both outcomes:
     ret_std (callee-saved, sp, FP, MR) [y216] y216's saved registers and frame survive the call;
     off_scratch                         [y216] bytes outside GBstk below sp and errno are as in the post view;
     hframe GBfp_e (nothing exempt)      [y216] clause 5 (y216's frame words, got_frame), clause 6 (avpkt->size,
                                        packet data in live blocks); the rest [pass];
                                        [walk] "every other AVFrame field unchanged";
     keeps_blocks                        [y216] with clause 6; [pass];
   failure: bv_swrap r < 0 /\ GBfail_fuzz [y216] the branch at 0x94f44 needs r < 0; codes [walk];
   success: r = 0                       [y216] exp6's pro_inv has a0 = 0;
     gb_ok c f w ht x                   [y216] all clauses: data[0..2]/linesize[0..2] fields (pro_inv chunks),
                                        ranges and 4096 <= data, end <= ceiling, 1 <= w, 1 <= h, the row bounds
                                        (exp6 Hpre), hrange planes (writable, not allocator-owned), pairwise
                                        disjoint planes (xpw), avctx width/height (avctx_region chunks);
     planes fresh_low                    [y216] planes below the ceiling, not errno, in no block live at the call
                                        (disjoint from the cells and the packet data);
     GBok_e (Exp8.TdecBridge)           [pass] to y216's post; [walk] all of it: the 39 frame fields of
                                        FRAME_POST (exp3's 05:30 revision replaces the fresh pts/colour/sar values by
                                        the context's: a further strengthening of these cells), the ten fresh blocks
                                        and their contents, avctx->sw_pix_fmt = 47, cells below the ceiling and
                                        outside the planes. *)
Definition S_ff_get_buffer_fuzz : scontract (Z * Z * Z * Z) :=
  @S_ff_get_buffer native_image_ctx rc GBstk GBpre GBfp_e GBX_e GBfail_fuzz GBok_e.

(* the obligation the implementation work has to discharge (not proved here) *)
Definition FF_GET_BUFFER_OBLIGATION (API : AllocAPI B) : Prop :=
  s_holds API S_ff_get_buffer_fuzz FF_GET_BUFFER_PC.
End c.
End NativeWorldImage.
