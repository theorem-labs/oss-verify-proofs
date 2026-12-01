(* Experiment 9: contract STATEMENTS for the fuzzer's get_buffer2 callback (fuzz_get_buffer2, 0x7fa38, 142
   instructions; fuzz_video_get_buffer is inlined) and its callees, FnForm2.scontract form, video / DR1 /
   YUV422P16 (47) case.  Binary facts used (disassembly of the function table, RESULT.md):
     ctx->codec_type at +12 (0 = video), ctx->codec at +16, codec->capabilities low byte at +24 (DR1 = 2),
     ctx->codec_id at +24 (33 = FFV1: av_buffer_alloc instead of av_buffer_allocz), ctx->pix_fmt at +136;
     frame->width/height at +104/+108, data[] at +0, linesize[] at +64, extended_data at +96, buf[] at +184;
     the globals alloc_pixels at 0x20a2b8 and max_alloc_pixels at 0x20a2c0 (u64);
     frame: 176 bytes; w, h copied to 12(sp), 8(sp); linesize_align at 16(sp); linesize1 at 80(sp); size at 48(sp).
   Callees: avcodec_align_dimensions2 (0xa2868), av_image_fill_linesizes (0x9cf5c), memset (0x1ce358),
   av_image_fill_plane_sizes (0x9d0a4), av_buffer_allocz (0x9bae4), av_frame_unref (0x99978);
   avcodec_default_get_buffer2 (0xa4b3c) for non-video / non-DR1 (excluded by the precondition). *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith.
Import ListNotations.
Open Scope Z_scope.

Definition FGB2 : Z := CA_fgb2.
Definition ALIGN_DIMS : Z := CA_avcodec_align_dimensions2.
Definition FILL_LINESIZES : Z := CA_av_image_fill_linesizes.
Definition MEMSET : Z := CA_memset.
Definition FILL_PLANE_SIZES : Z := CA_av_image_fill_plane_sizes.
Definition BUFFER_ALLOCZ : Z := CA_av_buffer_allocz.
Definition FRAME_UNREF : Z := CA_av_frame_unref.
Definition ALLOC_PIXELS_G : Z := CA_alloc_pixels.
Definition MAX_ALLOC_PIXELS_G : Z := CA_max_alloc_pixels.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.

Definition h1 (h : hstate) (a v : Z) : Prop := mbyte zsegs (h_mem h) a = Some (Z_to_bv 8 v).
Definition wcells (h : hstate) (a n : Z) : Prop := forall i, 0 <= i < n -> writable_at zsegs (h_mem h) (a + i).

(* ---------- avcodec_align_dimensions2(ctx, &w, &h, linesize_align) for YUV422P16 (a hypothesis) ----------
   ALpre h ctx: the context's pix_fmt is 47 and its codec_id is in none of the special lists (zero12v is not),
   lowres = 0; it reads av_pix_fmt_desc_get's table.  Post: w' = FFALIGN(w, 16), h' = FFALIGN(h, 32),
   linesize_align[0..3] = 8; nothing else changes; the three cells stay writable. *)
Variables (ALstk : Z) (ALpre : hstate -> Z -> Prop).
Definition al_cells (pw ph pa a : Z) : Prop := pw <= a < pw + 4 \/ ph <= a < ph + 4 \/ pa <= a < pa + 16.
Definition S_align_dims2 : scontract (Z * Z * Z * Z * Z * Z) :=
  SC ALstk (fun a => let '(ctx, pw, ph, pa, _, _) := a in [ctx; pw; ph; pa])
     (fun _ a x => let '(_, pw, ph, pa, _, _) := a in al_cells pw ph pa x)
     (fun h a => let '(ctx, pw, ph, pa, w, ht) := a in
        ALpre h ctx /\ h4 h pw w /\ h4 h ph ht /\ 1 <= w <= 16384 /\ 1 <= ht <= 16384 /\
        wcells h pw 4 /\ wcells h ph 4 /\ wcells h pa 16)
     (fun h a h' _ => let '(_, pw, ph, pa, w, ht) := a in
        hsame (al_cells pw ph pa) h h' /\ h4 h' pw (aw w) /\ h4 h' ph (ah ht) /\
        (forall i, 0 <= i < 4 -> h4 h' (pa + 4 * i) 8) /\
        wcells h' pw 4 /\ wcells h' ph 4 /\ wcells h' pa 16)
     s_noexit.

(* ---------- av_image_fill_linesizes(linesizes, 47, w') (hypothesis) ---------- *)
Variables (FLstk : Z).
Definition S_fill_linesizes : scontract (Z * Z * Z) :=
  SC FLstk (fun a => let '(pl, fmt, w') := a in [pl; fmt; w'])
     (fun _ a x => let '(pl, _, _) := a in pl <= x < pl + 16)
     (fun h a => let '(pl, fmt, w') := a in fmt = 47 /\ 16 <= w' <= 16384 /\ w' mod 16 = 0 /\ wcells h pl 16)
     (fun h a h' r => let '(pl, _, w') := a in r = 0 /\ hsame (fun x => pl <= x < pl + 16) h h' /\
        h4 h' pl (2 * w') /\ h4 h' (pl + 4) w' /\ h4 h' (pl + 8) w' /\ h4 h' (pl + 12) 0 /\ wcells h' pl 16)
     s_noexit.

(* ---------- av_image_fill_plane_sizes(sizes, 47, h', linesize1) (hypothesis) ---------- *)
Variables (FPstk : Z).
Definition S_fill_plane_sizes : scontract (Z * Z * Z * Z * Z * Z) :=
  SC FPstk (fun a => let '(ps, fmt, h', pl, _, _) := a in [ps; fmt; h'; pl])
     (fun _ a x => let '(ps, _, _, _, _, _) := a in ps <= x < ps + 32)
     (fun h a => let '(ps, fmt, ha, pl, l0, l12) := a in fmt = 47 /\ 32 <= ha <= 16384 /\
        h8 h pl l0 /\ h8 h (pl + 8) l12 /\ h8 h (pl + 16) l12 /\ h8 h (pl + 24) 0 /\
        1 <= l0 <= 2 ^ 24 /\ 1 <= l12 <= 2 ^ 24 /\ wcells h ps 32 /\ (pl + 32 <= ps \/ ps + 32 <= pl))
     (fun h a h' r => let '(ps, _, ha, _, l0, l12) := a in r = 0 /\ hsame (fun x => ps <= x < ps + 32) h h' /\
        h8 h' ps (l0 * ha) /\ h8 h' (ps + 8) (l12 * ha) /\ h8 h' (ps + 16) (l12 * ha) /\ h8 h' (ps + 24) 0 /\
        wcells h' ps 32)
     s_noexit.

(* ---------- av_buffer_allocz(size) (hypothesis): on success a fresh AVBufferRef r (24 bytes) referencing a fresh
   AVBuffer b (48 bytes) whose data is a fresh zeroed block d of the requested size; under the harness scope (the
   allocator has room, VNULL's rctx / room premise) it does not return NULL.  ABscope h n: the scope assumption. ---- *)
Variables (ABstk : Z) (ABscope : hstate -> Z -> Prop).
Definition S_buffer_allocz : scontract Z :=
  SC ABstk (fun n => [n]) (fun _ _ _ => False)
     (fun h n => 1 <= n <= 2 ^ 31 /\ ABscope h n)
     (fun h n h' r => exists (pr pb pd : sptr),
        keeps_blocks h h' /\ hframe (fun _ => False) (fun _ => False) h h' /\
        In (pr, 24) (user_blocks (h_A h')) /\ ~ In (pr, 24) (user_blocks (h_A h)) /\
        In (pb, 48) (user_blocks (h_A h')) /\ ~ In (pb, 48) (user_blocks (h_A h)) /\
        In (pd, n) (user_blocks (h_A h')) /\ ~ In (pd, n) (user_blocks (h_A h)) /\
        r = ptr_addr (h_L h') pr /\
        h8 h' r (ptr_addr (h_L h') pb) /\ h8 h' (r + 8) (ptr_addr (h_L h') pd) /\ h8 h' (r + 16) n /\
        h8 h' (ptr_addr (h_L h') pb) (ptr_addr (h_L h') pd) /\ h8 h' (ptr_addr (h_L h') pb + 8) n /\
        hzero h' (ptr_addr (h_L h') pd) n)
     s_noexit.

(* ---------- fuzz_get_buffer2(ctx, frame, flags): the pixel-budget REFUSAL outcome (proved in Gb2Refuse) ----------
   Args (ctx, frame, cod, cid, w, ht, alloc, maxp): cod = ctx->codec, cid = ctx->codec_id, (w, ht) = frame
   width/height, alloc / maxp = the two globals.  On refusal ((alloc + w' h') mod 2^64 > maxp, unsigned):
   returns AVERROR(ENOMEM) = -12, alloc_pixels has been increased (the C code adds before comparing), nothing else
   changes. *)
Definition g_cells (ctx frame cod : Z) (a : Z) : Prop :=
  ctx + 12 <= a < ctx + 140 \/ cod + 24 <= a < cod + 25 \/ frame + 104 <= a < frame + 112 \/
  ALLOC_PIXELS_G <= a < ALLOC_PIXELS_G + 16.
Definition fgb2_pre_common (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) : Prop :=
  let '(ctx, frame, cod, cid, w, ht, alloc, maxp) := a in
  h4 h (ctx + 12) 0 /\ h8 h (ctx + 16) cod /\ h4 h (ctx + 24) cid /\ h4 h (ctx + 136) 47 /\ h1 h (cod + 24) 2 /\
  h4 h (frame + 104) w /\ h4 h (frame + 108) ht /\ h8 h ALLOC_PIXELS_G alloc /\ h8 h MAX_ALLOC_PIXELS_G maxp /\
  1 <= w <= 16384 /\ 1 <= ht <= 16384 /\ 0 <= alloc < 2 ^ 64 /\ 0 <= maxp < 2 ^ 64 /\ 0 <= cid < 2 ^ 32 /\
  4096 <= cod <= 2 ^ 47 /\ 0 <= ctx /\ ctx + 140 <= 2 ^ 64 /\ 0 <= frame /\ frame + 112 <= 2 ^ 64 /\
  wcells h ALLOC_PIXELS_G 8 /\ (forall i, 0 <= i < 8 -> ~ owned B (h_L h) (h_A h) (ALLOC_PIXELS_G + i)) /\
  st_init_done (h_A h) = true /\
  (* the regions the engine carries are apart *)
  (ctx + 140 <= frame + 104 \/ frame + 112 <= ctx + 12) /\ (ctx + 140 <= cod + 24 \/ cod + 25 <= ctx + 12) /\
  (frame + 112 <= cod + 24 \/ cod + 25 <= frame + 104) /\
  (ctx + 140 <= ALLOC_PIXELS_G \/ ALLOC_PIXELS_G + 16 <= ctx + 12) /\
  (frame + 112 <= ALLOC_PIXELS_G \/ ALLOC_PIXELS_G + 16 <= frame + 104) /\
  (cod + 25 <= ALLOC_PIXELS_G \/ ALLOC_PIXELS_G + 16 <= cod + 24) /\
  ALpre h ctx.
Definition S_fgb2_refuse : scontract (Z * Z * Z * Z * Z * Z * Z * Z) :=
  SC (176 + ALstk) (fun a => let '(ctx, frame, _, _, _, _, _, _) := a in [ctx; frame])
     (fun _ a x => let '(ctx, frame, cod, _, _, _, _, _) := a in g_cells ctx frame cod x)
     (fun h a => fgb2_pre_common h a /\
        let '(_, _, _, _, w, ht, alloc, maxp) := a in maxp < (alloc + pixels w ht) mod 2 ^ 64)
     (fun h a h' r => let '(_, _, _, _, w, ht, alloc, _) := a in
        bv_swrap 64 r = -12 /\ h8 h' ALLOC_PIXELS_G ((alloc + pixels w ht) mod 2 ^ 64) /\
        hsame (fun x => ALLOC_PIXELS_G <= x < ALLOC_PIXELS_G + 8) h h')
     s_noexit.

(* ---------- memset(p, 0, n) (hypothesis; the old tree has a checked live-user-buffer profile) ---------- *)
Variables (MSstk : Z).
Definition S_memset0 : scontract (Z * Z) :=
  SC MSstk (fun a => let '(pp, n) := a in [pp; 0; n]) (fun _ a x => let '(pp, n) := a in pp <= x < pp + n)
     (fun h a => let '(pp, n) := a in 0 <= pp /\ 0 <= n /\ pp + n <= 2 ^ 64 /\ wcells h pp n)
     (fun h a h' _ => let '(pp, n) := a in hsame (fun x => pp <= x < pp + n) h h' /\ hzero h' pp n /\ wcells h' pp n)
     s_noexit.

(* ---------- fuzz_get_buffer2: the success path up to the first av_buffer_allocz call (Gb2Ok) ----------
   the frame's data[]/linesize[]/extended_data (+0..+104) and buf[] (+184..+216) are writable; the budget is not
   exceeded; codec_id is not FFV1 (33). *)
Definition g_cells2 (ctx frame cod : Z) (a : Z) : Prop :=
  ctx + 12 <= a < ctx + 140 \/ cod + 24 <= a < cod + 25 \/ frame <= a < frame + 216 \/
  ALLOC_PIXELS_G <= a < ALLOC_PIXELS_G + 16.
Definition fgb2_pre_ok (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) : Prop :=
  fgb2_pre_common h a /\
  let '(ctx, frame, cod, cid, w, ht, alloc, maxp) := a in
  (alloc + pixels w ht) mod 2 ^ 64 <= maxp /\ 34 <= cid < 2 ^ 31 /\ 4096 <= frame /\ frame + 216 <= 2 ^ 47 /\
  ctx + 140 <= 2 ^ 47 /\ wcells h frame 104 /\ wcells h (frame + 184) 32 /\
  (forall i, (0 <= i < 104 \/ 184 <= i < 216) -> ~ owned B (h_L h) (h_A h) (frame + i)) /\
  (ctx + 140 <= frame \/ frame + 216 <= ctx + 12) /\ (frame + 216 <= cod + 24 \/ cod + 25 <= frame) /\
  (frame + 216 <= ALLOC_PIXELS_G \/ ALLOC_PIXELS_G + 16 <= frame).
End c.
End NativeWorldImage.
