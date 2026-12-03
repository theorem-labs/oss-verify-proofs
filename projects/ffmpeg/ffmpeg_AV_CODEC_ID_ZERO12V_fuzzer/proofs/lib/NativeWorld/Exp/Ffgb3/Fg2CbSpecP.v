(* SPDX-License-Identifier: MIT *)
(* Fg2CbSpecP: DEFINITIONS only (the callback contract statement; proved by Fg2OkP_4).
   Content: fuzz_get_buffer2's three-plane success contract S_fgb2_okd_P
   (pre: fgb2_pre_commonP / fgb2_pre_okP / fgb2_pre_fullP; post: fgb2_postP / fgb2_post_rP / fgb2_post_bP / fgb2_post_dP,
   frame_okP, planes_differ01 / planes_differ02).  STRENGTHENED against CLJR's S_fgb2_okd_411: fgb2_post_dP also states
   data[0] <> data[1] and data[0] <> data[2] (true for every format; CLJR derived them from sz0 = 4 sz12, which fails at
   equal plane sizes, e.g. format 75).  The lean part (sz0_P, sz12_P, AL_PREP, rb_fgb2_P) is canon's Fg2SpecP.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/Fg2CbSpecP.v (logical
   NativeWorld.Exp.Ffgb3.Fg2CbSpecP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/Fg2Spec411.v;
   generator chain: runs/x3-generic-chain/togen.py (CLJR Gb411 text renamed onto the R210 image by runs/r210-getbuffer), runs/x3b-wider-record (vertical chroma shift, hand edits listed in its PROGRESS.md), runs/ffgb-generic2/scripts/gen_x3c.py (planes_differ01/02 widening) (adds planes_differ01/02 to fgb2_post_dP); split off canon's Fg2SpecP by this script.
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
(* Revision 3 (runs/sets-rev3, B068): adds fgb2_pre_okP3 / fgb2_pre_fullP3 / S_fgb2_okd_P3 (no fixed 2^47 frame / context endpoints) and conversions.  Source runs/sets-rev3/ffgb3/src/ from the recorded edits
   runs/sets-rev3/ffgb3/scripts/edit_src.py over revision 2's source. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YO0d YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Spec Gb2SpecN.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbSok3 FgbG2d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
Import ListNotations.
Open Scope Z_scope.

Module G := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2.
Module AF := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.


Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section c. Context {rc : RunCeil}.


Variable ALpre : hstate -> Z -> Prop.

(* [Fg2SpecG.fgb2_pre_common_g] with pix_fmt 7 *)
Definition fgb2_pre_commonP (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) : Prop :=
  let '(ctx, frame, cod, cid, w, ht, alloc, maxp) := a in
  h4 h (ctx + 12) 0 /\ h8 h (ctx + 16) cod /\ h4 h (ctx + 24) cid /\ h4 h (ctx + 136) FMT /\ h1 h (cod + 24) 2 /\
  h4 h (frame + 104) w /\ h4 h (frame + 108) ht /\ h8 h ALLOC_PIXELS_G alloc /\ h8 h MAX_ALLOC_PIXELS_G maxp /\
  1 <= w <= 2 ^ 24 /\ 1 <= ht <= 2 ^ 24 /\ 0 <= alloc < 2 ^ 64 /\ 0 <= maxp < 2 ^ 64 /\ 0 <= cid < 2 ^ 32 /\
  4096 <= cod <= 2 ^ 47 /\ 0 <= ctx /\ ctx + 140 <= 2 ^ 64 /\ 0 <= frame /\ frame + 112 <= 2 ^ 64 /\
  wcells h ALLOC_PIXELS_G 8 /\ (forall i, 0 <= i < 8 -> ~ owned B (h_L h) (h_A h) (ALLOC_PIXELS_G + i)) /\
  st_init_done (h_A h) = true /\
  (ctx + 140 <= frame + 104 \/ frame + 112 <= ctx + 12) /\ (ctx + 140 <= cod + 24 \/ cod + 25 <= ctx + 12) /\
  (frame + 112 <= cod + 24 \/ cod + 25 <= frame + 104) /\
  (ctx + 140 <= ALLOC_PIXELS_G \/ ALLOC_PIXELS_G + 16 <= ctx + 12) /\
  (frame + 112 <= ALLOC_PIXELS_G \/ ALLOC_PIXELS_G + 16 <= frame + 104) /\
  (cod + 25 <= ALLOC_PIXELS_G \/ ALLOC_PIXELS_G + 16 <= cod + 24) /\
  ALpre h ctx.
(* [Fg2SpecG.fgb2_pre_ok_g] with the P pixel count *)
Definition fgb2_pre_okP (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) : Prop :=
  fgb2_pre_commonP h a /\
  let '(ctx, frame, cod, cid, w, ht, alloc, maxp) := a in
  (alloc + GbFmt.pixelsf pf w ht) mod 2 ^ 64 <= maxp /\ 34 <= cid < 2 ^ 31 /\ 4096 <= frame /\ frame + 216 <= 2 ^ 47 /\
  ctx + 140 <= 2 ^ 47 /\ wcells h frame 104 /\ wcells h (frame + 184) 32 /\
  (forall i, (0 <= i < 104 \/ 184 <= i < 216) -> ~ owned B (h_L h) (h_A h) (frame + i)) /\
  (ctx + 140 <= frame \/ frame + 216 <= ctx + 12) /\ (frame + 216 <= cod + 24 \/ cod + 25 <= frame) /\
  (frame + 216 <= ALLOC_PIXELS_G \/ ALLOC_PIXELS_G + 16 <= frame).
(* revision 3 (rule 14): fgb2_pre_okP3 is fgb2_pre_okP with the fixed frame / context endpoints 2^47 replaced by
   the architectural no-wrap bounds 2^64 (same positions); the full precondition still carries the frame's and
   context's live blocks (G.FBh, G.CBh), from which the callback proof derives the run-relative endpoints. *)
Definition fgb2_pre_okP3 (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) : Prop :=
  fgb2_pre_commonP h a /\
  let '(ctx, frame, cod, cid, w, ht, alloc, maxp) := a in
  (alloc + GbFmt.pixelsf pf w ht) mod 2 ^ 64 <= maxp /\ 34 <= cid < 2 ^ 31 /\ 4096 <= frame /\ frame + 216 <= 2 ^ 64 /\
  ctx + 140 <= 2 ^ 64 /\ wcells h frame 104 /\ wcells h (frame + 184) 32 /\
  (forall i, (0 <= i < 104 \/ 184 <= i < 216) -> ~ owned B (h_L h) (h_A h) (frame + i)) /\
  (ctx + 140 <= frame \/ frame + 216 <= ctx + 12) /\ (frame + 216 <= cod + 24 \/ cod + 25 <= frame) /\
  (frame + 216 <= ALLOC_PIXELS_G \/ ALLOC_PIXELS_G + 16 <= frame).
Lemma fgb2_pre_okP3_of : forall h a, fgb2_pre_okP h a -> fgb2_pre_okP3 h a.
Proof.
intros h [[[[[[[ctx frame] cod] cid] w] ht] alloc] maxp] (Hc & H). split; [exact Hc|]. cbn beta iota in H |- *.
destruct H as (X1 & X2 & X3 & X4 & X5 & R). refine (conj X1 (conj X2 (conj X3 (conj _ (conj _ R))))); lia.
Qed.
Variables (b0 : rbound) (fv : Z).
(* [Fg2SpecG.fgb2_pre_full_g] with the P sizes *)
Definition fgb2_pre_fullP (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) : Prop :=
  fgb2_pre_okP h a /\
  let '(ctx, frame, cod, _, w, ht, _, _) := a in
  w * ht <= 2 ^ 24 /\ G.CBh h ctx /\ G.FBh h frame /\ in_img B (cod + 24) /\ ~ static_owned B (cod + 24) /\
  (forall x, g_cells2 ctx frame cod x -> ~ (ms_ctx B <= x < ms_ctx B + CTX_SIZE)) /\
  (res_ok (h_A h) b0 /\ G.room3 b0 (sz0_P w ht) /\ G.room3 (AF.rb3 b0 (sz0_P w ht)) (sz12_P w ht) /\
     G.room3 (AF.rb3 (AF.rb3 b0 (sz0_P w ht)) (sz12_P w ht)) (sz12_P w ht)) /\
  (0 <= fv < 2 ^ 64 /\ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2.consts (h_mem h) fv) /\ fv = CA_av_buffer_default_free.
(* revision 3: the full precondition over fgb2_pre_okP3 *)
Definition fgb2_pre_fullP3 (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) : Prop :=
  fgb2_pre_okP3 h a /\
  let '(ctx, frame, cod, _, w, ht, _, _) := a in
  w * ht <= 2 ^ 24 /\ G.CBh h ctx /\ G.FBh h frame /\ in_img B (cod + 24) /\ ~ static_owned B (cod + 24) /\
  (forall x, g_cells2 ctx frame cod x -> ~ (ms_ctx B <= x < ms_ctx B + CTX_SIZE)) /\
  (res_ok (h_A h) b0 /\ G.room3 b0 (sz0_P w ht) /\ G.room3 (AF.rb3 b0 (sz0_P w ht)) (sz12_P w ht) /\
     G.room3 (AF.rb3 (AF.rb3 b0 (sz0_P w ht)) (sz12_P w ht)) (sz12_P w ht)) /\
  (0 <= fv < 2 ^ 64 /\ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2.consts (h_mem h) fv) /\ fv = CA_av_buffer_default_free.
Lemma fgb2_pre_fullP3_of : forall h a, fgb2_pre_fullP h a -> fgb2_pre_fullP3 h a.
Proof. intros h a (H1 & H2). exact (conj (fgb2_pre_okP3_of h a H1) H2). Qed.

(* [Gb2Chainr2.frame_ok] with the P linesizes *)
Definition frame_okP (h' : hstate) (frame w : Z) (pd1 pd2 pd3 pr1 pr2 pr3 : sptr) : Prop :=
  let P := ptr_addr (h_L h') in
  h8 h' frame (P pd1) /\ h8 h' (frame + 8) (P pd2) /\ h8 h' (frame + 16) (P pd3) /\
  (forall i, 0 <= i < 5 -> h8 h' (frame + 24 + 8 * i) 0) /\
  h4 h' (frame + 64) (GbFmt.ls0f pf w) /\ h4 h' (frame + 68) (GbFmt.ls12f pf w) /\ h4 h' (frame + 72) (GbFmt.ls12f pf w) /\
  (forall i, 0 <= i < 5 -> h4 h' (frame + 76 + 4 * i) 0) /\
  h8 h' (frame + 96) frame /\ h8 h' (frame + 184) (P pr1) /\ h8 h' (frame + 192) (P pr2) /\ h8 h' (frame + 200) (P pr3).
(* [Gb2Chainr2.fgb2_post] with the P sizes, pixel count and linesizes *)
Definition fgb2_postP (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) (h' : hstate) (r : Z) : Prop :=
  let '(ctx, frame, cod, cid, w, ht, alloc, maxp) := a in
  r = 0 /\ h8 h' ALLOC_PIXELS_G ((alloc + GbFmt.pixelsf pf w ht) mod 2 ^ 64) /\
  (exists pr1 pb1 pd1 pr2 pb2 pd2 pr3 pb3 pd3,
     G.new3 h h' pr1 pb1 pd1 (sz0_P w ht) /\ G.new3 h h' pr2 pb2 pd2 (sz12_P w ht) /\ G.new3 h h' pr3 pb3 pd3 (sz12_P w ht) /\
     G.buf3 h' pr1 pb1 pd1 (sz0_P w ht) /\ G.buf3 h' pr2 pb2 pd2 (sz12_P w ht) /\ G.buf3 h' pr3 pb3 pd3 (sz12_P w ht) /\
     frame_okP h' frame w pd1 pd2 pd3 pr1 pr2 pr3) /\
  (forall p n, In (p, n) (user_blocks (h_A h)) -> In (p, n) (user_blocks (h_A h')) /\ ptr_addr (h_L h') p = ptr_addr (h_L h) p) /\
  (forall x, 0 <= x < 2 ^ 64 -> ~ G.fgb2_wr frame x -> ~ G.exC h h' x ->
     mbyte zsegs (h_mem h') x = mbyte zsegs (h_mem h) x /\ (writable_at zsegs (h_mem h) x <-> writable_at zsegs (h_mem h') x)).
(* [Gb2Chainr2.fgb2_post_r] *)
Definition fgb2_post_rP (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) (h' : hstate) (r : Z) : Prop :=
  fgb2_postP h a h' r /\ let '(_, _, _, _, w, ht, _, _) := a in res_ok (h_A h') (rb_fgb2_P b0 w ht) /\
  exists l, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mchain (h_A h) l (h_A h') /\
            map snd l = [sz0_P w ht; 48; 24; sz12_P w ht; 48; 24; sz12_P w ht; 48; 24].
(* [FgbSok3.fgb2_post_b] *)
Definition fgb2_post_bP (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) (h' : hstate) (r : Z) : Prop :=
  fgb2_post_rP h a h' r /\ (exists vm', h_md h' = with_vmmaps vm' (h_md h)) /\
  let '(_, frame, _, _, _, _, _, _) := a in
  forall i, 0 <= i < 8 -> mbyte zsegs (h_mem h') (frame + 208 + i) = mbyte zsegs (h_mem h) (frame + 208 + i).
(* data[0] differs from data[1] and from data[2] (X3c widening; stated as [FgbG2d.planes_differ]) *)
Definition planes_differ01 (h' : hstate) (frame : Z) : Prop :=
  forall d0 d1, h8 h' frame d0 -> h8 h' (frame + 8) d1 -> 0 <= d0 < 2 ^ 64 -> 0 <= d1 < 2 ^ 64 -> d0 <> d1.
Definition planes_differ02 (h' : hstate) (frame : Z) : Prop :=
  forall d0 d2, h8 h' frame d0 -> h8 h' (frame + 16) d2 -> 0 <= d0 < 2 ^ 64 -> 0 <= d2 < 2 ^ 64 -> d0 <> d2.
(* [FgbG2d.fgb2_post_d] with the X3c clauses *)
Definition fgb2_post_dP (h : hstate) (a : Z * Z * Z * Z * Z * Z * Z * Z) (h' : hstate) (r : Z) : Prop :=
  fgb2_post_bP h a h' r /\ let '(_, frame, _, _, _, _, _, _) := a in
    planes_differ h' frame /\ planes_differ01 h' frame /\ planes_differ02 h' frame.
Variable stk : Z.
(* THE CONTRACT *)
Definition S_fgb2_okd_P : scontract (Z * Z * Z * Z * Z * Z * Z * Z) :=
  SC stk (fun a => let '(ctx, frame, _, _, _, _, _, _) := a in [ctx; frame])
     (fun _ a x => let '(ctx, frame, cod, _, _, _, _, _) := a in g_cells2 ctx frame cod x)
     fgb2_pre_fullP fgb2_post_dP s_noexit.
(* revision 3: the callback contract over fgb2_pre_fullP3 (a weaker precondition) *)
Definition S_fgb2_okd_P3 : scontract (Z * Z * Z * Z * Z * Z * Z * Z) :=
  SC stk (fun a => let '(ctx, frame, _, _, _, _, _, _) := a in [ctx; frame])
     (fun _ a x => let '(ctx, frame, cod, _, _, _, _, _) := a in g_cells2 ctx frame cod x)
     fgb2_pre_fullP3 fgb2_post_dP s_noexit.
End c.
End NativeWorldImage.
