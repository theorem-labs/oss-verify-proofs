(* SPDX-License-Identifier: MIT *)
(* FgbSokP_2: PROVED: sok_m2.
   Content: success chain: check_size2 and frame_props.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FgbSokP_2.v (logical
   NativeWorld.Exp.Ffgb3.FgbSokP_2); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/FgbSok411_2.v;
   generator chain: runs/ffgb-generic2/scripts/gen.py (HAND rewrites + SUBS, asserted).
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
(* Revision 3 (runs/sets-rev3, B068): call flags gfl in Harg.  Source runs/sets-rev3/ffgb3/src/ from the recorded edits
   runs/sets-rev3/ffgb3/scripts/edit_src.py over revision 2's source. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigS Require FgbProps2GS.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame Y216Nest Y216NestArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo FfgbSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec ZdenW.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbE FgbCall FgbEinval FgbCsNeg FgbUnref FgbProps FgbS FgbOkLem FgbProps2 FgbEinv4.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbSok.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbSokP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FgbSP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigG.Fg2ArG OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigG.SokDims.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbGenP.
Import ListNotations.
Open Scope Z_scope.

Module K := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbSokP.

Definition frM1 : list chunk := Eval vm_compute in r_chunks (nth 2 (ss_mem (bss M1)) sfr).
Lemma frM1_eq : r_chunks (nth 2 (ss_mem (bss M1)) sfr) = frM1. Proof. vm_compute. reflexivity. Qed.
Lemma frM1_has : In (mkChunk 104 (CVal 4 (K.negsh 200))) frM1 /\ In (mkChunk 108 (CVal 4 (K.negsh 201))) frM1 /\
  In (mkChunk 96 (CVal 8 (SOff 11 0))) frM1 /\ In (mkChunk 276 (CVal 4 (SOff 205 0))) frM1.
Proof. vm_compute. tauto. Qed.
Lemma frM1_cover : cover_ok frM1 fdef_wh2 = true. Proof. vm_compute. reflexivity. Qed.
(* the bytes ff_decode_frame_props does not write but whose chunks the re-entry drops (they overlap fp_drop) *)
Definition fp_keep0 : list chunk := [mkChunk 300 (CZero 4); mkChunk 312 (CZero 96); mkChunk 420 (CZero 4)].
Lemma frM1_keep : cover_ok frM1 fp_keep0 = true. Proof. vm_compute. reflexivity. Qed.
Lemma fp_keep0_lit : forallb lit_chunk fp_keep0 = true. Proof. vm_compute. reflexivity. Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma czero4_of : forall E m b off, fld4 m (b + off) 0 -> chunk_ok zsegs E m b (mkChunk off (CZero 4)).
Proof.
intros E m b off H i Hi. cbn [c_len c_val cv_len c_off] in Hi |- *. exists (Z_to_bv 8 0). split; [reflexivity|].
replace (b + off + i) with (b + off + Z.of_nat (Z.to_nat i)) by lia. rewrite (H (Z.to_nat i) ltac:(lia)).
unfold le_byte. rewrite Zmod_0_l, Z.shiftr_0_l, Zmod_0_l. reflexivity.
Qed.

Section c. Context {rc : RunCeil}.
(* a predicate that reads only memory below the ceiling, apart from errno and from the set X *)
Definition wst (P : hstate -> Prop) (X : Z -> Prop) : Prop :=
  forall h h', P h -> h_L h' = h_L h -> h_A h' = h_A h -> h_md h' = h_md h ->
    (forall a, 0 <= a < alloc_ceiling -> ~ (errno_addr B <= a < errno_addr B + 4) -> ~ X a ->
       mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a) -> P h'.
(* ff_decode_frame_props' precondition without its frame clauses (those come from the engine state) *)
Definition fp_ctx (h : hstate) (a : Z * Z * Z * Z) : Prop :=
  let '(c, f, avci, lpp) := a in
  IMG_RO FP_RO h /\
  (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) /\ c + 880 <= alloc_ceiling /\
  (AX_page_end <= f \/ 4096 <= f /\ f + 424 <= AX_page_ro) /\ f + 424 <= alloc_ceiling /\
  (AX_page_end <= avci \/ 4096 <= avci /\ avci + 64 <= AX_page_ro) /\ avci + 64 <= alloc_ceiling /\
  (AX_page_end <= lpp \/ 4096 <= lpp /\ lpp + 104 <= AX_page_ro) /\ lpp + 104 <= alloc_ceiling /\
  (c + 880 <= f \/ f + 424 <= c) /\ (c + 880 <= avci + 56 \/ avci + 64 <= c) /\ (c + 880 <= lpp \/ lpp + 104 <= c) /\
  (f + 424 <= avci + 56 \/ avci + 64 <= f) /\ (f + 424 <= lpp \/ lpp + 104 <= f) /\ (avci + 64 <= lpp \/ lpp + 104 <= avci + 56) /\
  h4 h (c + 12) 0 /\ h8 h (c + 16) FFGB_DECODER /\ h8 h (c + 40) avci /\ h4 h (c + 64) 0 /\ h8 h (c + 128) (2 ^ 32) /\
  h4 h (c + 784) 0 /\ h4 h (c + 856) 0 /\ (exists sdp, 0 <= sdp < 2 ^ 64 /\ h8 h (c + 776) sdp) /\
  h8 h (avci + 56) lpp /\ h4 h (lpp + 56) 0 /\
  (exists pf v1 v2 v3 v4 v5 v6 pts dur pfl, fp_vals h c lpp pf v1 v2 v3 v4 v5 v6 pts dur pfl).
Lemma fp_pre_of : forall h c f avci lpp, fp_ctx h (c, f, avci, lpp) ->
  (exists w ht, h4 h (f + 104) w /\ h4 h (f + 108) ht /\ 1 <= w < 2 ^ 31 /\ 1 <= ht < 2 ^ 31) ->
  (forall E, Forall (chunk_ok zsegs E (h_mem h) f) fdef_wh2) -> h8 h (f + 96) f ->
  (exists p n, In (p, n) (user_blocks (h_A h)) /\ ptr_addr (h_L h) p <= f /\ f + 424 <= ptr_addr (h_L h) p + n) ->
  (exists fl, 0 <= fl < 2 ^ 31 /\ h4 h (f + 276) fl) ->
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigS.FgbProps2GS.fp_pre2g h (c, f, avci, lpp).
Proof.
intros h c f avci lpp (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14 & X15 & X16 & X17 & X18 & X19 &
  X20 & X21 & X22 & X23 & X24 & X25 & X26) Y1 Y2 Y3 Y4 Y5.
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigS.FgbProps2GS.fp_pre2g. tauto.
Qed.
Lemma h4_keep : forall (X : Z -> Prop) h h' a v, 0 <= a -> a + 4 <= alloc_ceiling ->
  (forall i, 0 <= i < 4 -> ~ (errno_addr B <= a + i < errno_addr B + 4) /\ ~ X (a + i)) ->
  (forall a, 0 <= a < alloc_ceiling -> ~ (errno_addr B <= a < errno_addr B + 4) -> ~ X a -> mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a) ->
  h4 h a v -> h4 h' a v.
Proof.
intros X h h' a v H0 H1 HX E H. unfold h4, fld4 in *. intros k Hk. destruct (HX (Z.of_nat k) ltac:(lia)) as [N1 N2].
rewrite E by (try lia; exact N1 || exact N2). exact (H k Hk).
Qed.
Lemma h8_keep : forall (X : Z -> Prop) h h' a v, 0 <= a -> a + 8 <= alloc_ceiling ->
  (forall i, 0 <= i < 8 -> ~ (errno_addr B <= a + i < errno_addr B + 4) /\ ~ X (a + i)) ->
  (forall a, 0 <= a < alloc_ceiling -> ~ (errno_addr B <= a < errno_addr B + 4) -> ~ X a -> mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a) ->
  h8 h a v -> h8 h' a v.
Proof.
intros X h h' a v H0 H1 HX E H. unfold h8, fld8, word_mem in *. intros k Hk. destruct (HX (Z.of_nat k) ltac:(lia)) as [N1 N2].
rewrite E by (try lia; exact N1 || exact N2). exact (H k Hk).
Qed.
Lemma eimg : AX_page_ro <= errno_addr B /\ errno_addr B + 4 <= AX_page_end.
Proof.
assert (H : in_img B (errno_addr B + 3)) by (apply errno_img; lia).
assert (H0 : in_img B (errno_addr B)) by (apply errno_img; lia).
pose proof (img_rng _ H). pose proof (img_rng _ H0). lia.
Qed.
Lemma fp_ro_low : forall x, ro_cell FP_RO x -> AX_page_ro <= x /\ x + 1 <= AX_page_end /\ ~ (errno_addr B <= x < errno_addr B + 4).
Proof.
intros x Hx. apply ro_cell_in in Hx as (a & n & Hin & Hr).
assert (C : forallb (fun an => (AX_page_ro <=? fst an) && (fst an + snd an <=? AX_page_end) &&
   ((fst an + snd an <=? errno_addr B) || (errno_addr B + 4 <=? fst an))) FP_RO = true) by (vm_compute; reflexivity).
rewrite forallb_forall in C. specialize (C (a, n) Hin). cbn [fst snd] in C.
apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2]. apply Z.leb_le in C1. apply Z.leb_le in C2.
apply orb_prop in C3 as [C3|C3]; apply Z.leb_le in C3; lia.
Qed.
(* fp_ctx is stable under changes outside the frame and avctx+140 (FgbSok.W1) *)
Lemma fp_ctx_st : forall c f avci lpp, wst (fun h => fp_ctx h (c, f, avci, lpp)) (K.W1 c f).
Proof.
intros c f avci lpp h h' (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14 & X15 & H12 & H16 & H40 & H64 & H128 &
  H784 & H856 & (sdp & Hsdp & H776) & Hi56 & Hp56 & (pf & v1 & v2 & v3 & v4 & v5 & v6 & pts & dur & pfl & Hv)) _ _ _ E.
pose proof YM05.alloc_ceiling_val as ACV. pose proof eimg as EI.
destruct Hv as (V0 & V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & V9 & R).
unfold K.W1 in E.
assert (K4 : forall a v, 0 <= a /\ (AX_page_end <= a \/ a + 4 <= AX_page_ro) -> a + 4 <= alloc_ceiling -> ~ (c + 140 < a + 4 /\ a < c + 144) -> (a + 4 <= f \/ f + 424 <= a) -> h4 h a v -> h4 h' a v).
{ intros a v Ha1 Ha2 Hc Hf Hh. apply (h4_keep (K.W1 c f) h h' a v ltac:(lia) Ha2); [|exact E|exact Hh].
  intros i Hi. unfold K.W1. split; lia. }
assert (K8 : forall a v, 0 <= a /\ (AX_page_end <= a \/ a + 8 <= AX_page_ro) -> a + 8 <= alloc_ceiling -> ~ (c + 140 < a + 8 /\ a < c + 144) -> (a + 8 <= f \/ f + 424 <= a) -> h8 h a v -> h8 h' a v).
{ intros a v Ha1 Ha2 Hc Hf Hh. apply (h8_keep (K.W1 c f) h h' a v ltac:(lia) Ha2); [|exact E|exact Hh].
  intros i Hi. unfold K.W1. split; lia. }
refine (conj _ (conj X2 (conj X3 (conj X4 (conj X5 (conj X6 (conj X7 (conj X8 (conj X9 (conj X10 (conj X11 (conj X12 (conj X13 (conj X14 (conj X15 _)))))))))))))));
  [apply (img_ro_eq FP_RO h h'); [|exact X1]; intros x Hx; destruct (fp_ro_low x Hx) as (R1 & R2 & R3); apply E; [lia | exact R3 | unfold K.W1; lia]|].
split; [apply K4; [lia|lia|lia|lia|exact H12]|]. split; [apply K8; [lia|lia|lia|lia|exact H16]|].
split; [apply K8; [lia|lia|lia|lia|exact H40]|]. split; [apply K4; [lia|lia|lia|lia|exact H64]|].
split; [apply K8; [lia|lia|lia|lia|exact H128]|]. split; [apply K4; [lia|lia|lia|lia|exact H784]|].
split; [apply K4; [lia|lia|lia|lia|exact H856]|]. split; [exists sdp; split; [exact Hsdp | apply K8; [lia|lia|lia|lia|exact H776]]|].
split; [apply K8; [lia|lia|lia|lia|exact Hi56]|]. split; [apply K4; [lia|lia|lia|lia|exact Hp56]|].
exists pf, v1, v2, v3, v4, v5, v6, pts, dur, pfl.
split; [apply K4; [lia|lia|lia|lia|exact V0]|]. split; [apply K4; [lia|lia|lia|lia|exact V1]|].
split; [apply K4; [lia|lia|lia|lia|exact V2]|]. split; [apply K4; [lia|lia|lia|lia|exact V3]|].
split; [apply K4; [lia|lia|lia|lia|exact V4]|]. split; [apply K4; [lia|lia|lia|lia|exact V5]|].
split; [apply K4; [lia|lia|lia|lia|exact V6]|]. split; [apply K8; [lia|lia|lia|lia|exact V7]|].
split; [apply K8; [lia|lia|lia|lia|exact V8]|]. split; [apply K4; [lia|lia|lia|lia|exact V9]|]. exact R.
Qed.
(* fp_vals moves the same way (its cells are avctx / last_pkt_props cells outside W1) *)
Lemma fp_vals_st : forall c f lpp h h' pf v1 v2 v3 v4 v5 v6 pts dur pfl,
  (AX_page_end <= c \/ 4096 <= c /\ c + 880 <= AX_page_ro) -> c + 880 <= alloc_ceiling ->
  (AX_page_end <= lpp \/ 4096 <= lpp /\ lpp + 104 <= AX_page_ro) -> lpp + 104 <= alloc_ceiling ->
  (c + 880 <= f \/ f + 424 <= c) -> (f + 424 <= lpp \/ lpp + 104 <= f) -> (c + 880 <= lpp \/ lpp + 104 <= c) ->
  (forall a, 0 <= a < alloc_ceiling -> ~ (errno_addr B <= a < errno_addr B + 4) -> ~ K.W1 c f a ->
     mbyte zsegs (h_mem h') a = mbyte zsegs (h_mem h) a) ->
  fp_vals h c lpp pf v1 v2 v3 v4 v5 v6 pts dur pfl -> fp_vals h' c lpp pf v1 v2 v3 v4 v5 v6 pts dur pfl.
Proof.
intros c f lpp h h' pf v1 v2 v3 v4 v5 v6 pts dur pfl Hc0 Hc1 Hl0 Hl1 D1 D5 D3 E
  (V0 & V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & V9 & R).
pose proof YM05.alloc_ceiling_val as ACV. pose proof eimg as EI.
assert (K4 : forall a v, 0 <= a /\ (AX_page_end <= a \/ a + 4 <= AX_page_ro) -> a + 4 <= alloc_ceiling -> ~ (c + 140 < a + 4 /\ a < c + 144) -> (a + 4 <= f \/ f + 424 <= a) -> h4 h a v -> h4 h' a v).
{ intros a v Ha1 Ha2 Hc Hf Hh. apply (h4_keep (K.W1 c f) h h' a v ltac:(lia) Ha2); [|exact E|exact Hh].
  intros i Hi. unfold K.W1. split; lia. }
assert (K8 : forall a v, 0 <= a /\ (AX_page_end <= a \/ a + 8 <= AX_page_ro) -> a + 8 <= alloc_ceiling -> ~ (c + 140 < a + 8 /\ a < c + 144) -> (a + 8 <= f \/ f + 424 <= a) -> h8 h a v -> h8 h' a v).
{ intros a v Ha1 Ha2 Hc Hf Hh. apply (h8_keep (K.W1 c f) h h' a v ltac:(lia) Ha2); [|exact E|exact Hh].
  intros i Hi. unfold K.W1. split; lia. }
split; [apply K4; [lia|lia|lia|lia|exact V0]|]. split; [apply K4; [lia|lia|lia|lia|exact V1]|].
split; [apply K4; [lia|lia|lia|lia|exact V2]|]. split; [apply K4; [lia|lia|lia|lia|exact V3]|].
split; [apply K4; [lia|lia|lia|lia|exact V4]|]. split; [apply K4; [lia|lia|lia|lia|exact V5]|].
split; [apply K4; [lia|lia|lia|lia|exact V6]|]. split; [apply K8; [lia|lia|lia|lia|exact V7]|].
split; [apply K8; [lia|lia|lia|lia|exact V8]|]. split; [apply K4; [lia|lia|lia|lia|exact V9]|]. exact R.
Qed.

Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.

Section p.
Context {fx : FPState}.
Variables (L : layout) (A : astate) (regs : bvmap 5 word) (mem : word -> option byte) (md : Model).
Variables (c f w ht maxp avci lpp : Z) (CSstk GBstk : Z) (pt fl gfl : Z).
Hypothesis CS : s_holds API (S_check_size2_pos CSstk) FFGB_CHECK_SIZE2.
Hypothesis STK : 16 <= CSstk /\ 80 + CSstk <= GBstk /\ 96 <= GBstk.
Hypothesis Hfrm : frm_zero (@fp_csr fx).
(* revision 3: the call flags gfl are arbitrary (was 0); the proof reads only a0, a1 *)
Hypothesis Harg : arg_regs regs [c; f; gfl].
Hypothesis Hcp : call_pre_k B MR GBstk L A regs mem md.
Hypothesis Hpre : sok_preP (HS L A mem md) c f w ht maxp avci lpp pt fl.
Hypothesis FP : s_holds API OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigS.FgbProps2GS.S_frame_props_c2g FFGB_FRAME_PROPS.
Hypothesis STKP : 80 + FP_STK <= GBstk.

Local Notation s0s := (@K.s0s fx L A regs mem md).
Local Notation E0s := (@K.E0s fx regs w ht maxp pt fl).
Local Notation W1 := (K.W1 c f).
Local Notation Ex0 := K.Ex0.
Local Notation sp0 := (spZ regs).

(* ff_decode_frame_props' outputs, as re-entry atoms, in terms of the entry state's cells *)
Definition fp_atoms (E : env) : Prop :=
  exists pf v1 v2 v3 v4 v5 v6 pts dur pfl, fp_vals (HS L A mem md) c lpp pf v1 v2 v3 v4 v5 v6 pts dur pfl /\
    ew E 360 = Z_to_bv 64 pts /\ ew E 361 = Z_to_bv 64 (Z.lor fl (Z.land pfl 4)) /\ ew E 362 = Z_to_bv 64 v4 /\
    ew E 363 = Z_to_bv 64 v1 /\ ew E 364 = Z_to_bv 64 v2 /\ ew E 365 = Z_to_bv 64 v3 /\ ew E 366 = Z_to_bv 64 v5 /\
    ew E 367 = Z_to_bv 64 dur /\ ew E 368 = Z_to_bv 64 v6.

Theorem sok_m2 : forall Q,
  (forall E2 ms2, FI API s0s E0s 210 GBstk W1 Ex0 L A md E2 M2 ms2 -> (forall n, (n < 210)%nat -> ew E2 n = ew E0s n) ->
     fp_atoms E2 -> SR zsegs (mkCfg ms2 md) Q) ->
  SR zsegs (mkCfg (@K.ms0s _ fx regs mem) md) Q.
Proof.
intros Q K2.
pose proof Hpre as (Hro & Hfro & Hc0 & Hc1 & Hf0 & Hf1 & Ha0 & Ha1 & Hl0 & Hl1 & D1 & D2 & D3 & D4 & D5 & D6 &
  H12 & H16 & Hw4 & Hh4 & Hwh8 & Hcw4 & Hch4 & H136 & H408 & H536 & H720 & H792 & Rw & Rh & Rm & Hsz &
  H40 & H64 & H128 & H784 & H856 & Hsdp & Hi56 & Hp56 & Hvals & ((Hdf & Hd96) & H120 & H276 & Rpt & Rfl) & (pF & nF & HinF & HFb1 & HFb2) &
  (pC & nC & HinC & HCb1 & HCb2)).
destruct (K.sok_dims w ht maxp Rw Rh Rm Hsz) as (Rw' & Rh' & Rwh & Rfa); clear Rw Rh; rename Rw' into Rw; rename Rh' into Rh.
cbn [h_mem h_L h_A] in HinF, HFb1, HFb2, HinC, HCb1, HCb2.
pose proof Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & Hlast).
destruct STK as (S1 & S2 & S3).
pose proof YM05.alloc_ceiling_val as ACV. pose proof eimg as EIMG.
unfold FP_STK in STKP.
assert (Hfw : forall i, 0 <= i < 424 -> writable_at zsegs mem (f + i) /\ ~ owned B L A (f + i)).
{ intros i Hi. destruct (mr_blocks B MR LAWS L A mem md pF nF (f - ptr_addr L pF + i) HMR HinF ltac:(lia)) as ([bb Hb] & _ & _ & Hn).
  replace (ptr_addr L pF + (f - ptr_addr L pF + i)) with (f + i) in Hb, Hn by lia.
  split; [unfold writable_at, wview; rewrite Hb; discriminate | exact Hn]. }
assert (FWM : forall m md', MR L A m md' -> forall x, f <= x < f + 424 -> writable_at zsegs m x).
{ intros m md' HM x Hx. destruct (mr_blocks B MR LAWS L A m md' pF nF (x - ptr_addr L pF) HM HinF ltac:(lia)) as ([bb Hb] & _).
  replace (ptr_addr L pF + (x - ptr_addr L pF)) with x in Hb by lia. unfold writable_at, wview. rewrite Hb. discriminate. }
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) in Rsp.
assert (Ra0 : forall i v, nth_error [c; f; gfl] i = Some v -> (i < 8)%nat -> getr regs (Z_to_bv 5 (10 + Z.of_nat i)) = Z_to_bv 64 v)
  by exact Harg.
assert (B2 : base_val E0s (Some 2%nat) = sp0) by (cbn [base_val]; unfold K.E0s; rewrite h_ew_r by lia; reflexivity).
assert (W10 : ew E0s 10 = Z_to_bv 64 c) by (unfold K.E0s; rewrite h_ew_r by lia; exact (Ra0 0%nat c eq_refl ltac:(lia))).
assert (W11 : ew E0s 11 = Z_to_bv 64 f) by (unfold K.E0s; rewrite h_ew_r by lia; exact (Ra0 1%nat f eq_refl ltac:(lia))).
assert (B10 : base_val E0s (Some 10%nat) = c) by (cbn [base_val]; rewrite W10; apply U64e; lia).
assert (B11 : base_val E0s (Some 11%nat) = f) by (cbn [base_val]; rewrite W11; apply U64e; lia).
assert (X200 : ew E0s 200 = Z_to_bv 64 w) by (unfold K.E0s; exact (h_ew_x regs _ (K.xs0 w ht maxp pt fl) 0)).
assert (X201 : ew E0s 201 = Z_to_bv 64 ht) by (unfold K.E0s; exact (h_ew_x regs _ (K.xs0 w ht maxp pt fl) 1)).
assert (DLOW : FFGB_DECODER + 192 <= AX_page_end /\ FFGB_DESCP + 112 <= AX_page_end /\ AX_page_ro <= FFGB_DESCP /\ AX_page_ro <= FFGB_DECODER)
  by (unfold FFGB_DECODER, FFGB_DESCP, FFGB_DESC47; lia).
assert (Wrange1 : forall a, scratch_k B GBstk (s_regs s0s) a \/ W1 a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|Ha]; [unfold scratch_k in Ha; change (s_regs s0s) with regs in Ha; lia | unfold K.W1 in Ha; lia]).
assert (NSW : forall x, c + 12 <= x < c + 880 \/ f <= x < f + 424 -> ~ (errno_addr B <= x < errno_addr B + 4)) by (intros x Hx Hs; lia).
assert (WIN : forall E' S a, (forall n, (n < 210)%nat -> ew E' n = ew E0s n) -> skB S = K.SKS -> in_win E' S a -> sp0 - 96 <= a < sp0 \/ W1 a).
{ intros E' S a EA SK (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq as <- <- <- <- <-; cbn [base_val] in Ha; try lia.
  - rewrite EA in Ha by lia. change (bv_unsigned (ew E0s 2)) with (base_val E0s (Some 2%nat)) in Ha. rewrite B2 in Ha. lia.
  - rewrite EA in Ha by lia. change (bv_unsigned (ew E0s 10)) with (base_val E0s (Some 10%nat)) in Ha. rewrite B10 in Ha. right. unfold K.W1. lia.
  - rewrite EA in Ha by lia. change (bv_unsigned (ew E0s 11)) with (base_val E0s (Some 11%nat)) in Ha. rewrite B11 in Ha. right. unfold K.W1. lia. }
assert (WINS : forall a, sp0 - 96 <= a < sp0 \/ W1 a -> scratch_k B GBstk (s_regs s0s) a \/ W1 a).
{ intros a [Ha|Ha]; [left; unfold scratch_k; change (s_regs s0s) with regs; left; lia | right; exact Ha]. }
assert (Hcw : forall i, 12 <= i < 144 -> ~ owned B L A (c + i)).
{ intros i Hi. destruct (mr_blocks B MR LAWS L A mem md pC nC (c - ptr_addr L pC + i) HMR HinC ltac:(lia)) as (_ & _ & _ & Hn).
  replace (ptr_addr L pC + (c - ptr_addr L pC + i)) with (c + i) in Hn by lia. exact Hn. }
assert (WINO : forall a, sp0 - 96 <= a < sp0 \/ W1 a -> in_user L A a \/ ~ owned B L A a).
{ intros a [Ha|Ha]; right; [intros Ho; pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho); lia|].
  unfold K.W1 in Ha. destruct Ha as [Ha|Ha]; [replace a with (f + (a - f)) by lia; exact (proj2 (Hfw (a - f) ltac:(lia)))
    | replace a with (c + (a - c)) by lia; exact (Hcw (a - c) ltac:(lia))]. }
assert (LOW : forall E S ms, FI API s0s E0s 210 GBstk W1 Ex0 L A md E S ms -> forall a, 0 <= a < alloc_ceiling ->
  ~ (errno_addr B <= a < errno_addr B + 4) -> ~ W1 a ->
  mbyte zsegs (ms_mem ms) a = mbyte zsegs mem a /\ (writable_at zsegs mem a <-> writable_at zsegs (ms_mem ms) a)).
{ intros E S ms (_ & _ & _ & Ho & _) a Ha He Hw.
  apply (Ho a); [lia | unfold scratch_k; change (s_regs s0s) with regs; lia | exact Hw | exact (fun q => q)]. }
assert (CALLST : forall E S ms raz stk', FI API s0s E0s 210 GBstk W1 Ex0 L A md E S ms -> (forall n, (n < 210)%nat -> ew E n = ew E0s n) ->
  sr_get (ss_regs (bss S)) 1%bv = SLit raz -> sr_get (ss_regs (bss S)) 2%bv = SOff 2 (-80) -> sr_get (ss_regs (bss S)) 4%bv = SOff 4 0 ->
  ret_ok (Z_to_bv 64 raz) -> 0 <= stk' -> 80 + stk' <= GBstk ->
  getr (ms_regs ms) 1 = Z_to_bv 64 raz /\ spZ (ms_regs ms) = sp0 - 80 /\ call_pre_k B MR stk' L A (ms_regs ms) (ms_mem ms) md).
{ intros E S ms raz stk' HFI EA R1 R2 R4 Hrz Hs1 Hs2.
  pose proof HFI as (HS & _ & HMR' & _ & Hscr' & _).
  pose proof HS as ((HF & _) & _). pose proof (st_okF_regs_ok zsegs E _ ms HF) as R.
  change (sx_ss (bx_e S)) with (bss S) in R.
  assert (G1 : getr (ms_regs ms) 1%bv = Z_to_bv 64 raz) by (rewrite (R 1%bv), R1; reflexivity).
  assert (G2 : getr (ms_regs ms) 2%bv = Z_to_bv 64 (sp0 - 80)).
  { rewrite (R 2%bv), R2. cbn [sv_denot]. rewrite EA by lia.
    change (bv_unsigned (ew E0s 2)) with (base_val E0s (Some 2%nat)). rewrite B2. reflexivity. }
  assert (Hspm : spZ (ms_regs ms) = sp0 - 80) by (unfold spZ at 1; rewrite G2; apply U64e; lia).
  split; [exact G1|]. split; [exact Hspm|]. unfold call_pre_k. rewrite Hspm.
  refine (conj HMR' (conj HWF (conj Hbd (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))));
    [rewrite G1; exact Hrz | rewrite Zminus_mod, Hsp16; reflexivity | lia | lia | | | | ].
  - intros x Hx. apply Hscr'. unfold scratch_k. change (s_regs s0s) with regs. left. lia.
  - rewrite (R 4%bv), R4. rewrite denot_off0, EA by lia. unfold K.E0s. rewrite h_ew_r by lia. exact Htp.
  - intros x Hx. apply Hscr'. unfold scratch_k. right. exact Hx.
  - intros Hf'. rewrite (init_done_of_block A (pF, nF) HWF HinF) in Hf'. discriminate. }
assert (SUB : forall (rg : bvmap 5 word) stk' x, spZ rg = sp0 - 80 -> 0 <= stk' -> 80 + stk' <= GBstk ->
  scratch_k B stk' rg x -> scratch_k B GBstk (s_regs s0s) x).
{ intros rg stk' x Hs Hs1 Hs2 Hx. unfold scratch_k in Hx |- *. rewrite Hs in Hx. change (s_regs s0s) with regs. lia. }
assert (REGOUT : forall E' S, (forall n, (n < 210)%nat -> ew E' n = ew E0s n) -> skB S = K.SKS ->
  forall r o, In r (ss_mem (bss S)) -> r_lo r <= o < r_hi r ->
  0 <= base_val E' (r_base r) + o < 2 ^ 64 /\ ~ (errno_addr B <= base_val E' (r_base r) + o < errno_addr B + 4) /\
  (r_base r = Some 2%nat /\ base_val E' (r_base r) = sp0 /\ -96 <= o < 0 \/ base_val E' (r_base r) + o < alloc_ceiling) /\
  (r_base r = Some 11%nat /\ base_val E' (r_base r) = f \/ ~ (f <= base_val E' (r_base r) + o < f + 424))).
{ intros E' S EA SK r o Hr Ho. apply (in_map skel) in Hr. change (map skel (ss_mem (bss S))) with (skB S) in Hr. rewrite SK in Hr.
  assert (Bx2 : base_val E' (Some 2%nat) = sp0) by (cbn [base_val]; rewrite EA by lia; exact B2).
  assert (Bxc : base_val E' (Some 10%nat) = c) by (cbn [base_val]; rewrite EA by lia; exact B10).
  assert (Bxf : base_val E' (Some 11%nat) = f) by (cbn [base_val]; rewrite EA by lia; exact B11).
  unfold skel in Hr.
  destruct Hr as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq as Hb Hlo Hhi _ _; rewrite <- Hlo, <- Hhi in Ho; rewrite <- Hb;
    rewrite ?Bx2, ?Bxc, ?Bxf; cbn [base_val].
  - destruct ERRNO_LOW. split; [lia|]. split; [lia|]. split; [left; tauto | right; lia].
  - pose proof (NSW (c + o) ltac:(lia)). split; [lia|]. split; [exact H|]. split; [right; lia | right; lia].
  - pose proof (NSW (f + o) ltac:(lia)). split; [lia|]. split; [exact H|]. split; [right; lia | left; tauto].
  - destruct (ffgb_ro_lowP o ltac:(apply ro_cell_in; exists FFGB_DECODER, 192; split; [right; left; reflexivity | lia])) as [Q1 Q2].
    split; [lia|]. split; [rewrite Z.add_0_l; exact Q2|]. split; [right; lia | right; lia].
  - destruct (ffgb_ro_lowP o ltac:(apply ro_cell_in; exists FFGB_DESCP, 112; split; [left; reflexivity | lia])) as [Q1 Q2].
    split; [lia|]. split; [rewrite Z.add_0_l; exact Q2|]. split; [right; lia | right; lia]. }
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
(* ===== the first part ===== *)
apply (K.sok_m1 API AX ERRNO_LOW L A regs mem md c f w ht maxp avci lpp CSstk GBstk pt fl gfl CS (conj S1 (conj S2 S3)) Hfrm Harg Hcp Hpre).
intros E1 ms1 HFI1 EA1.
destruct (CALLST E1 M1 ms1 (FG + 404) FP_STK HFI1 EA1 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(unfold FP_STK; lia) ltac:(unfold FP_STK; lia)) as (G1 & Hspm1 & Hcp1).
pose proof HFI1 as (HS1 & _ & _ & _ & Hscr1 & HW1 & _). pose proof HS1 as ((HF1 & _) & _). pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as R1.
pose proof HF1 as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
assert (U200 : u E1 200 = w) by (unfold u; rewrite EA1 by lia; rewrite X200; apply U64e; lia).
assert (U201 : u E1 201 = ht) by (unfold u; rewrite EA1 by lia; rewrite X201; apply U64e; lia).
assert (Bf1 : base_val E1 (Some 11%nat) = f) by (cbn [base_val]; rewrite EA1 by lia; exact B11).
(* the frame chunks at M1 *)
assert (CF1 : Forall (chunk_ok zsegs E1 (ms_mem ms1) f) frM1).
{ assert (Hn : nth_error (ss_mem (bss M1)) 2 = Some (nth 2 (ss_mem (bss M1)) sfr)) by (vm_compute; reflexivity).
  destruct (mem_ok_region zsegs E1 (ms_mem ms1) _ _ HM1 (nth_error_In _ _ Hn)) as (_ & _ & _ & Hc).
  replace (r_base (nth 2 (ss_mem (bss M1)) sfr)) with (Some 11%nat) in Hc by (vm_compute; reflexivity).
  rewrite Bf1, frM1_eq in Hc. exact Hc. }
assert (CF1' : forall ch, In ch frM1 -> chunk_ok zsegs E1 (ms_mem ms1) f ch) by (rewrite Forall_forall in CF1; exact CF1).
destruct frM1_has as (I104 & I108 & I96 & I276).
assert (F104 : fld4 (ms_mem ms1) (f + 104) w).
{ apply (chunk_fld4 E1 (ms_mem ms1) f 104 (K.negsh 200) w); [lia | exact (K.negsh_denot E1 200 w U200 Rw) | exact (CF1' _ I104)]. }
assert (F108 : fld4 (ms_mem ms1) (f + 108) ht).
{ apply (chunk_fld4 E1 (ms_mem ms1) f 108 (K.negsh 201) ht); [lia | exact (K.negsh_denot E1 201 ht U201 Rh) | exact (CF1' _ I108)]. }
assert (F96 : fld8 (ms_mem ms1) (f + 96) f).
{ apply (chunk_fld8 E1 (ms_mem ms1) f 96 (SOff 11 0) f); [lia | rewrite denot_off0, EA1 by lia; exact W11 | exact (CF1' _ I96)]. }
(* the context part of ff_decode_frame_props' precondition, moved from the entry *)
assert (LOW1 : forall a, 0 <= a < alloc_ceiling -> ~ (errno_addr B <= a < errno_addr B + 4) -> ~ W1 a ->
  mbyte zsegs (h_mem (HS L A (ms_mem ms1) md)) a = mbyte zsegs (h_mem (HS L A mem md)) a)
  by (intros a Ha He Hw; exact (proj1 (LOW E1 M1 ms1 HFI1 a Ha He Hw))).
assert (CTX0 : fp_ctx (HS L A mem md) (c, f, avci, lpp)).
{ refine (conj Hfro (conj Hc0 (conj Hc1 (conj Hf0 (conj Hf1 (conj Ha0 (conj Ha1 (conj Hl0 (conj Hl1 (conj D1 (conj D2 (conj D3 (conj D4 (conj D5 (conj D6 _))))))))))))))).
  exact (conj H12 (conj H16 (conj H40 (conj H64 (conj H128 (conj H784 (conj H856 (conj Hsdp (conj Hi56 (conj Hp56 Hvals)))))))))). }
pose proof (fp_ctx_st c f avci lpp (HS L A mem md) (HS L A (ms_mem ms1) md) CTX0 eq_refl eq_refl eq_refl LOW1) as CTX1.
assert (X205 : ew E0s 205 = Z_to_bv 64 fl) by (unfold K.E0s; exact (h_ew_x regs _ (K.xs0 w ht maxp pt fl) 5)).
assert (F276 : fld4 (ms_mem ms1) (f + 276) fl).
{ apply (chunk_fld4 E1 (ms_mem ms1) f 276 (SOff 205 0) fl); [lia | rewrite denot_off0, EA1 by lia; exact X205 | exact (CF1' _ I276)]. }
assert (FPPRE : OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigS.FgbProps2GS.fp_pre2g (HS L A (ms_mem ms1) md) (c, f, avci, lpp)).
{ apply fp_pre_of; [exact CTX1| | |exact F96| |exists fl; split; [exact Rfl | exact F276]].
  - exists w, ht. split; [exact F104|]. split; [exact F108|]. split; lia.
  - intros E. exact (cover_chunks E1 E (ms_mem ms1) f _ fdef_wh2 frM1_cover CF1).
  - exists pF, nF. split; [exact HinF|]. split; [exact HFb1 | exact HFb2]. }
assert (FNS : forall x, f <= x < f + 424 -> ~ scratch_k B FP_STK (ms_regs ms1) x).
{ intros x Hx. unfold scratch_k, FP_STK. rewrite Hspm1. intros [Hs|Hs]; lia. }
(* ===== the ff_decode_frame_props call ===== *)
apply (FI_call_scr API s0s E0s 210 GBstk W1 Ex0 Wrange1 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigS.FgbProps2GS.S_frame_props_c2g FFGB_FRAME_PROPS (c, f, avci, lpp)
  L A md E1 M1 ms1 (FG + 404) 328%nat scsP [] [] _ FP); cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigS.FgbProps2GS.S_frame_props_c2g].
- intros ? ? ? [].
- exact HFI1.
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- lia.
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- exact G1.
- exact Hcp1.
- intros i v Hn Hi. destruct i as [|[|i]]; cbn [nth_error] in Hn; [| | destruct i; discriminate Hn];
    injection Hn as <-; match goal with |- getr _ ?r = _ => rewrite (R1 r) end.
  + replace (sr_get _ _) with (SOff 10 0) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. exact W10.
  + replace (sr_get _ _) with (SOff 11 0) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. exact W11.
- exact FPPRE.
- intros x [].
- intros x Hx. exact (SUB (ms_regs ms1) FP_STK x Hspm1 ltac:(unfold FP_STK; lia) ltac:(unfold FP_STK; lia) Hx).
- intros L2 A2 regs2 mem2 md2 h2 HMR2 OL OA Omd Om Hrt Hscr2.
  destruct Hrt as (Hr0 & (SL & SA & Smd & Smem) & Hpost). cbn [h_L h_A h_md h_mem] in SL, SA, Smd, Smem.
  assert (EL : L2 = L) by congruence. assert (EA2' : A2 = A) by congruence. assert (Emd : md2 = md) by congruence.
  rewrite EL, EA2', Emd in HMR2. subst L2 A2 md2.
  destruct Hpost as (pf & v1 & v2 & v3 & v4 & v5 & v6 & pts & dur & pfl & fl' & Hv1 & Rfl' & H276' & P116 & P124 & P136 & P276 & P280 & P284 & P288 &
    P292 & P296 & P408 & P416 & P132).
  pose proof Hv1 as (Vpf & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rpf & R1' & R2' & R3' & R4' & R5' & R6' & Rpts & Rdur & Rpfl).
  (* pf = Params.FMT: two readings of avctx+136 *)
  assert (H136' : h4 (HS L A (ms_mem ms1) md) (c + 136) Params.FMT).
  { apply (h4_keep W1 (HS L A mem md) (HS L A (ms_mem ms1) md) (c + 136) Params.FMT ltac:(lia) ltac:(lia)); [| exact LOW1 | exact H136].
    intros i Hi. unfold K.W1. split; lia. }
  assert (Epf : pf = Params.FMT) by exact (h4_inj (HS L A (ms_mem ms1) md) (c + 136) pf Params.FMT Vpf H136' ltac:(lia) ltac:(lia)). subst pf.
  assert (Efl : fl' = fl) by exact (h4_inj (HS L A (ms_mem ms1) md) (f + 276) fl' fl H276' F276 ltac:(lia) ltac:(lia)). subst fl'.
  assert (LF : 0 <= Z.lor fl (Z.land pfl 4) < 2 ^ 32)
    by (destruct (land4_cases pfl ltac:(lia)) as [Ql|Ql]; rewrite Ql; [rewrite Z.lor_0_r; lia | pose proof (lor4_range fl Rfl); lia]).
  (* the frame bytes: mem2 agrees with h2 there (not the callee's scratch) *)
  assert (OM : forall x, f <= x < f + 424 -> mbyte zsegs mem2 x = mbyte zsegs (h_mem h2) x).
  { intros x Hx. symmetry. exact (proj1 (Om x ltac:(lia) (FNS x Hx))). }
  assert (M4 : forall off v, 0 <= off -> off + 4 <= 424 -> h4 h2 (f + off) v -> fld4 mem2 (f + off) v).
  { intros off v H0 H1 H k Hk. rewrite OM by lia. exact (H k Hk). }
  assert (M8 : forall off v, 0 <= off -> off + 8 <= 424 -> h8 h2 (f + off) v -> fld8 mem2 (f + off) v).
  { intros off v H0 H1 H k Hk. rewrite OM by lia. exact (H k Hk). }
  exists (fun n => match n with 0%nat => Z_to_bv 64 pts | 1%nat => Z_to_bv 64 (Z.lor fl (Z.land pfl 4)) | 2%nat => Z_to_bv 64 v4
    | 3%nat => Z_to_bv 64 v1 | 4%nat => Z_to_bv 64 v2 | 5%nat => Z_to_bv 64 v3 | 6%nat => Z_to_bv 64 v5
    | 7%nat => Z_to_bv 64 dur | 8%nat => Z_to_bv 64 v6 | _ => Z_to_bv 64 0 end).
  split; [|split; [|split]].
  + intros x Hx Hn Hw' Hex. split; [exact Hex|]. apply Smem; [exact Hx|]. intros Hc. apply Hw'. unfold K.W1, fp_cells in *. lia.
  + intros x Hx Hn. assert (Hr : 0 <= x < 2 ^ 64) by (apply Wrange1; exact Hx).
    destruct (zdec_e f x (f + 424)) as [Hi|Hi].
    * apply (proj2 (proj2 (Om x Hr Hn))). exact (FWM mem2 md HMR2 x Hi).
    * assert (Hc : ~ fp_cells f x) by (unfold fp_cells; lia).
      apply (proj1 (proj2 (Smem x Hr Hc))).
      destruct Hx as [Hx|Hx]; [exact (Hscr1 x Hx) | exact (HW1 x Hx)].
  + assert (CB : combine (map skel (ss_mem (bss M1))) scsP = combine K.SKS scsP) by (vm_compute; reflexivity).
    assert (CS' : forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss M1)) scsP) ->
      In ((r_base r, r_lo r, r_hi r, r_wlo r, r_whi r), (dr, ad)) (combine K.SKS scsP))
      by (intros r dr ad H; rewrite <- CB; exact (in_combine_skel _ _ r _ H)).
    unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
    * intros r dr ad Hin o Ho Hd. pose proof (in_combine_l _ _ _ _ Hin) as Hr.
      destruct (REGOUT E1 M1 EA1 ltac:(vm_compute; reflexivity) r o Hr Ho) as (Q0 & Q1 & Q2 & Q3).
      pose proof (CS' r dr ad Hin) as Hq.
      assert (Hns : ~ scratch_k B FP_STK (ms_regs ms1) (base_val E1 (r_base r) + o)).
      { unfold scratch_k, FP_STK. rewrite Hspm1. intros [Hs|Hs]; [|exact (Q1 Hs)].
        destruct Q2 as [(Qb & Qv & Qo)|Q2]; [|lia]. rewrite Qv in Hs.
        rewrite Qb in Hq.
        destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq; intros; try discriminate; subst dr.
        cbn in Hd. destruct ((-96 <=? o) && (o <? -80)) eqn:Eo; [discriminate Hd|].
        apply andb_false_iff in Eo as [Eo|Eo]; [apply Z.leb_gt in Eo | apply Z.ltb_ge in Eo]; lia. }
      assert (Hnc : ~ fp_cells f (base_val E1 (r_base r) + o)).
      { destruct Q3 as [(Qb & Qv)|Q3]; [|unfold fp_cells; lia]. rewrite Qv. rewrite Qb in Hq.
        destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq; intros; try discriminate; subst dr.
        intros Hc. unfold fp_cells in Hc.
        assert (Hx : indrop fp_drop o = true).
        { unfold indrop. apply existsb_exists.
          destruct Hc as [Hc|[Hc|[Hc|Hc]]];
            [exists (116, 120) | exists (124, 144) | exists (276, 300) | exists (408, 420)];
            (split; [cbn; tauto | cbn [fst snd]; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia]). }
        congruence. }
      destruct (Om _ Q0 Hns) as [O1 O2]. destruct (Smem _ Q0 Hnc) as [S3' S4'].
      split; [congruence|]. rewrite S4'. exact O2.
    * intros r dr ad Hin o Ho Hd. pose proof (in_combine_l _ _ _ _ Hin) as Hr. pose proof (CS' r dr ad Hin) as Hq.
      destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq; intros; subst dr; try discriminate Hd.
      -- repeat match goal with H : _ = r_base r |- _ => rewrite <- H in *; clear H | H : _ = r_wlo r |- _ => rewrite <- H in *; clear H
           | H : _ = r_whi r |- _ => rewrite <- H in *; clear H end.
         apply Hscr2. unfold scratch_k, FP_STK. rewrite Hspm1. left. cbn [base_val]. rewrite EA1 by lia.
         change (bv_unsigned (ew E0s 2)) with (base_val E0s (Some 2%nat)). rewrite B2.
         cbn in Hd. destruct ((-96 <=? o) && (o <? -80)) eqn:Eo; [|discriminate Hd].
         apply andb_true_iff in Eo as [Eo1 Eo2]. apply Z.leb_le in Eo1. apply Z.ltb_lt in Eo2. lia.
      -- repeat match goal with H : _ = r_base r |- _ => rewrite <- H in *; clear H | H : _ = r_wlo r |- _ => rewrite <- H in *; clear H
           | H : _ = r_whi r |- _ => rewrite <- H in *; clear H end.
         rewrite Bf1. apply (FWM mem2 md HMR2). lia.
    * intros r dr ad Hin. pose proof (CS' r dr ad Hin) as Hq.
      destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq; intros; subst ad; try exact (Forall_nil _).
      repeat match goal with H : _ = r_base r |- _ => rewrite <- H in *; clear H end.
      rewrite Bf1.
      set (E2 := env_post E1 328 regs2 _).
      (* the kept zero bytes: unchanged from the call state, literal there *)
      assert (KEEP : Forall (chunk_ok zsegs E2 mem2 f) fp_keep0).
      { pose proof (cover_chunks E1 E1 (ms_mem ms1) f _ fp_keep0 frM1_keep CF1) as Hk.
        rewrite Forall_forall in Hk |- *. intros ch Hch.
        pose proof fp_keep0_lit as Lk. rewrite forallb_forall in Lk.
        apply (chunk_ok_move E1 E2 (ms_mem ms1) mem2 f ch (Lk ch Hch)); [|exact (Hk ch Hch)].
        intros i Hi. cbn in Hch.
        assert (Rg : 300 <= c_off ch + i < 304 \/ 312 <= c_off ch + i < 408 \/ 420 <= c_off ch + i < 424)
          by (destruct Hch as [<-|[<-|[<-|[]]]]; cbn in Hi |- *; lia).
        rewrite OM by lia. apply (proj1 (Smem (f + c_off ch + i) ltac:(lia) ltac:(unfold fp_cells; lia))). }
      rewrite Forall_forall in KEEP.
      pose proof (env_post_x E1 328 regs2) as EX0.
      unfold fp_add.
      constructor; [apply chunk4_lit; [lia | apply M4; [lia | lia | exact P116]]|].
      constructor; [apply chunk8_lit; [lia | apply M8; [lia | lia | exact P124]]|].
      constructor; [apply (chunk8_ok E2 mem2 f 136 360 pts); [lia | exact (EX0 _ 0%nat) | apply M8; [lia | lia | exact P136]]|].
      constructor; [apply (chunk4_ok E2 mem2 f 276 361 (Z.lor fl (Z.land pfl 4))); [exact LF | exact (EX0 _ 1%nat) | apply M4; [lia | lia | exact P276]]|].
      constructor; [apply (chunk4_ok E2 mem2 f 280 362 v4); [lia | exact (EX0 _ 2%nat) | apply M4; [lia | lia | exact P280]]|].
      constructor; [apply (chunk4_ok E2 mem2 f 284 363 v1); [lia | exact (EX0 _ 3%nat) | apply M4; [lia | lia | exact P284]]|].
      constructor; [apply (chunk4_ok E2 mem2 f 288 364 v2); [lia | exact (EX0 _ 4%nat) | apply M4; [lia | lia | exact P288]]|].
      constructor; [apply (chunk4_ok E2 mem2 f 292 365 v3); [lia | exact (EX0 _ 5%nat) | apply M4; [lia | lia | exact P292]]|].
      constructor; [apply (chunk4_ok E2 mem2 f 296 366 v5); [lia | exact (EX0 _ 6%nat) | apply M4; [lia | lia | exact P296]]|].
      constructor; [apply KEEP; cbn; tauto|].
      constructor; [apply KEEP; cbn; tauto|].
      constructor; [apply (chunk8_ok E2 mem2 f 408 367 dur); [lia | exact (EX0 _ 7%nat) | apply M8; [lia | lia | exact P408]]|].
      constructor; [apply (chunk4_ok E2 mem2 f 416 368 v6); [lia | exact (EX0 _ 8%nat) | apply M4; [lia | lia | exact P416]]|].
      constructor; [apply KEEP; cbn; tauto|].
      constructor; [apply czero4_of; apply M4; [lia | lia | exact P132]|].
      constructor.
    * constructor.
    * exact I.
    * intros r y _ [].
    * exact I.
  + intros ms2 HFI2. rewrite SL, SA, Smd in HFI2. rewrite Smd.
    set (E2 := env_post E1 328 regs2 _) in *.
    assert (EA2 : forall n, (n < 210)%nat -> ew E2 n = ew E0s n)
      by (intros n Hn; unfold E2; rewrite (proj1 (env_post_agree E1 328 regs2 _) n ltac:(lia)); apply EA1; exact Hn).
    assert (ATM : fp_atoms E2).
    { exists Params.FMT, v1, v2, v3, v4, v5, v6, pts, dur, pfl. split.
      - apply (fp_vals_st c f lpp (HS L A (ms_mem ms1) md) (HS L A mem md)); try assumption.
        intros a Ha He Hw. symmetry. exact (LOW1 a Ha He Hw).
      - pose proof (env_post_x E1 328 regs2) as EX0.
        refine (conj (EX0 _ 0%nat) (conj (EX0 _ 1%nat) (conj (EX0 _ 2%nat) (conj (EX0 _ 3%nat) (conj (EX0 _ 4%nat)
          (conj (EX0 _ 5%nat) (conj (EX0 _ 6%nat) (conj (EX0 _ 7%nat) (EX0 _ 8%nat))))))))). }
    change (post_bx M1 (FG + 404) 328 scsP [] []) with Q2 in HFI2.
    apply (FI_add_cond API s0s E0s 210 GBstk W1 Ex0 L A md E2 Q2 ms2 BC_GE (SOff 338 0) (SLit 0)) in HFI2.
    2:{ rewrite denot_off0. change 338%nat with (328 + 10)%nat. unfold E2. rewrite env_post_reg by lia.
        cbn [branch_taken]. unfold bv_lts.
        assert (G0 : getr regs2 (Z_to_bv 5 (Z.of_nat 10)) = Z_to_bv 64 0) by (apply bv_eq; transitivity 0; [exact Hr0 | reflexivity]).
        rewrite G0. vm_compute. reflexivity. }
    change (add_condB Q2 (mkAC BC_GE (SOff 338 0) (SLit 0))) with Q2c in HFI2.
    (* ===== segment 2: the sw_pix_fmt store, to the get_buffer2 call ===== *)
    assert (Wdec1 : forall a, W1 a \/ ~ W1 a) by (intros a; unfold K.W1; lia).
    apply (FI_seg API AX sgtbl sgtbl_ok_z s0s E0s 210 GBstk W1 Ex0 Wdec1 Wrange1 L A md E2 Q2c ms2 M2 300 [FGB2] 6 _ HFI2 m2_eq
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    * intros a Ha. apply WINS. exact (WIN E2 Q2c a EA2 ltac:(vm_compute; reflexivity) Ha).
    * intros a Ha. apply WINO. exact (WIN E2 Q2c a EA2 ltac:(vm_compute; reflexivity) Ha).
    * exact Hh0.
    * exact Hlz.
    * intros E3 ms3 HFI3 HA3.
      assert (EA23 : forall n, (n < 369)%nat -> ew E3 n = ew E2 n) by (intros n Hn; apply (proj1 HA3); vm_compute; lia).
      apply (K2 E3 ms3 HFI3).
      -- intros n Hn. rewrite EA23 by lia. exact (EA2 n Hn).
      -- destruct ATM as (a1 & a2 & a3 & a4 & a5 & a6 & a7 & a8 & a9 & a10 & Hv & T0 & T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8).
         exists a1, a2, a3, a4, a5, a6, a7, a8, a9, a10. split; [exact Hv|].
         rewrite !EA23 by lia. exact (conj T0 (conj T1 (conj T2 (conj T3 (conj T4 (conj T5 (conj T6 (conj T7 T8)))))))).
Qed.
End p.
End c.
End NativeWorldImage.
