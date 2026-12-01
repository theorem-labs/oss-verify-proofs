(* SPDX-License-Identifier: MIT *)
(* Fg2OkP_1: PROVED: fg2_to_call1.
   Content: fuzz_get_buffer2 from the entry of S_fgb2_okd_P to the first av_buffer_allocz call.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/Fg2OkP_1.v (logical
   NativeWorld.Exp.Ffgb3.Fg2OkP_1); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/Fg2Ok411_1.v;
   generator chain: runs/x3-generic-chain/togen.py (CLJR Gb411 text renamed onto the R210 image by runs/r210-getbuffer), runs/x3b-wider-record (vertical chroma shift, hand edits listed in its PROGRESS.md), byte-identical through runs/ffgb-generic2/scripts/gen_x3c.py (planes_differ01/02 widening).
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
(* Revision 3 (runs/sets-rev3, B068): runs over fgb2_pre_fullP3; pre_facts derives the frame endpoint from the frame block below the allocator ceiling.  Source runs/sets-rev3/ffgb3/src/ from the recorded edits
   runs/sets-rev3/ffgb3/scripts/edit_src.py over revision 2's source. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2SpecN AbSpec Gb2Eng.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.DescFactsP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbSegUn.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Y216NestArith.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2EngP Fg2EngHP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2ArP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP Fg2KitP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Params.
Import ListNotations.
Open Scope Z_scope.

Module G := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2.
Module DF := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.DescFactsP.
Module CK := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.CallKit.

(* fuzz_get_buffer2's stack bound (= FfgbCodec4.FSTK = 176 + Bz2.BZ_STACK) *)
Definition FSTK : Z := 8544.

(** literal facts *)
Lemma lits : ALLOC_PIXELS_G = CA_alloc_pixels /\ MAX_ALLOC_PIXELS_G = CA_alloc_pixels + 8 /\ CA_max_alloc_pixels = CA_alloc_pixels + 8 /\
  PIXDESC = PIXDESC /\ AL_JT = AL_JT /\ FGB2 = CA_fgb2 /\ FG2_STK0 = 240.
Proof. repeat split; reflexivity. Qed.
Lemma img_lits : AX_page_ro <= CA_alloc_pixels /\ CA_alloc_pixels + 16 <= AX_page_end /\
  AX_page_ro <= PIXDESC /\ PIXDESC + 112 <= AX_page_end /\
  AX_page_ro <= AL_JT /\ AL_JT + 4 <= AX_page_end /\ AX_page_end <= CEIL_MIN /\
  (CA_alloc_pixels + 16 <= PIXDESC \/ PIXDESC + 112 <= CA_alloc_pixels) /\
  (CA_alloc_pixels + 16 <= AL_JT \/ AL_JT + 4 <= CA_alloc_pixels) /\
  (AL_JT + 4 <= PIXDESC \/ PIXDESC + 112 <= AL_JT).
Proof. repeat split; try lia. Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

(** the engine segments, restated over the image's segments *)
Lemma l0_ex : exploreB zsegs ztbl 2000 ST0 8 hs0 = Some [Q0]. Proof. vm_compute. reflexivity. Qed.
Lemma l1_ex : exploreB zsegs ztbl 2000 ST1 8 hs1 = Some [Q1]. Proof. vm_compute. reflexivity. Qed.
Lemma l2_ex : exploreB zsegs ztbl 2000 SA_STOPS 8 hs2 = Some [HF; HB1]. Proof. vm_compute. reflexivity. Qed.

Lemma img_in : forall a, AX_page_ro <= a < AX_page_end -> in_img B a.
Proof. intros a Ha. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1. lia. Qed.
Lemma img_low : forall a, in_img B a -> AX_page_ro <= a < AX_page_end.
Proof. intros a Ha. pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img_img1 a Ha) as Q. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1 in Q. exact Q. Qed.
Lemma desc_some : forall i, 0 <= i < 112 -> img_byte zsegs (PIXDESC + i) <> None.
Proof.
assert (C : forallb (fun k => match img_byte zsegs (PIXDESC + Z.of_nat k) with Some _ => true | None => false end) (seq 0 112) = true)
  by (vm_compute; reflexivity).
intros i Hi. rewrite forallb_forall in C. specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
destruct (img_byte zsegs (PIXDESC + i)); [discriminate | discriminate C].
Qed.
Lemma jt_some : forall i, 0 <= i < 4 -> img_byte zsegs (AL_JT + i) <> None.
Proof.
assert (C : forallb (fun k => match img_byte zsegs (AL_JT + Z.of_nat k) with Some _ => true | None => false end) (seq 0 4) = true)
  by (vm_compute; reflexivity).
intros i Hi. rewrite forallb_forall in C. specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
destruct (img_byte zsegs (AL_JT + i)); [discriminate | discriminate C].
Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Hypothesis ALLOC_img : forall i, 0 <= i < 16 -> in_img B (ALLOC_PIXELS_G + i).
Hypothesis ALLOC_ctx : forall i, 0 <= i < 16 -> ~ (ms_ctx B <= ALLOC_PIXELS_G + i < ms_ctx B + CTX_SIZE).
Hypothesis ALLOC_static : forall i, 0 <= i < 16 -> ~ static_owned B (ALLOC_PIXELS_G + i).
Hypothesis ERRNO_blk : forall L A m md p n i, aa_MR API L A m md -> In (p, n) (user_blocks A) -> 0 <= i < n ->
  ~ (errno_addr B <= ptr_addr L p + i < errno_addr B + 4).
Variable b0 : rbound.
Variables (s0 : fstate) (ctx frame cod cid w ht alloc maxp : Z).
Hypothesis Habi : abi_pre API s0 FSTK [ctx; frame].
Hypothesis Hfp : forall x, g_cells2 ctx frame cod x -> ~ scratch_k B FSTK (s_regs s0) x.
Hypothesis Hpre : fgb2_pre_fullP3 (AL_PREP PIXDESC AL_JT) b0 CA_av_buffer_default_free (hs s0) (ctx, frame, cod, cid, w, ht, alloc, maxp).

Definition xs0 : nat -> word := fun n => match n with
  | 0%nat => Z_to_bv 64 cod | 2%nat => Z_to_bv 64 w | 3%nat => Z_to_bv 64 ht | 4%nat => Z_to_bv 64 alloc | 5%nat => Z_to_bv 64 maxp
  | _ => Z_to_bv 64 0 end.
Definition E0 : env := h_env (s_regs s0) (@fp_regs (s_fx s0)) xs0.
Definition Wg (a : Z) : Prop := frame <= a < frame + 104 \/ frame + 184 <= a < frame + 208 \/ ALLOC_PIXELS_G <= a < ALLOC_PIXELS_G + 8.
Definition in_entry_blk (a : Z) : Prop := exists p n, In (p, n) (user_blocks (s_A s0)) /\ in_rng (s_L s0) p n a.
Definition Exg (_ : layout) (_ : astate) (a : Z) : Prop :=
  (0 <= a < alloc_ceiling /\ ~ in_img B a /\ ~ in_entry_blk a) \/ static_owned B a \/ (ms_ctx B <= a < ms_ctx B + CTX_SIZE).
Definition ms0 : machine_state := @mkst (s_fx s0) (s_regs s0) (Z_to_bv 64 FGB2) (s_mem s0) (seg_rom zsegs).
Local Notation FIx := (FI API s0 E0 210 FSTK Wg Exg).

Lemma Wdec : forall a, Wg a \/ ~ Wg a. Proof. intros a. unfold Wg. lia. Qed.

(** the unpacked precondition *)
Lemma pre_facts :
  h4 (hs s0) (ctx + 12) 0 /\ h8 (hs s0) (ctx + 16) cod /\ h4 (hs s0) (ctx + 136) FMT /\ h1 (hs s0) (cod + 24) 2 /\
  h4 (hs s0) (frame + 104) w /\ h4 (hs s0) (frame + 108) ht /\ h8 (hs s0) ALLOC_PIXELS_G alloc /\ h8 (hs s0) MAX_ALLOC_PIXELS_G maxp /\
  1 <= w <= 2 ^ 24 /\ 1 <= ht <= 2 ^ 24 /\ 0 <= alloc < 2 ^ 64 /\ 0 <= maxp < 2 ^ 64 /\ 4096 <= cod <= 2 ^ 47 /\
  wcells (hs s0) ALLOC_PIXELS_G 8 /\ st_init_done (s_A s0) = true /\
  (ctx + 140 <= cod + 24 \/ cod + 25 <= ctx + 12) /\ (frame + 112 <= cod + 24 \/ cod + 25 <= frame + 104) /\
  (ctx + 140 <= ALLOC_PIXELS_G \/ ALLOC_PIXELS_G + 16 <= ctx + 12) /\
  (cod + 25 <= ALLOC_PIXELS_G \/ ALLOC_PIXELS_G + 16 <= cod + 24) /\
  0 <= ctx /\ ctx + 724 <= alloc_ceiling /\ h4 (hs s0) (ctx + 24) CODEC /\ h4 (hs s0) (ctx + 720) 0 /\
  img_same (hs s0) PIXDESC 112 /\ img_same (hs s0) AL_JT 4 /\
  (ctx + 724 <= PIXDESC \/ PIXDESC + 112 <= ctx + 24) /\ (ctx + 724 <= AL_JT \/ AL_JT + 4 <= ctx + 24) /\
  (alloc + GbFmt.pixelsf pf w ht) mod 2 ^ 64 <= maxp /\ 4096 <= frame /\ frame + 216 <= 2 ^ 47 /\
  wcells (hs s0) frame 104 /\ wcells (hs s0) (frame + 184) 32 /\
  (ctx + 140 <= frame \/ frame + 216 <= ctx + 12) /\ (frame + 216 <= ALLOC_PIXELS_G \/ ALLOC_PIXELS_G + 16 <= frame) /\
  w * ht <= 2 ^ 24 /\ G.CBh (hs s0) ctx /\ G.FBh (hs s0) frame /\ in_img B (cod + 24) /\ ~ static_owned B (cod + 24) /\
  (forall x, g_cells2 ctx frame cod x -> ~ (ms_ctx B <= x < ms_ctx B + CTX_SIZE)).
Proof.
destruct Hpre as ((Hc & Ho) & Hf). cbn [fgb2_pre_commonP] in Hc.
destruct Hc as (Ht12 & Hcod & Hcid & Hpf & Hcap & Hw4 & Hh4 & Hal & Hmx & Hw & Hh & Ra & Rm & Rc & Rcod & Rx0 & Rx1 & Rf0 & Rf1
  & Wal & Nal & Hinit & D1 & D2 & D3 & D4 & D5 & D6 & Hapre).
destruct Hapre as (Hc0 & Hc724 & H24 & H136 & H720 & Hds & Hjs & Dd & Dj).
destruct Ho as (Hbud & Hcid34 & Hfra & Hfrb & Hctx47 & Wfr & Wfb & Nfr & DF1 & DF2 & DF3).
destruct Hf as (Hpix & HCB & HFB & Hcodi & Hcodo & Hnctx & _).
(* revision 3: the frame endpoint from the frame's live block below the run's allocator ceiling *)
assert (Hfrb47 : frame + 216 <= 2 ^ 47).
{ pose proof Habi as (_ & _ & Hcp0). pose proof Hcp0 as (HMR0 & _).
  pose proof HFB as HFB0. unfold G.FBh in HFB0. cbn [hs h_L h_A] in HFB0. destruct HFB0 as (pf0 & nf0 & Hpf0 & Hpf01 & Hpf02).
  pose proof (user_range API _ _ _ _ pf0 nf0 HMR0 Hpf0) as Uf0. pose proof YM05.alloc_ceiling_lt. lia. }
clear Hfrb Hctx47.
repeat (refine (conj _ _); [assumption|]). exact Hnctx.
Qed.

Lemma frame_blk : exists pf nf, In (pf, nf) (user_blocks (s_A s0)) /\ ptr_addr (s_L s0) pf <= frame /\ frame + 424 <= ptr_addr (s_L s0) pf + nf.
Proof. destruct Hpre as (_ & (_ & _ & HFB & _)). exact HFB. Qed.
Lemma ctx_blk : exists pc nc, In (pc, nc) (user_blocks (s_A s0)) /\ ptr_addr (s_L s0) pc <= ctx + 12 /\ ctx + 144 <= ptr_addr (s_L s0) pc + nc.
Proof. destruct Hpre as (_ & (_ & HCB & _)). exact HCB. Qed.

Lemma fld8_tr : forall (m m' : word -> option byte) a z, (forall k, (k < 8)%nat -> m' (Z_to_bv 64 (a + Z.of_nat k)) = m (Z_to_bv 64 (a + Z.of_nat k))) ->
  fld8 m a z -> fld8 m' a z.
Proof. intros m m' a z E F k Hk. unfold mbyte. rewrite (E k Hk). exact (F k Hk). Qed.
Lemma fld4_tr : forall (m m' : word -> option byte) a z, (forall k, (k < 4)%nat -> m' (Z_to_bv 64 (a + Z.of_nat k)) = m (Z_to_bv 64 (a + Z.of_nat k))) ->
  fld4 m a z -> fld4 m' a z.
Proof. intros m m' a z E F k Hk. unfold mbyte. rewrite (E k Hk). exact (F k Hk). Qed.

(** the entry environment *)
Lemma env0 : base_val E0 (Some 2%nat) = spZ (s_regs s0) /\ base_val E0 (Some 10%nat) = ctx /\ base_val E0 (Some 11%nat) = frame /\
  base_val E0 (Some 200%nat) = cod /\ ew E0 200 = Z_to_bv 64 cod /\ ew E0 202 = Z_to_bv 64 w /\ ew E0 203 = Z_to_bv 64 ht /\
  ew E0 204 = Z_to_bv 64 alloc /\ ew E0 205 = Z_to_bv 64 maxp /\ u E0 202 = w /\ u E0 203 = ht /\ u E0 204 = alloc /\ u E0 205 = maxp.
Proof.
pose proof pre_facts as P. destruct P as (_ & _ & _ & _ & _ & _ & _ & _ & Hw & Hh & Ra & Rm & Rcod & _ & _ & _ & _ & _ & _ & Hc0 & Hc724 & _).
pose proof Habi as (_ & Harg & _).
assert (A0 : getr (s_regs s0) 10%bv = Z_to_bv 64 ctx).
{ specialize (Harg 0%nat ctx eq_refl ltac:(lia)). replace (Z_to_bv 5 (10 + Z.of_nat 0)) with (10%bv : reg) in Harg by (apply bv_eq; reflexivity). exact Harg. }
assert (A1 : getr (s_regs s0) 11%bv = Z_to_bv 64 frame).
{ specialize (Harg 1%nat frame eq_refl ltac:(lia)). replace (Z_to_bv 5 (10 + Z.of_nat 1)) with (11%bv : reg) in Harg by (apply bv_eq; reflexivity). exact Harg. }
pose proof (proj2 (proj2 pre_facts)) as _.
assert (Hf : 0 <= frame < 2 ^ 64).
{ destruct frame_blk as (pf & nf & _ & H1 & _). pose proof (proj1 (proj2 (proj2 Habi))) as HMR.
  destruct frame_blk as (pf' & nf' & Hin & H1' & H2'). pose proof (user_range API _ _ _ _ pf' nf' HMR Hin) as U. pose proof YM05.alloc_ceiling_lt. lia. }
assert (Hc : 0 <= ctx < 2 ^ 64) by (pose proof YM05.alloc_ceiling_lt; lia).
unfold E0. split; [cbn [base_val]; rewrite h_ew_r by lia; reflexivity|].
split; [cbn [base_val]; rewrite h_ew_r by lia; replace (Z_to_bv 5 (Z.of_nat 10)) with (10%bv : reg) by (apply bv_eq; reflexivity); rewrite A0; apply U64r; lia|].
split; [cbn [base_val]; rewrite h_ew_r by lia; replace (Z_to_bv 5 (Z.of_nat 11)) with (11%bv : reg) by (apply bv_eq; reflexivity); rewrite A1; apply U64r; lia|].
split; [cbn [base_val]; rewrite (h_ew_x _ _ _ 0); apply U64r; lia|].
split; [exact (h_ew_x _ _ _ 0)|]. split; [exact (h_ew_x _ _ _ 2)|]. split; [exact (h_ew_x _ _ _ 3)|].
split; [exact (h_ew_x _ _ _ 4)|]. split; [exact (h_ew_x _ _ _ 5)|].
unfold u. rewrite (h_ew_x _ _ _ 2), (h_ew_x _ _ _ 3), (h_ew_x _ _ _ 4), (h_ew_x _ _ _ 5). cbn [xs0].
rewrite !U64r by lia. repeat split; reflexivity.
Qed.

Lemma Wrange : forall a, scratch_k B FSTK (s_regs s0) a \/ Wg a -> 0 <= a < 2 ^ 64.
Proof.
intros a H. pose proof Habi as (_ & _ & Hcp). destruct Hcp as (_ & _ & _ & _ & _ & Hceil & Hsp63 & _).
pose proof pre_facts as P. destruct P as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfr0 & Hfr1 & _).
pose proof ERRNO_LOW. pose proof YM05.alloc_ceiling_val as ACV. pose proof (bv_unsigned_in_range 64 (getr (s_regs s0) 2)) as R. change (bv_modulus 64) with (2 ^ 64) in R.
unfold scratch_k, Wg, spZ, FSTK, ALLOC_PIXELS_G in *. destruct H as [[H|H]|H]; lia.
Qed.

Lemma pdisj_cons : forall E r rs, all_disjoint E r rs -> pairwise_disjoint E rs -> pairwise_disjoint E (r :: rs).
Proof. intros E r rs H1 H2. split; assumption. Qed.

(** FI at the entry state hs0 *)
Theorem fi0 : FIx (s_L s0) (s_A s0) (s_md s0) E0 hs0 ms0.
Proof.
pose proof Habi as (Hfrm & Harg & Hcp). pose proof Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof pre_facts as P.
destruct P as (Ht12 & Hcod & H136 & Hcap & Hw4 & Hh4 & Hal & Hmx & Hw & Hh & Ra & Rm & Rcod & Wal & Hinit & D1 & D2 & D3 & D4 & Hc0 & Hc724 & H24 & H720
  & Hds & Hjs & Dd & Dj & Hbud & Hfr0 & Hfr1 & Wfr & Wfb & DF1 & DF2 & Hpix & HCB & HFB & Hcodi & Hcodo & Hnctx).
destruct env0 as (B2 & B10 & B11 & B200 & X200 & X202 & X203 & X204 & X205 & U202 & U203 & U204 & U205).
pose proof YM05.alloc_ceiling_val as ACV. pose proof (lits) as (L1 & L2 & L3 & L4 & L5 & L6 & L7).
set (sp := spZ (s_regs s0)) in *. unfold FSTK in *.
pose proof (img_low _ Hcodi) as Ci. pose proof img_lits as IL.
unfold G.FBh in HFB. cbn [hs h_L h_A] in HFB. destruct HFB as (pf & nf & Hpf & Hpf1 & Hpf2). pose proof (user_range API _ _ _ _ pf nf HMR Hpf) as Uf.
split; [|split; [apply env_agree_refl|split; [exact HMR|split; [|split; [|split; [|split]]]]]].
- split; [split|].
  + unfold st_okF. cbn [hs0 bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot ms0 ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem].
    split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hfrm|]. split; [reflexivity|]. split; [apply h_regs_ok|]. split.
    * split; [reflexivity|]. split.
      -- unfold hregs0. constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]];
           unfold region_ok; cbn [fstk hctx0 fcod ffr r_base r_lo r_hi r_wlo r_whi r_chunks]; unfold FG2_STK0.
         ++ rewrite B2. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
         ++ rewrite B10. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
            constructor; [apply chunk4_lit; [lia | exact Ht12]|].
            constructor; [apply (chunk8_ok E0 _ ctx 16 200 cod); [lia | exact X200 | exact Hcod]|].
            constructor; [apply chunk4_lit; [lia | exact H24]|].
            constructor; [apply chunk4_lit; [lia | exact H136] | constructor].
         ++ rewrite B200. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
            constructor; [apply chunk1_lit; [lia | exact Hcap] | constructor].
         ++ rewrite B11. split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
            constructor; [apply (chunk4_ok E0 _ frame 104 202 w); [lia | exact X202 | exact Hw4]|].
            constructor; [apply (chunk4_ok E0 _ frame 108 203 ht); [lia | exact X203 | exact Hh4] | constructor].
      -- unfold hregs0. cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
         cbn [fstk hctx0 fcod ffr r_base r_lo r_hi]. rewrite B2, B10, B11, B200. unfold FG2_STK0, FSTK in *.
         repeat split; lia.
    * split; [|split; [|exact I]].
      -- cbn [atoms_ok fs_facts f_atoms]. unfold afact_ok. cbn [af_lo af_hi af_al2].
         assert (U2 : bv_unsigned (ew E0 2) = sp) by exact B2. rewrite U2, X200, X202, X203. rewrite !U64r by lia.
         change (2 ^ 4) with 16. unfold FSTK in *. repeat split; first [lia | rewrite Z.pow_0_r, Z.mod_1_r; reflexivity].
      -- cbn [fs_facts f_conds]. exact (fs_conds_ok E0 w ht U202 U203 Hw Hh).
  + split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
  + split; [constructor|]. split; constructor.
- intros a _ _ _ _. cbn [ms0 ms_mem]. split; [reflexivity | tauto].
- intros x Hx. cbn [ms0 ms_mem]. unfold scratch_k in Hx. fold sp in Hx. destruct Hx as [Hx|Hx]; [apply Hstkw; exact Hx | apply Herr; exact Hx].
- intros x Hx. cbn [ms0 ms_mem]. unfold Wg in Hx. destruct Hx as [Hx|[Hx|Hx]].
  + replace x with (frame + (x - frame)) by lia. apply Wfr. lia.
  + replace x with (frame + 184 + (x - (frame + 184))) by lia. apply Wfb. lia.
  + replace x with (ALLOC_PIXELS_G + (x - ALLOC_PIXELS_G)) by lia. apply Wal. lia.
- unfold ms0; cbn; exact Hfrm.
- intros r; reflexivity.
Qed.

Lemma st_okB_mem {fx : FPState} : forall E S ms, st_okB zsegs E S ms -> mem_ok zsegs E (ms_mem ms) (ss_mem (bss S)).
Proof. intros E S ms ((HF & _) & _). exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HF)))))))). Qed.
Lemma st_okB_reg {fx : FPState} : forall E S ms n d, st_okB zsegs E S ms -> (n < length (ss_mem (bss S)))%nat ->
  region_ok zsegs E (ms_mem ms) (nth n (ss_mem (bss S)) d).
Proof. intros E S ms n d HS Hn. exact (mem_ok_region zsegs E (ms_mem ms) _ _ (st_okB_mem E S ms HS) (nth_In _ d Hn)). Qed.

Lemma env_agree_trans : forall k E1 E2 E3, env_agree k E1 E2 -> env_agree k E2 E3 -> env_agree k E1 E3.
Proof. intros k E1 E2 E3 [A1 D1] [A2 D2]. split; [intros n Hn; rewrite A2, A1 by exact Hn; reflexivity | congruence]. Qed.

(* memory outside fuzz_get_buffer2's 240 stack bytes is the entry memory (true until the first write outside the
   stack, i.e. through P0 and P1) *)
Definition ent_mem (m : word -> option byte) : Prop :=
  forall a, 0 <= a < 2 ^ 64 -> ~ (spZ (s_regs s0) - 240 <= a < spZ (s_regs s0)) -> m (Z_to_bv 64 a) = s_mem s0 (Z_to_bv 64 a).

Lemma sp_facts : alloc_ceiling + 8544 <= spZ (s_regs s0) /\ spZ (s_regs s0) < 2 ^ 63 /\ spZ (s_regs s0) mod 16 = 0.
Proof. pose proof Habi as (_ & _ & Hcp). destruct Hcp as (_ & _ & _ & _ & Hsp16 & Hceil & Hsp63 & _). unfold FSTK in Hceil. lia. Qed.

Lemma win_stack : forall E S a, skB S = (Some 2%nat, -240, 0, -240, 0) :: map (fun r => (r_base r, r_lo r, r_hi r, r_wlo r, r_whi r)) (tl (ss_mem (bss S))) ->
  forallb (fun r => Z.leb (r_whi r) (r_wlo r)) (tl (ss_mem (bss S))) = true ->
  in_win E S a -> base_val E (Some 2%nat) - 240 <= a < base_val E (Some 2%nat).
Proof.
intros E S a Hsk Hw (b & lo & hi & wl & wh & Ht & Ha). rewrite Hsk in Ht. destruct Ht as [Hq|Ht]; [injection Hq as <- <- <- <- <-; lia|].
apply in_map_iff in Ht as (r & Hr & Hin). injection Hr as <- <- <- <- <-. rewrite forallb_forall in Hw. pose proof (Hw r Hin) as Q. apply Z.leb_le in Q. lia.
Qed.

Theorem p0_step : forall Q, (forall E ms, FIx (s_L s0) (s_A s0) (s_md s0) E Q0 ms -> env_agree 210 E0 E -> ent_mem (ms_mem ms) ->
  SR zsegs (mkCfg ms (s_md s0)) Q) -> SR zsegs (mkCfg ms0 (s_md s0)) Q.
Proof.
intros Q K. pose proof fi0 as HFI0. pose proof HFI0 as (_ & _ & HMR & _).
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh & Hlz & _).
destruct env0 as (B2 & _). pose proof sp_facts as SPF. pose proof YM05.alloc_ceiling_val as ACV.
assert (WS : forall a, in_win E0 hs0 a -> spZ (s_regs s0) - 240 <= a < spZ (s_regs s0)).
{ intros a Ha. rewrite <- B2. apply (win_stack E0 hs0 a); [reflexivity | vm_compute; reflexivity | exact Ha]. }
apply (FgbSegUn.FI_seg_un API AX ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok s0 E0 210 FSTK Wg Exg Wdec Wrange (s_L s0) (s_A s0) (s_md s0) E0 hs0 ms0 Q0 2000 ST0 8 Q HFI0 l0_ex).
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- vm_compute. lia.
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- intros a Ha. left. unfold scratch_k, FSTK. left. pose proof (WS a Ha). lia.
- intros a Ha. right. intros Ho. pose proof (WS a Ha). pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). lia.
- exact Hh.
- exact Hlz.
- intros E' ms' HFI' HA UN. apply (K E' ms' HFI'); [exact HA|].
  intros a Ha Hn. rewrite (UN a Ha); [reflexivity|]. intros Hw. exact (Hn (WS a Hw)).
Qed.

Lemma mb_ent : forall m a, ent_mem m -> 0 <= a < 2 ^ 64 -> ~ (spZ (s_regs s0) - 240 <= a < spZ (s_regs s0)) ->
  mbyte zsegs m a = mbyte zsegs (s_mem s0) a.
Proof. intros m a Hm Ha Hn. exact (proj1 (mb_eq' (s_mem s0) m a (Hm a Ha Hn))). Qed.

Lemma B10_of : forall E, env_agree 210 E0 E -> base_val E (Some 10%nat) = ctx.
Proof. intros E [HA _]. cbn [base_val]. rewrite HA by lia. exact (proj1 (proj2 env0)). Qed.
Lemma B11_of : forall E, env_agree 210 E0 E -> base_val E (Some 11%nat) = frame.
Proof. intros E [HA _]. cbn [base_val]. rewrite HA by lia. exact (proj1 (proj2 (proj2 env0))). Qed.
Lemma B2_of : forall E, env_agree 210 E0 E -> base_val E (Some 2%nat) = spZ (s_regs s0).
Proof. intros E [HA _]. cbn [base_val]. rewrite HA by lia. exact (proj1 env0). Qed.

(* lia after dropping the large engine hypotheses (lesson: clear before lia) *)
Ltac lz := repeat match goal with H : ?T |- _ =>
  lazymatch T with
  | context [bss] => clear H | context [st_okB] => clear H | context [st_okF] => clear H | context [mem_ok] => clear H
  | context [FI] => clear H | context [SR] => clear H | context [ent_mem] => clear H | context [fgb2_pre_fullP3] => clear H
  end end; lia.

Lemma t1 {fx : FPState} : forall E (ms : machine_state), st_okB zsegs E Q0 ms -> region_ok zsegs E (ms_mem ms) (nth 0 (ss_mem (bss Q0)) fstk).
Proof. intros E ms HS. pose proof (proj1 (Nat.ltb_lt 0 (length (ss_mem (bss Q0)))) ltac:(vm_compute; reflexivity)) as L.
exact (st_okB_reg E Q0 ms 0 fstk HS L). Qed.

(** phase boundary T1 (drop the codec / frame-dimension regions, add lowres, descriptor, jump-table entry) and P1 *)
Theorem p1_step : forall E ms Q, FIx (s_L s0) (s_A s0) (s_md s0) E Q0 ms -> env_agree 210 E0 E -> ent_mem (ms_mem ms) ->
  (forall E' ms', FIx (s_L s0) (s_A s0) (s_md s0) E' Q1 ms' -> env_agree 210 E0 E' -> ent_mem (ms_mem ms') ->
     SR zsegs (mkCfg ms' (s_md s0)) Q) -> SR zsegs (mkCfg ms (s_md s0)) Q.
Proof.
intros E ms Q HFI HA Hent K.
pose proof HFI as (HS & _ & HMR & _). destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh & Hlz & _).
pose proof pre_facts as P.
destruct P as (Ht12 & Hcod & H136 & Hcap & Hw4 & Hh4 & Hal & Hmx & Hw & Hht & Ra & Rm & Rcod & Wal & Hinit & D1 & D2 & D3 & D4 & Hc0 & Hc724 & H24 & H720
  & Hds & Hjs & Dd & Dj & _).
pose proof (B2_of E HA) as B2. pose proof (B10_of E HA) as B10.
pose proof sp_facts as SPF. pose proof YM05.alloc_ceiling_val as ACV. pose proof img_lits as IL. pose proof lits as (L1 & L2 & L3 & L4 & L5 & L6 & L7).
set (sp := spZ (s_regs s0)) in *.
assert (MEM1 : mem_ok zsegs E (ms_mem ms) [nth 0 (ss_mem (bss Q0)) fstk; hctxB; hctxL; fdesc; fjt]).
{ split; [vm_compute; reflexivity|]. split.
  - constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]].
    + exact (@t1 (fp_of ms) E ms HS).
    + apply (region_ok_sub E (ms_mem ms) (nth 1 (ss_mem (bss Q0)) fstk)); [exact (@st_okB_reg (fp_of ms) E Q0 ms 1 fstk HS (proj1 (Nat.ltb_lt 1 (length (ss_mem (bss Q0)))) ltac:(vm_compute; reflexivity))) | | | | |];
        replace (nth 1 (ss_mem (bss Q0)) fstk) with hctx0 by (vm_compute; reflexivity); cbn; try lz; try reflexivity.
      intros c [<-|[<-|[]]]; cbn; tauto.
    + unfold region_ok. cbn [hctxL r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite B10. split; [lz|]. split; [lz|]. split; [intros o Ho; lia|].
      constructor; [|constructor]. apply chunk4_lit; [lz|]. apply (fld4_tr (s_mem s0)); [|exact H720].
      intros k Hk. apply Hent; clear - Hk SPF ACV Hc0 Hc724; lz.
    + unfold region_ok. (cbn [fdesc r_base r_lo r_hi r_wlo r_whi r_chunks base_val]; try rewrite ?L4, ?L5). split; [lz|]. split; [lz|]. split; [intros o Ho; lia|].
      constructor; [|constructor]. apply img_chunk_ro; [exact desc_some|]. intros i Hi. rewrite mb_ent by (try exact Hent; lz).
      try rewrite <- L4. exact (Hds i Hi).
    + unfold region_ok. (cbn [fjt r_base r_lo r_hi r_wlo r_whi r_chunks base_val]; try rewrite ?L4, ?L5). split; [lz|]. split; [lz|]. split; [intros o Ho; lia|].
      constructor; [|constructor]. apply img_chunk_ro; [exact jt_some|]. intros i Hi. rewrite mb_ent by (try exact Hent; lz).
      try rewrite <- L5. exact (Hjs i Hi).
  - cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
    replace (r_base (nth 0 (ss_mem (bss Q0)) fstk)) with (Some 2%nat) by (vm_compute; reflexivity).
    replace (r_lo (nth 0 (ss_mem (bss Q0)) fstk)) with (-240) by (vm_compute; reflexivity).
    replace (r_hi (nth 0 (ss_mem (bss Q0)) fstk)) with 0 by (vm_compute; reflexivity).
    (cbn [hctxB hctxL fdesc fjt r_base r_lo r_hi]; try rewrite ?L4, ?L5). rewrite B2, B10. cbn [base_val]. try rewrite L4 in Dd. try rewrite L5 in Dj.
    clear - SPF ACV IL Dd Dj Hc0 Hc724. repeat split; lz. }
pose proof (FI_set_mem API s0 E0 210 FSTK Wg Exg (s_L s0) (s_A s0) (s_md s0) E Q0 ms _ HFI ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) MEM1) as HFI1.
change (FIx (s_L s0) (s_A s0) (s_md s0) E hs1 ms) in HFI1.
assert (WS : forall a, in_win E hs1 a -> sp - 240 <= a < sp).
{ intros a Ha. rewrite <- B2. apply (win_stack E hs1 a); [vm_compute; reflexivity | vm_compute; reflexivity | exact Ha]. }
apply (FgbSegUn.FI_seg_un API AX ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok s0 E0 210 FSTK Wg Exg Wdec Wrange (s_L s0) (s_A s0) (s_md s0) E hs1 ms Q1 2000 ST1 8 Q HFI1 l1_ex).
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- vm_compute. lia.
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- intros a Ha. left. unfold scratch_k, FSTK. left. pose proof (WS a Ha). fold sp. lia.
- intros a Ha. right. intros Ho. pose proof (WS a Ha). pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). lia.
- exact Hh.
- exact Hlz.
- intros E' ms' HFI' HA' UN. apply (K E' ms' HFI'); [exact (env_agree_trans _ _ _ _ HA (HA' : env_agree 210 E E'))|].
  intros a Ha Hn. rewrite (UN a Ha); [exact (Hent a Ha Hn)|]. intros Hwi. exact (Hn (WS a Hwi)).
Qed.

Lemma st_okB_conds {fx : FPState} : forall E S ms, st_okB zsegs E S ms -> conds_ok E (f_conds (ss_facts (bss S))).
Proof. intros E S ms ((HF & _) & _). exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HF)))))))))). Qed.
Lemma conds_in : forall E l c, conds_ok E l -> In c l -> acond_ok E c.
Proof. intros E l. induction l as [|c0 l IH]; intros c H Hin; [destruct Hin|]. destruct H as [H0 H1]. destruct Hin as [<-|Hin]; [exact H0 | exact (IH c H1 Hin)]. Qed.
Lemma u_of : forall E n, env_agree 210 E0 E -> (n < 210)%nat -> u E n = u E0 n.
Proof. intros E n [HA _] Hn. unfold u. rewrite HA by exact Hn. reflexivity. Qed.

(* the frame block is not image: the frame cells are apart from any image range *)
Lemma frame_apart : forall lo n, 0 < n -> (forall a, lo <= a < lo + n -> in_img B a) -> frame + 216 <= lo \/ lo + n <= frame.
Proof.
intros lo n Hn Hi. pose proof Habi as (_ & _ & Hcp). destruct Hcp as (HMR & _).
destruct frame_blk as (pf & nf & Hp & H1 & H2).
destruct (Z_le_gt_dec (frame + 216) lo) as [|G1]; [left; lia|]. right.
destruct (Z_le_gt_dec (lo + n) frame) as [|G2]; [lia|]. exfalso.
apply (ax_blocks_img AX (s_L s0) (s_A s0) _ _ pf nf (Z.max frame lo - ptr_addr (s_L s0) pf) HMR Hp); [lia|].
replace (ptr_addr (s_L s0) pf + (Z.max frame lo - ptr_addr (s_L s0) pf)) with (Z.max frame lo) by lia. apply Hi. lia.
Qed.

(** phase boundary T2 (drop lowres, add the frame windows and alloc_pixels) and P2 (the refusal leaf is infeasible) *)
Theorem p2_step : forall E ms Q, FIx (s_L s0) (s_A s0) (s_md s0) E Q1 ms -> env_agree 210 E0 E -> ent_mem (ms_mem ms) ->
  (forall E' ms', FIx (s_L s0) (s_A s0) (s_md s0) E' HB1 ms' -> env_agree 210 E0 E' -> SR zsegs (mkCfg ms' (s_md s0)) Q) ->
  SR zsegs (mkCfg ms (s_md s0)) Q.
Proof.
intros E ms Q HFI HA Hent K.
pose proof HFI as (HS & _ & HMR & _ & _ & HW & _). destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh & Hlz & _).
pose proof pre_facts as P.
destruct P as (Ht12 & Hcod & H136 & Hcap & Hw4 & Hh4 & Hal & Hmx & Hw & Hht & Ra & Rm & Rcod & Wal & Hinit & D1 & D2 & D3 & D4 & Hc0 & Hc724 & H24 & H720
  & Hds & Hjs & Dd & Dj & Hbud & Hfr0 & Hfr1 & Wfr & Wfb & DF1 & DF2 & _).
pose proof (B2_of E HA) as B2. pose proof (B10_of E HA) as B10. pose proof (B11_of E HA) as B11.
destruct env0 as (_ & _ & _ & _ & _ & _ & _ & X204 & X205 & U202 & U203 & U204 & U205).
pose proof sp_facts as SPF. pose proof YM05.alloc_ceiling_val as ACV. pose proof img_lits as IL. pose proof lits as (L1 & L2 & L3 & L4 & L5 & L6 & L7).
destruct frame_blk as (pf & nf & Hpf & Hpf1 & Hpf2). pose proof (user_range API _ _ _ _ pf nf HMR Hpf) as Uf.
assert (FD : frame + 216 <= PIXDESC \/ PIXDESC + 112 <= frame) by (apply frame_apart; [lia | intros a Ha; apply img_in; lia]).
assert (FJ : frame + 216 <= AL_JT \/ AL_JT + 4 <= frame) by (apply frame_apart; [lia | intros a Ha; apply img_in; lia]).
set (sp := spZ (s_regs s0)) in *.
assert (EW : forall n, (n < 210)%nat -> ew E n = ew E0 n) by (destruct HA as [HA' _]; intros n Hn; exact (HA' n Hn)).

assert (MEM2 : mem_ok zsegs E (ms_mem ms) [nth 0 (ss_mem (bss Q1)) fstk; hctxB; ffrA; ffrB; fglob; fdesc; fjt]).
{ split; [vm_compute; reflexivity|]. split.
  - constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]]]].
    + exact (@st_okB_reg (fp_of ms) E Q1 ms 0 fstk HS (proj1 (Nat.ltb_lt 0 (length (ss_mem (bss Q1)))) ltac:(vm_compute; reflexivity))).
    + replace hctxB with (nth 1 (ss_mem (bss Q1)) fstk) by (vm_compute; reflexivity).
      exact (@st_okB_reg (fp_of ms) E Q1 ms 1 fstk HS (proj1 (Nat.ltb_lt 1 (length (ss_mem (bss Q1)))) ltac:(vm_compute; reflexivity))).
    + unfold region_ok. cbn [ffrA r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite B11. split; [lz|]. split; [lz|].
      split; [intros o Ho; apply HW; unfold Wg; lz | constructor].
    + unfold region_ok. cbn [ffrB r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite B11. split; [lz|]. split; [lz|].
      split; [intros o Ho; apply HW; unfold Wg; lz | constructor].
    + unfold region_ok. cbn [fglob r_base r_lo r_hi r_wlo r_whi r_chunks base_val]. split; [lz|]. split; [lz|].
      split; [intros o Ho; rewrite Z.add_0_l; apply HW; unfold Wg; rewrite L1; lz|].
      constructor; [|constructor; [|constructor]].
      * apply (chunk8_ok E _ 0 CA_alloc_pixels 204 alloc); [lz | rewrite EW by lia; exact X204|]. rewrite Z.add_0_l.
        apply (fld8_tr (s_mem s0)); [|exact Hal]. intros k Hk. apply Hent; lz.
      * apply (chunk8_ok E _ 0 CA_max_alloc_pixels 205 maxp); [lz | rewrite EW by lia; exact X205|]. rewrite Z.add_0_l.
        apply (fld8_tr (s_mem s0)); [|exact Hmx]. intros k Hk. apply Hent; lz.
    + replace fdesc with (nth 3 (ss_mem (bss Q1)) fstk) by (vm_compute; reflexivity).
      exact (@st_okB_reg (fp_of ms) E Q1 ms 3 fstk HS (proj1 (Nat.ltb_lt 3 (length (ss_mem (bss Q1)))) ltac:(vm_compute; reflexivity))).
    + replace fjt with (nth 4 (ss_mem (bss Q1)) fstk) by (vm_compute; reflexivity).
      exact (@st_okB_reg (fp_of ms) E Q1 ms 4 fstk HS (proj1 (Nat.ltb_lt 4 (length (ss_mem (bss Q1)))) ltac:(vm_compute; reflexivity))).
  - cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
    replace (r_base (nth 0 (ss_mem (bss Q1)) fstk)) with (Some 2%nat) by (vm_compute; reflexivity).
    replace (r_lo (nth 0 (ss_mem (bss Q1)) fstk)) with (-240) by (vm_compute; reflexivity).
    replace (r_hi (nth 0 (ss_mem (bss Q1)) fstk)) with 0 by (vm_compute; reflexivity).
    (cbn [hctxB ffrA ffrB fglob fdesc fjt r_base r_lo r_hi]; try rewrite ?L4, ?L5). rewrite B2, B10, B11. cbn [base_val].
    try rewrite L4 in Dd. try rewrite L5 in Dj. rewrite L1 in D3, DF2.
    clear - SPF ACV IL Dd Dj Hc0 Hc724 D3 DF1 DF2 FD FJ Hpf1 Hpf2 Uf Hfr0. repeat split; lia. }

pose proof (FI_set_mem API s0 E0 210 FSTK Wg Exg (s_L s0) (s_A s0) (s_md s0) E Q1 ms _ HFI ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) MEM2) as HFI2.
change (FIx (s_L s0) (s_A s0) (s_md s0) E hs2 ms) in HFI2.
assert (SK2 : skB hs2 = [(Some 2%nat, -240, 0, -240, 0); (Some 10%nat, 24, 140, 24, 24); (Some 11%nat, 0, 104, 0, 104); (Some 11%nat, 184, 208, 184, 208);
   (None, CA_alloc_pixels, CA_alloc_pixels + 16, CA_alloc_pixels, CA_alloc_pixels + 8);
   (None, PIXDESC, PIXDESC + 112, PIXDESC, PIXDESC);
   (None, AL_JT, AL_JT + 4, AL_JT, AL_JT)]) by (vm_compute; reflexivity).
assert (WC : forall a, in_win E hs2 a -> (sp - 240 <= a < sp) \/ (frame <= a < frame + 104) \/ (frame + 184 <= a < frame + 208) \/
   (CA_alloc_pixels <= a < CA_alloc_pixels + 8)).
{ intros a (b & lo & hi & wl & wh & Ht & Ha). rewrite SK2 in Ht. cbn [In] in Ht.
  destruct Ht as [Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]]]; injection Hq as <- <- <- <- <-; rewrite ?B2, ?B10, ?B11 in Ha; cbn [base_val] in Ha;
    clear - Ha; lia. }

apply (FI_segL API AX ztbl OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok s0 E0 210 FSTK Wg Exg Wrange (s_L s0) (s_A s0) (s_md s0) E hs2 ms [HF; HB1] 2000 SA_STOPS 8 Q HFI2 l2_ex).
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- vm_compute. lia.
- intros S' HS'. destruct HS' as [<-|[<-|[]]]; vm_compute; reflexivity.
- vm_compute. reflexivity.
- intros a Ha. destruct (WC a Ha) as [Q'|[Q'|[Q'|Q']]]; [left; unfold scratch_k, FSTK; left; fold sp; lz | right; unfold Wg; lz | right; unfold Wg; lz | right; unfold Wg; rewrite L1; lz].
- intros a Ha. destruct (WC a Ha) as [Q'|[Q'|[Q'|Q']]].
  + right. intros Ho. pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). lz.
  + left. exists pf, nf. split; [exact Hpf | lz].
  + left. exists pf, nf. split; [exact Hpf | lz].
  + right. replace a with (ALLOC_PIXELS_G + (a - ALLOC_PIXELS_G)) by lz.
    assert (Hi : 0 <= a - ALLOC_PIXELS_G < 16) by (rewrite L1; lz).
    exact (CK.plain_not_owned API AX _ _ _ _ _ HMR (ALLOC_img _ Hi) (ALLOC_ctx _ Hi) (ALLOC_static _ Hi)).
- exact Hh.
- exact Hlz.
- intros S' E' ms' Hin HFI' HA' _.
  assert (HA2 : env_agree 210 E0 E') by exact (env_agree_trans _ _ _ _ HA (HA' : env_agree 210 E E')).
  destruct Hin as [<-|[<-|[]]].
  + (* the refusal return: its path fact contradicts the budget *)
    exfalso. pose proof HFI' as (HS' & _).
    pose proof (conds_in E' _ (mkAC BC_LTU (SOff 205 0) t_ap) (@st_okB_conds (fp_of ms') E' HF ms' HS')
      ltac:(vm_compute; repeat (first [left; reflexivity | right]))) as Hc.
    unfold acond_ok in Hc. cbn [ac_c ac_a ac_b branch_taken] in Hc.
    assert (V2 : u E' 202 = w) by (rewrite (u_of E' 202 HA2 ltac:(lia)); destruct env0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Q2 & _); exact Q2).
    assert (V3 : u E' 203 = ht) by (rewrite (u_of E' 203 HA2 ltac:(lia)); exact U203).
    assert (V4 : u E' 204 = alloc) by (rewrite (u_of E' 204 HA2 ltac:(lia)); exact U204).
    assert (V5 : u E' 205 = maxp) by (rewrite (u_of E' 205 HA2 ltac:(lia)); exact U205).
    rewrite denot_off0, (t_ap_val E' w ht V2 V3 Hw Hht alloc V4) in Hc.
    unfold bv_ltu in Hc. change (bv_unsigned (ew E' 205)) with (u E' 205) in Hc.
    rewrite V5, U64r in Hc by (apply Z.mod_pos_bound; lia). apply Z.ltb_lt in Hc. clear - Hc Hbud. lia.
  + exact (K E' ms' HFI' HA2).
Qed.

(** P0, T1, P1, T2, P2: entry to the first av_buffer_allocz call *)
Theorem fg2_to_call1 : forall Q, (forall E ms, FIx (s_L s0) (s_A s0) (s_md s0) E HB1 ms -> env_agree 210 E0 E -> SR zsegs (mkCfg ms (s_md s0)) Q) ->
  SR zsegs (mkCfg ms0 (s_md s0)) Q.
Proof.
intros Q K. apply p0_step. intros E ms H1 A1 N1. apply (p1_step E ms Q H1 A1 N1).
intros E' ms' H2 A2 N2. exact (p2_step E' ms' Q H2 A2 N2 K).
Qed.

End c.
End NativeWorldImage.
Check @fg2_to_call1.
