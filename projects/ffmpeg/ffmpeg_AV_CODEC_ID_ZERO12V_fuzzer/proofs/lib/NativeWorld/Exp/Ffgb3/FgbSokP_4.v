(* SPDX-License-Identifier: MIT *)
(* FgbSokP_4: PROVED: sok_m3.
   Content: success chain: the callback call and its post (plane blocks pairwise distinct).
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FgbSokP_4.v (logical
   NativeWorld.Exp.Ffgb3.FgbSokP_4); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/FgbSok411_4.v;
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo FfgbSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec ZdenW.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbE FgbCall FgbEinval FgbCsNeg FgbUnref FgbProps FgbS FgbOkLem.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbSok.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Ba2 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.AllocFacts.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec Require Import ZERO12VCodecFacts.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbSok2 FgbSegUn FgbSok3 FgbProps2 FgbEinv4 FgbG2d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbSokP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FgbSP FgbSokP_2 FgbSokP_3.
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
Module G := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Section c. Context {rc : RunCeil}.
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
Variables (b0 : rbound) (FGstk alloc maxa : Z).
Hypothesis STKG : 0 <= FGstk /\ 80 + FGstk <= GBstk.
Hypothesis STKG16 : 16 <= FGstk.
Hypothesis Hcls : fgb2_clsP (HS L A mem md) c w ht alloc maxa b0.
(* the callback contract (closed by the allocation line's [cljr_codec_fgb2_nrhb] once it has landed) *)
Hypothesis FGB : s_holds API (S_fgb2_okd_P (AL_PREP Params.PIXDESC Params.AL_JT) b0 CA_av_buffer_default_free FGstk) FGB2.

Local Notation s0s := (@K.s0s fx L A regs mem md).
Local Notation E0s := (@K.E0s fx regs w ht maxp pt fl).
Local Notation W1 := (K.W1 c f).
Local Notation W2c := (W2 c f).
Local Notation Exc := (Exg L A mem md).
Local Notation sp0 := (spZ regs).

(* what the success post needs later from fuzz_get_buffer2's return view h2 (E: an environment that agrees with the
   re-entry environment on the atoms 424..432) *)
Definition g2_out (L2 : layout) (A2 : astate) (md2 : Model) (h2 : hstate) (E : env) : Prop :=
  h_L h2 = L2 /\ h_A h2 = A2 /\ h_md h2 = md2 /\
  (exists pr1 pb1 pd1 pr2 pb2 pd2 pr3 pb3 pd3,
     G.new3 (HS L A mem md) h2 pr1 pb1 pd1 (sz0_P w ht) /\ G.new3 (HS L A mem md) h2 pr2 pb2 pd2 (sz12_P w ht) /\
     G.new3 (HS L A mem md) h2 pr3 pb3 pd3 (sz12_P w ht) /\
     G.buf3 h2 pr1 pb1 pd1 (sz0_P w ht) /\ G.buf3 h2 pr2 pb2 pd2 (sz12_P w ht) /\ G.buf3 h2 pr3 pb3 pd3 (sz12_P w ht) /\
     ew E 424 = Z_to_bv 64 (ptr_addr L2 pd1) /\ ew E 425 = Z_to_bv 64 (ptr_addr L2 pd2) /\
     ew E 426 = Z_to_bv 64 (ptr_addr L2 pd3) /\ ew E 427 = Z_to_bv 64 (GbFmt.ls0f Params.pf w) /\ ew E 428 = Z_to_bv 64 (GbFmt.ls12f Params.pf w) /\
     ew E 429 = Z_to_bv 64 (GbFmt.ls12f Params.pf w) /\
     ew E 430 = Z_to_bv 64 (ptr_addr L2 pr1) /\ ew E 431 = Z_to_bv 64 (ptr_addr L2 pr2) /\
     ew E 432 = Z_to_bv 64 (ptr_addr L2 pr3) /\ ptr_addr L2 pd1 <> ptr_addr L2 pd2 /\ ptr_addr L2 pd1 <> ptr_addr L2 pd3 /\
     ptr_addr L2 pd2 <> ptr_addr L2 pd3) /\
  (forall p n, In (p, n) (user_blocks A) -> In (p, n) (user_blocks A2) /\ ptr_addr L2 p = ptr_addr L p) /\
  res_ok A2 (rb_fgb2_P b0 w ht) /\
  (exists l, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mchain A l A2 /\
     map snd l = [sz0_P w ht; 48; 24; sz12_P w ht; 48; 24; sz12_P w ht; 48; 24]) /\
  (exists vm', md2 = with_vmmaps vm' md).

Theorem sok_m3 : forall Q,
  (forall L2 A2 md2 E3 ms3 h2, FI API s0s E0s 210 GBstk W2c Exc L2 A2 md2 E3 M3 ms3 ->
     (forall n, (n < 210)%nat -> ew E3 n = ew E0s n) -> fp_atoms L A mem md c lpp fl E3 ->
     g2_out L2 A2 md2 h2 E3 ->
     (forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B GBstk regs x -> ~ W1 x ->
        mbyte zsegs (ms_mem ms3) x = mbyte zsegs (h_mem h2) x) ->
     SR zsegs (mkCfg ms3 md2) Q) ->
  SR zsegs (mkCfg (@K.ms0s _ fx regs mem) md) Q.
Proof.
intros Q K3.
pose proof Hpre as (Hro & Hfro & Hc0 & Hc1 & Hf0 & Hf1 & Ha0 & Ha1 & Hl0 & Hl1 & D1 & D2 & D3 & D4 & D5 & D6 &
  H12 & H16 & Hw4 & Hh4 & Hwh8 & Hcw4 & Hch4 & H136 & H408 & H536 & H720 & H792 & Rw & Rh & Rm & Hsz &
  H40 & H64 & H128 & H784 & H856 & Hsdp & Hi56 & Hp56 & Hvals & ((Hdf & Hd96) & _) & (pF & nF & HinF & HFb1 & HFb2) &
  (pC & nC & HinC & HCb1 & HCb2)).
destruct (K.sok_dims w ht maxp Rw Rh Rm Hsz) as (Rw' & Rh' & Rwh & Rfa); clear Rw Rh; rename Rw' into Rw; rename Rh' into Rh.
cbn [h_mem h_L h_A] in HinF, HFb1, HFb2, HinC, HCb1, HCb2.
clear Ha0 Ha1 Hl0 Hl1 D2 D3 D4 D5 D6. (* not needed here; fewer disjunctions for lia *)
pose proof Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & Hlast).
destruct STK as (S1 & S2 & S3). destruct STKG as (SG1 & SG2).
pose proof YM05.alloc_ceiling_val as ACV. pose proof eimg as EIMG.
unfold FP_STK in STKP.
pose proof Hcls as (H24 & Hap & Hmap & Ral & Rma & Hbud & Hpix & Hjt & Hres & Hr1 & Hr2 & Hr3 & Hcst & (pC9 & nC9 & HinC9 & HC9a & HC9b)).
cbn [h_mem h_L h_A] in HinC9, HC9a, HC9b.
pose proof ap_page as (APg & AP0). pose proof ap_far as (AF1 & AF2 & AF3 & AF4 & AF5 & AF6).
pose proof ctx_page as CTXP.
assert (SPG : forall x, static_owned B x -> AX_page_ro <= x < AX_page_end) by exact static_page.
assert (PGC : AX_page_end <= alloc_ceiling) by lia.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) in Rsp.
assert (Ra0 : forall i v, nth_error [c; f; gfl] i = Some v -> (i < 8)%nat -> getr regs (Z_to_bv 5 (10 + Z.of_nat i)) = Z_to_bv 64 v)
  by exact Harg.
assert (B2 : base_val E0s (Some 2%nat) = sp0) by (cbn [base_val]; unfold K.E0s; rewrite h_ew_r by lia; reflexivity).
assert (W10 : ew E0s 10 = Z_to_bv 64 c) by (unfold K.E0s; rewrite h_ew_r by lia; exact (Ra0 0%nat c eq_refl ltac:(lia))).
assert (W11 : ew E0s 11 = Z_to_bv 64 f) by (unfold K.E0s; rewrite h_ew_r by lia; exact (Ra0 1%nat f eq_refl ltac:(lia))).
assert (B10 : base_val E0s (Some 10%nat) = c) by (cbn [base_val]; rewrite W10; apply U64e; lia).
assert (B11 : base_val E0s (Some 11%nat) = f) by (cbn [base_val]; rewrite W11; apply U64e; lia).
assert (DLOW : FFGB_DECODER + 192 <= AX_page_end /\ FFGB_DESCP + 112 <= AX_page_end /\ AX_page_ro <= FFGB_DESCP /\ AX_page_ro <= FFGB_DECODER)
  by (unfold FFGB_DECODER, FFGB_DESCP, FFGB_DESC47; lia).
assert (W2dec : forall a, W2c a \/ ~ W2c a) by (intros a; unfold W2, K.W1; lia).
assert (Wrange2 : forall a, scratch_k B GBstk (s_regs s0s) a \/ W2c a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|Ha]; [unfold scratch_k in Ha; change (s_regs s0s) with regs in Ha; lia | unfold W2, K.W1 in Ha; lia]).
assert (NSW : forall x, c + 12 <= x < c + 880 \/ f <= x < f + 424 -> ~ (errno_addr B <= x < errno_addr B + 4)) by (intros x Hx Hs; lia).
assert (WIN : forall E' S a, (forall n, (n < 210)%nat -> ew E' n = ew E0s n) -> skB S = K.SKS -> in_win E' S a -> sp0 - 96 <= a < sp0 \/ W1 a).
{ intros E' S a EA SK (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq as <- <- <- <- <-; cbn [base_val] in Ha; try lia.
  - rewrite EA in Ha by lia. change (bv_unsigned (ew E0s 2)) with (base_val E0s (Some 2%nat)) in Ha. rewrite B2 in Ha. lia.
  - rewrite EA in Ha by lia. change (bv_unsigned (ew E0s 10)) with (base_val E0s (Some 10%nat)) in Ha. rewrite B10 in Ha. right. unfold K.W1. lia.
  - rewrite EA in Ha by lia. change (bv_unsigned (ew E0s 11)) with (base_val E0s (Some 11%nat)) in Ha. rewrite B11 in Ha. right. unfold K.W1. lia. }
assert (SUB : forall (rg : bvmap 5 word) stk' x, spZ rg = sp0 - 80 -> 0 <= stk' -> 80 + stk' <= GBstk ->
  scratch_k B stk' rg x -> scratch_k B GBstk (s_regs s0s) x).
{ intros rg stk' x Hs Hs1 Hs2 Hx. unfold scratch_k in Hx |- *. rewrite Hs in Hx. change (s_regs s0s) with regs. lia. }
assert (REGB : forall E' S, (forall n, (n < 210)%nat -> ew E' n = ew E0s n) -> skB S = K.SKS ->
  forall r, In r (ss_mem (bss S)) ->
  (r_base r = Some 2%nat /\ base_val E' (r_base r) = sp0 /\ r_lo r = -96 /\ r_hi r = 0) \/
  (r_base r = Some 10%nat /\ base_val E' (r_base r) = c /\ r_lo r = 12 /\ r_hi r = 880) \/
  (r_base r = Some 11%nat /\ base_val E' (r_base r) = f /\ r_lo r = 0 /\ r_hi r = 424) \/
  (r_base r = None /\ base_val E' (r_base r) = 0 /\ r_lo r = FFGB_DECODER /\ r_hi r = FFGB_DECODER + 192) \/
  (r_base r = None /\ base_val E' (r_base r) = 0 /\ r_lo r = FFGB_DESCP /\ r_hi r = FFGB_DESCP + 112)).
{ intros E' S EA SK r Hr. apply (in_map skel) in Hr. change (map skel (ss_mem (bss S))) with (skB S) in Hr. rewrite SK in Hr.
  assert (Bx2 : base_val E' (Some 2%nat) = sp0) by (cbn [base_val]; rewrite EA by lia; exact B2).
  assert (Bxc : base_val E' (Some 10%nat) = c) by (cbn [base_val]; rewrite EA by lia; exact B10).
  assert (Bxf : base_val E' (Some 11%nat) = f) by (cbn [base_val]; rewrite EA by lia; exact B11).
  unfold skel in Hr.
  destruct Hr as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq as Hb Hlo Hhi _ _; rewrite <- Hb, <- Hlo, <- Hhi.
  - left. rewrite Bx2. repeat split; reflexivity.
  - right; left. rewrite Bxc. repeat split; reflexivity.
  - right; right; left. rewrite Bxf. repeat split; reflexivity.
  - right; right; right; left. cbn [base_val]. repeat split; reflexivity.
  - right; right; right; right. cbn [base_val]. repeat split; reflexivity. }
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
assert (D24 : ro_cell FFGB_ROP (FFGB_DECODER + 24)).
{ unfold ro_cell, FFGB_ROP, FFGB_DESCP, FFGB_DESC47. apply Exists_cons_tl. apply Exists_cons_hd. cbn [fst snd]. unfold FFGB_DECODER. lia. }
assert (EAP : ALLOC_PIXELS_G + 16 <= errno_addr B \/ errno_addr B + 4 <= ALLOC_PIXELS_G).
{ assert (C : (ALLOC_PIXELS_G + 16 <=? errno_addr B) || (errno_addr B + 4 <=? ALLOC_PIXELS_G) = true) by (vm_compute; reflexivity).
  apply orb_prop in C as [C|C]; apply Z.leb_le in C; lia. }
(* ===== up to the get_buffer2 call ===== *)
apply (sok_m2 API AX ERRNO_LOW L A regs mem md c f w ht maxp avci lpp CSstk GBstk pt fl gfl CS (conj S1 (conj S2 S3)) Hfrm Harg Hcp Hpre FP STKP).
intros E2 ms2 HFI2 EA2 ATM2.
destruct (fgb2_pre_M2 API AX ERRNO_LOW L A regs mem md c f w ht maxp avci lpp CSstk GBstk pt fl gfl (conj S1 (conj S2 S3)) Harg Hcp Hpre STKP
  b0 FGstk alloc maxa (conj SG1 SG2)
  Hcls E2 ms2 HFI2 EA2) as (G2 & Hspm2 & Hcp2 & Harg2 & GPRE).
set (hc := HS L A (ms_mem ms2) md) in GPRE.
(* widening: W1 -> W2, Ex0 -> Exg *)
assert (HFI2w : FI API s0s E0s 210 GBstk W2c Exc L A md E2 M2 ms2).
{ pose proof HFI2 as (_ & _ & _ & _ & _ & HW2 & _).
  pose proof (FI_widen API s0s E0s 210 GBstk K.Ex0 W1 W2c L A md E2 M2 ms2 HFI2 (fun x Hx => or_introl Hx)) as HW.
  destruct HW as (HS & Hag & HMR' & Hout & Hscr & HWw & Hf); [|].
  - intros x [Hx|Hx]; [exact (HW2 x Hx) | exact (ap_w _ x Hx)].
  - split; [exact HS|]. split; [exact Hag|]. split; [exact HMR'|]. split; [|split; [exact Hscr|split; [exact HWw | exact Hf]]].
    intros a Ha Hn1 Hn2 _. apply (Hout a Ha Hn1 Hn2). intros []. }
pose proof HFI2 as (HS2 & _ & HMRc & _ & Hscr2c & HW2c & _). pose proof HS2 as ((HF2 & _) & _).
pose proof (st_okF_regs_ok zsegs E2 _ ms2 HF2) as R2.
assert (Bf2 : base_val E2 (Some 11%nat) = f) by (cbn [base_val]; rewrite EA2 by lia; exact B11).
assert (CF2 : Forall (chunk_ok zsegs E2 (ms_mem ms2) f) frM2).
{ pose proof HF2 as (_ & _ & _ & _ & _ & _ & _ & HM2 & _).
  assert (Hn : nth_error (ss_mem (bss M2)) 2 = Some (nth 2 (ss_mem (bss M2)) sfr)) by (vm_compute; reflexivity).
  destruct (mem_ok_region zsegs E2 (ms_mem ms2) _ _ HM2 (nth_error_In _ _ Hn)) as (_ & _ & _ & Hc).
  replace (r_base (nth 2 (ss_mem (bss M2)) sfr)) with (Some 11%nat) in Hc by (vm_compute; reflexivity).
  rewrite Bf2, frM2_eq in Hc. exact Hc. }
assert (NSC : forall x, ~ (sp0 - 80 - FGstk <= x < sp0 - 80) -> ~ (errno_addr B <= x < errno_addr B + 4) ->
  ~ scratch_k B FGstk (ms_regs ms2) x) by (intros x N1 N2; unfold scratch_k; rewrite Hspm2; tauto).
(* ===== the fuzz_get_buffer2 call ===== *)
apply (FI_call_mem API s0s E0s 210 GBstk W2c Exc Wrange2 (S_fgb2_okd_P (AL_PREP Params.PIXDESC Params.AL_JT) b0 CA_av_buffer_default_free FGstk)
  FGB2 (fgb2_args c f w ht alloc maxa) L A md E2 M2 ms2 (FG + 464) 392%nat scsG [] fgb2_fa Q FGB).
- intros ? ? ? [].
- exact HFI2w.
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- lia.
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- exact G2.
- exact Hcp2.
- exact Harg2.
- exact GPRE.
- intros x Hx. cbn [sc_fp S_fgb2_okd_P] in Hx. unfold fgb2_args in Hx. unfold g_cells2 in Hx.
  apply NSC; [lia|]. destruct Hx as [Hx|[Hx|[Hx|Hx]]]; [lia | | lia | lia].
  destruct (ffgb_ro_lowP x ltac:(replace x with (FFGB_DECODER + 24) by lia; exact D24)) as [_ Q2]. exact Q2.
- intros x Hx. exact (SUB (ms_regs ms2) FGstk x Hspm2 SG1 SG2 Hx).
- intros L2 A2 regs2 mem2 md2 h2 HMR2 OL OA Omd Om Hrt Hscr2.
  unfold fgb2_args in Hrt. cbn [sc_ret S_fgb2_okd_P fgb2_post_dP fgb2_post_bP fgb2_post_rP fgb2_postP] in Hrt.
  destruct Hrt as ((((Hr0 & Hap2 & (pr1 & pb1 & pd1 & pr2 & pb2 & pd2 & pr3 & pb3 & pd3 & N1 & N2 & N3 & Bu1 & Bu2 & Bu3 & Fok) &
    Hkeep & Hun) & Hres2 & Hchain) & Hvm & B3) & PDF & PDF01 & PDF02).
  change (sc_stk (S_fgb2_okd_P (AL_PREP Params.PIXDESC Params.AL_JT) b0 CA_av_buffer_default_free FGstk)) with FGstk in Om, Hscr2 |- *.
  cbn [h_mem h_L h_A h_md] in Hun, B3, Hkeep, Hchain, Hvm.
  assert (Bx2 : base_val E2 (Some 2%nat) = sp0) by (cbn [base_val]; rewrite EA2 by lia; exact B2).
  assert (Bxc : base_val E2 (Some 10%nat) = c) by (cbn [base_val]; rewrite EA2 by lia; exact B10).
  assert (Bn : base_val E2 None = 0) by reflexivity.
  assert (CB : combine (map skel (ss_mem (bss M2))) scsG = combine K.SKS scsG) by (vm_compute; reflexivity).
  assert (DRC : forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss M2)) scsG) ->
    (r_base r = Some 2%nat /\ base_val E2 (r_base r) = sp0 /\ r_lo r = -96 /\ r_hi r = 0 /\ r_wlo r = -96 /\ r_whi r = 0 /\ dr = sdrop /\ ad = []) \/
    (r_base r = Some 10%nat /\ base_val E2 (r_base r) = c /\ r_lo r = 12 /\ r_hi r = 880 /\ r_wlo r = 140 /\ r_whi r = 144 /\ dr = [] /\ ad = []) \/
    (r_base r = Some 11%nat /\ base_val E2 (r_base r) = f /\ r_lo r = 0 /\ r_hi r = 424 /\ r_wlo r = 0 /\ r_whi r = 424 /\ dr = fgb2_drop /\ ad = fgb2_add) \/
    (r_base r = None /\ base_val E2 (r_base r) = 0 /\ r_lo r = FFGB_DECODER /\ r_hi r = FFGB_DECODER + 192 /\ dr = [] /\ ad = []) \/
    (r_base r = None /\ base_val E2 (r_base r) = 0 /\ r_lo r = FFGB_DESCP /\ r_hi r = FFGB_DESCP + 112 /\ dr = [] /\ ad = [])).
  { intros r dr ad H. pose proof (in_combine_skel _ _ r _ H) as Hq. rewrite CB in Hq. unfold skel in Hq.
    cbn [combine K.SKS scsG In] in Hq.
    destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq; intros;
      [left | right; left | right; right; left | right; right; right; left | right; right; right; right];
      repeat split; congruence. }
  assert (FWG : forall m md', MR L2 A2 m md' -> forall x, f <= x < f + 424 -> writable_at zsegs m x /\ ~ owned B L2 A2 x).
  { intros m md' HM x Hx. destruct (Hkeep pF nF HinF) as [Hin2 Hp2]. rewrite OA in Hin2. rewrite OL in Hp2.
    destruct (mr_blocks B MR LAWS L2 A2 m md' pF nF (x - ptr_addr L pF) HM Hin2 ltac:(lia)) as ([bb Hb] & _ & _ & Hn).
    rewrite Hp2 in Hb, Hn. replace (ptr_addr L pF + (x - ptr_addr L pF)) with x in Hb, Hn by lia.
    split; [unfold writable_at, wview; rewrite Hb; discriminate | exact Hn]. }
  assert (CWG : forall m md', MR L2 A2 m md' -> forall x, c + 12 <= x < c + 144 -> writable_at zsegs m x /\ ~ owned B L2 A2 x).
  { intros m md' HM x Hx. destruct (Hkeep pC nC HinC) as [Hin2 Hp2]. rewrite OA in Hin2. rewrite OL in Hp2.
    destruct (mr_blocks B MR LAWS L2 A2 m md' pC nC (x - ptr_addr L pC) HM Hin2 ltac:(lia)) as ([bb Hb] & _ & _ & Hn).
    rewrite Hp2 in Hb, Hn. replace (ptr_addr L pC + (x - ptr_addr L pC)) with x in Hb, Hn by lia.
    split; [unfold writable_at, wview; rewrite Hb; discriminate | exact Hn]. }
  assert (UNCH : forall a, 0 <= a < 2 ^ 64 -> ~ scratch_k B FGstk (ms_regs ms2) a -> ~ G.fgb2_wr f a ->
    (alloc_ceiling <= a \/ (in_img B a /\ ~ static_owned B a /\ ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE)) \/
     ((exists bp n, In (bp, n) (user_blocks A) /\ ptr_addr L bp <= a < ptr_addr L bp + n) /\ (AX_page_end <= a \/ a < AX_page_ro))) ->
    mbyte zsegs mem2 a = mbyte zsegs (ms_mem ms2) a /\ (writable_at zsegs (ms_mem ms2) a <-> writable_at zsegs mem2 a)).
  { intros a Ha Hns Hwr Hc. destruct (Om a Ha Hns) as [O1 O2].
    assert (Hne : ~ G.exC hc h2 a).
    { unfold G.exC. intros [(X1 & X2 & X3)|[E|E]].
      - destruct Hc as [Hc|[(Hc & _)|(Hc & _)]]; [lia | exact (X2 Hc) | exact (X3 Hc)].
      - pose proof (SPG a E). destruct Hc as [Hc|[(_ & Hc & _)|(_ & Hc)]]; [lia | exact (Hc E) | lia].
      - destruct Hc as [Hc|[(_ & _ & Hc)|(_ & Hc)]]; [lia | exact (Hc E) | lia]. }
    destruct (Hun a Ha Hwr Hne) as [U1 U2]. split; [congruence|]. rewrite U2. exact O2. }
  assert (WRN : forall a, ~ (f <= a < f + 104) -> ~ (f + 184 <= a < f + 216) -> ~ (ALLOC_PIXELS_G <= a < ALLOC_PIXELS_G + 8) -> ~ G.fgb2_wr f a)
    by (intros a N1' N2' N3' Hw; unfold G.fgb2_wr, Gb2Fill3.Wg in Hw; tauto).
  unfold G.new3 in N1, N2, N3. rewrite OA in N1, N2, N3.
  pose proof N1 as (Ir1 & _ & Ib1 & _ & Id1 & _). pose proof N2 as (Ir2 & _ & Ib2 & _ & Id2 & _). pose proof N3 as (Ir3 & _ & Ib3 & _ & Id3 & _).
  assert (PR : forall p n, In (p, n) (user_blocks A2) -> 4096 <= ptr_addr L2 p /\ ptr_addr L2 p + n <= alloc_ceiling)
    by (intros p n Hp; exact (mr_blocks_range B MR LAWS L2 A2 mem2 md2 p n HMR2 Hp)).
  pose proof (PR _ _ Id1) as Pd1. pose proof (PR _ _ Id2) as Pd2. pose proof (PR _ _ Id3) as Pd3.
  pose proof (PR _ _ Ir1) as Pr1. pose proof (PR _ _ Ir2) as Pr2. pose proof (PR _ _ Ir3) as Pr3.
  unfold frame_okP in Fok. rewrite OL in Fok.
  destruct Fok as (Fd1 & Fd2 & Fd3 & Fz8 & Fl0 & Fl1 & Fl2 & Fz4 & F96' & Fr1 & Fr2 & Fr3).
  assert (LS : 0 <= GbFmt.ls0f Params.pf w < 2 ^ 32 /\ 0 <= GbFmt.ls12f Params.pf w < 2 ^ 32)
    by (pose proof (ls_rng_P w Rw); lia).
  assert (SZ : 0 <= sz0_P w ht /\ 0 <= sz12_P w ht) by (apply sz_nonneg_P; lia).
  assert (DIST : ptr_addr L2 pd2 <> ptr_addr L2 pd3) by (apply PDF; [exact Fd2 | exact Fd3 | lia | lia]).
  assert (DIST12 : ptr_addr L2 pd1 <> ptr_addr L2 pd2) by (apply PDF01; [exact Fd1 | exact Fd2 | lia | lia]).
  assert (DIST13 : ptr_addr L2 pd1 <> ptr_addr L2 pd3) by (apply PDF02; [exact Fd1 | exact Fd3 | lia | lia]).
  set (xv := fun n : nat => match n with
    | 0%nat => Z_to_bv 64 (ptr_addr L2 pd1) | 1%nat => Z_to_bv 64 (ptr_addr L2 pd2) | 2%nat => Z_to_bv 64 (ptr_addr L2 pd3)
    | 3%nat => Z_to_bv 64 (GbFmt.ls0f Params.pf w) | 4%nat => Z_to_bv 64 (GbFmt.ls12f Params.pf w) | 5%nat => Z_to_bv 64 (GbFmt.ls12f Params.pf w)
    | 6%nat => Z_to_bv 64 (ptr_addr L2 pr1) | 7%nat => Z_to_bv 64 (ptr_addr L2 pr2) | 8%nat => Z_to_bv 64 (ptr_addr L2 pr3)
    | _ => Z_to_bv 64 0 end).
  assert (OMF : forall x, f <= x < f + 424 -> mbyte zsegs mem2 x = mbyte zsegs (h_mem h2) x)
    by (intros x Hx; symmetry; exact (proj1 (Om x ltac:(lia) (NSC x ltac:(lia) ltac:(lia))))).
  assert (M4 : forall off v, 0 <= off -> off + 4 <= 424 -> h4 h2 (f + off) v -> fld4 mem2 (f + off) v)
    by (intros off v H0 H1 H k Hk; rewrite OMF by lia; exact (H k Hk)).
  assert (M8 : forall off v, 0 <= off -> off + 8 <= 424 -> h8 h2 (f + off) v -> fld8 mem2 (f + off) v)
    by (intros off v H0 H1 H k Hk; rewrite OMF by lia; exact (H k Hk)).
  exists xv. split; [|split; [|split]].
  + intros x Hx Hn1 Hn2 Hn3. split; [exact Hn3|].
    assert (Hwr : ~ G.fgb2_wr f x) by (unfold G.fgb2_wr, Gb2Fill3.Wg; intros Q'; apply Hn2; unfold W2, K.W1; lia).
    exact (Hun x Hx Hwr Hn3).
  + intros x Hx Hns. destruct Hx as [Hs|Hw].
    * unfold scratch_k in Hs, Hns. change (s_regs s0s) with regs in Hs. rewrite Hspm2 in Hns.
      assert (Hx' : sp0 - GBstk <= x < sp0) by (destruct Hs as [Hs|Hs]; [exact Hs | exfalso; apply Hns; right; exact Hs]).
      assert (Hwr : ~ G.fgb2_wr f x) by (apply WRN; lia).
      assert (Hne : ~ G.exC hc h2 x).
      { unfold G.exC. intros [(X1 & _)|[E|E]]; [lia | pose proof (SPG x E); lia | lia]. }
      apply (proj1 (proj2 (Hun x ltac:(lia) Hwr Hne))). apply Hscr2c. unfold scratch_k. change (s_regs s0s) with regs. left. exact Hx'.
    * assert (Hr : 0 <= x < 2 ^ 64) by (unfold W2, K.W1 in Hw; lia).
      unfold W2, K.W1 in Hw. destruct Hw as [[Hw|Hw]|Hw].
      -- apply (proj2 (proj2 (Om x Hr Hns))). exact (proj1 (FWG mem2 md2 HMR2 x Hw)).
      -- apply (proj2 (proj2 (Om x Hr Hns))). exact (proj1 (CWG mem2 md2 HMR2 x ltac:(lia))).
      -- exact (ap_w _ x Hw).
  + unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
    * intros r dr ad Hin o Ho Hd.
      destruct (DRC r dr ad Hin) as [(Qb & Qv & Ql & Qh & _ & _ & Qd & _)|[(Qb & Qv & Ql & Qh & _ & _ & Qd & _)|
        [(Qb & Qv & Ql & Qh & _ & _ & Qd & _)|[(Qb & Qv & Ql & Qh & Qd & _)|(Qb & Qv & Ql & Qh & Qd & _)]]]];
        rewrite Ql, Qh in Ho; rewrite Qv; rewrite Qd in Hd.
      -- cbn in Hd. destruct ((-96 <=? o) && (o <? -80)) eqn:Eo; [discriminate Hd|].
         apply andb_false_iff in Eo as [Eo|Eo]; [apply Z.leb_gt in Eo | apply Z.ltb_ge in Eo]; [lia|].
         apply UNCH; [lia | apply NSC; lia | apply WRN; lia | left; lia].
      -- apply UNCH; [lia | apply NSC; lia | apply WRN; lia |].
         right; right. split; [exists pC9, nC9; split; [exact HinC9 | lia] | lia].
      -- assert (No : ~ (0 <= o < 104) /\ ~ (184 <= o < 216)).
         { cbn in Hd. destruct ((0 <=? o) && (o <? 104)) eqn:Ea1; [discriminate Hd|]. destruct ((184 <=? o) && (o <? 216)) eqn:Ea2; [discriminate Hd|].
           apply andb_false_iff in Ea1, Ea2. split; [destruct Ea1 as [Ea1|Ea1] | destruct Ea2 as [Ea2|Ea2]];
             first [apply Z.leb_gt in Ea1 | apply Z.ltb_ge in Ea1 | apply Z.leb_gt in Ea2 | apply Z.ltb_ge in Ea2]; lia. }
         apply UNCH; [lia | apply NSC; lia | apply WRN; lia |].
         right; right. split; [exists pF, nF; split; [exact HinF | lia] | lia].
      -- assert (Hro' : ro_cell FFGB_ROP o) by (apply ro_cell_in; exists FFGB_DECODER, 192; split; [right; left; reflexivity | lia]).
         destruct (ffgb_ro_lowP o Hro') as [Ro1 Ro2]. destruct (ro_plain o Hro') as (Pl1 & Pl2 & Pl3).
         rewrite Z.add_0_l. apply UNCH; [lia | apply NSC; lia | apply WRN; unfold FFGB_DECODER in *; lia | right; left; tauto].
      -- assert (Hro' : ro_cell FFGB_ROP o) by (apply ro_cell_in; exists FFGB_DESCP, 112; split; [left; reflexivity | lia]).
         destruct (ffgb_ro_lowP o Hro') as [Ro1 Ro2]. destruct (ro_plain o Hro') as (Pl1 & Pl2 & Pl3).
         rewrite Z.add_0_l. apply UNCH; [lia | apply NSC; lia | apply WRN; unfold FFGB_DESCP, FFGB_DESC47 in *; lia | right; left; tauto].
    * intros r dr ad Hin o Ho Hd.
      destruct (DRC r dr ad Hin) as [(Qb & Qv & Ql & Qh & Qwl & Qwh & Qd & _)|[(Qb & Qv & Ql & Qh & Qwl & Qwh & Qd & _)|
        [(Qb & Qv & Ql & Qh & Qwl & Qwh & Qd & _)|[(Qb & Qv & Ql & Qh & Qd & _)|(Qb & Qv & Ql & Qh & Qd & _)]]]];
        rewrite Qd in Hd; try discriminate Hd; rewrite Qv.
      -- cbn in Hd. destruct ((-96 <=? o) && (o <? -80)) eqn:Eo; [|discriminate Hd].
         apply andb_true_iff in Eo as [Eo1 Eo2]. apply Z.leb_le in Eo1. apply Z.ltb_lt in Eo2.
         apply Hscr2. unfold scratch_k. rewrite Hspm2. left. lia.
      -- rewrite Qwl, Qwh in Ho. exact (proj1 (FWG mem2 md2 HMR2 (f + o) ltac:(lia))).
    * intros r dr ad Hin.
      destruct (DRC r dr ad Hin) as [(Qb & Qv & _ & _ & _ & _ & _ & Qa)|[(Qb & Qv & _ & _ & _ & _ & _ & Qa)|
        [(Qb & Qv & _ & _ & _ & _ & _ & Qa)|[(Qb & Qv & _ & _ & _ & Qa)|(Qb & Qv & _ & _ & _ & Qa)]]]];
        rewrite Qa; try exact (Forall_nil _).
      rewrite Qv.
      set (E3 := env_post E2 392 regs2 xv).
      pose proof (env_post_x E2 392 regs2 xv) as EX0.
      assert (KEEP : Forall (chunk_ok zsegs E3 mem2 f) (g_keep0 ++ [mkChunk 208 (CZero 8)])).
      { assert (CF2b : Forall (chunk_ok zsegs E2 (ms_mem ms2) f) (g_keep0 ++ [mkChunk 208 (CZero 8)])).
        { apply Forall_app. split; [exact (cover_chunks E2 E2 (ms_mem ms2) f _ g_keep0 frM2_keep CF2) | exact (cover_chunks E2 E2 (ms_mem ms2) f _ _ frM2_b3 CF2)]. }
        rewrite Forall_forall in CF2b |- *. intros ch Hch.
        pose proof g_keep0_lit as Lk. rewrite forallb_forall in Lk.
        apply (chunk_ok_move E2 E3 (ms_mem ms2) mem2 f ch (Lk ch Hch)); [|exact (CF2b ch Hch)].
        intros i Hi. cbn in Hch.
        destruct Hch as [<-|[<-|[<-|[]]]]; cbn in Hi |- *.
        - apply (proj1 (UNCH (f + 160 + i) ltac:(lia) (NSC (f + 160 + i) ltac:(lia) ltac:(lia)) (WRN (f + 160 + i) ltac:(lia) ltac:(lia) ltac:(lia))
            ltac:(right; right; split; [exists pF, nF; split; [exact HinF | lia] | lia]))).
        - apply (proj1 (UNCH (f + 216 + i) ltac:(lia) (NSC (f + 216 + i) ltac:(lia) ltac:(lia)) (WRN (f + 216 + i) ltac:(lia) ltac:(lia) ltac:(lia))
            ltac:(right; right; split; [exists pF, nF; split; [exact HinF | lia] | lia]))).
        - rewrite OMF by lia. exact (B3 i ltac:(lia)). }
      rewrite Forall_app in KEEP. destruct KEEP as [KEEP KEEP3]. rewrite Forall_forall in KEEP.
      unfold fgb2_add.
      constructor; [apply (chunk8_ok E3 mem2 f 0 424 (ptr_addr L2 pd1)); [lia | exact (EX0 0%nat) | apply M8; [lia | lia | rewrite Z.add_0_r; exact Fd1]]|].
      constructor; [apply (chunk8_ok E3 mem2 f 8 425 (ptr_addr L2 pd2)); [lia | exact (EX0 1%nat) | apply M8; [lia | lia | exact Fd2]]|].
      constructor; [apply (chunk8_ok E3 mem2 f 16 426 (ptr_addr L2 pd3)); [lia | exact (EX0 2%nat) | apply M8; [lia | lia | exact Fd3]]|].
      constructor; [change (CZero 40) with (CZero (8 * Z.of_nat 5)); apply czero_of_fld8s; intros j Hj;
        replace (f + 24 + 8 * j) with (f + (24 + 8 * j)) by lia; apply M8; [lia | lia | replace (f + (24 + 8 * j)) with (f + 24 + 8 * j) by lia; exact (Fz8 j ltac:(lia))]|].
      constructor; [apply (chunk4_ok E3 mem2 f 64 427 (GbFmt.ls0f Params.pf w)); [lia | exact (EX0 3%nat) | apply M4; [lia | lia | exact Fl0]]|].
      constructor; [apply (chunk4_ok E3 mem2 f 68 428 (GbFmt.ls12f Params.pf w)); [lia | exact (EX0 4%nat) | apply M4; [lia | lia | exact Fl1]]|].
      constructor; [apply (chunk4_ok E3 mem2 f 72 429 (GbFmt.ls12f Params.pf w)); [lia | exact (EX0 5%nat) | apply M4; [lia | lia | exact Fl2]]|].
      constructor; [change (CZero 20) with (CZero (4 * Z.of_nat 5)); apply czero_of_fld4s; intros j Hj;
        replace (f + 76 + 4 * j) with (f + (76 + 4 * j)) by lia; apply M4; [lia | lia | replace (f + (76 + 4 * j)) with (f + 76 + 4 * j) by lia; exact (Fz4 j ltac:(lia))]|].
      constructor; [apply (chunk8_ok E3 mem2 f 96 11 f); [lia | | apply M8; [lia | lia | exact F96']]|].
      { unfold E3. rewrite (proj1 (env_post_agree E2 392 regs2 xv) 11%nat ltac:(lia)). rewrite EA2 by lia. exact W11. }
      constructor; [apply KEEP; cbn; tauto|].
      constructor; [apply KEEP; cbn; tauto|].
      constructor; [apply (chunk8_ok E3 mem2 f 184 430 (ptr_addr L2 pr1)); [lia | exact (EX0 6%nat) | apply M8; [lia | lia | exact Fr1]]|].
      constructor; [apply (chunk8_ok E3 mem2 f 192 431 (ptr_addr L2 pr2)); [lia | exact (EX0 7%nat) | apply M8; [lia | lia | exact Fr2]]|].
      constructor; [apply (chunk8_ok E3 mem2 f 200 432 (ptr_addr L2 pr3)); [lia | exact (EX0 8%nat) | apply M8; [lia | lia | exact Fr3]]|].
      exact KEEP3.
    * constructor.
    * exact I.
    * intros r y _ [].
    * cbn [atoms_ok fgb2_fa]. unfold afact_ok. cbn [af_lo af_hi af_al2].
      pose proof (env_post_x E2 392 regs2 xv) as EX0.
      replace (ew (env_post E2 392 regs2 xv) 424) with (xv 0%nat) by (symmetry; exact (EX0 0%nat)).
      replace (ew (env_post E2 392 regs2 xv) 425) with (xv 1%nat) by (symmetry; exact (EX0 1%nat)).
      replace (ew (env_post E2 392 regs2 xv) 426) with (xv 2%nat) by (symmetry; exact (EX0 2%nat)).
      unfold xv. rewrite !U64e by lia. rewrite !Z.mod_1_r. repeat split; lia.
  + intros ms3 Hm3 HFI3.
    set (E3 := env_post E2 392 regs2 xv) in *.
    change (post_bx M2 (FG + 464) 392 scsG [] fgb2_fa) with Q3 in HFI3.
    assert (EA3 : forall n, (n < 210)%nat -> ew E3 n = ew E0s n)
      by (intros n Hn; unfold E3; rewrite (proj1 (env_post_agree E2 392 regs2 xv) n ltac:(lia)); apply EA2; exact Hn).
    apply (FI_add_cond API s0s E0s 210 GBstk W2c Exc L2 A2 md2 E3 Q3 ms3 BC_GE (SOff 402 0) (SLit 0)) in HFI3.
    2:{ rewrite denot_off0. change 402%nat with (392 + 10)%nat. unfold E3. rewrite env_post_reg by lia.
        cbn [branch_taken]. unfold bv_lts.
        assert (G0 : getr regs2 (Z_to_bv 5 (Z.of_nat 10)) = Z_to_bv 64 0) by (apply bv_eq; transitivity 0; [exact Hr0 | reflexivity]).
        rewrite G0. vm_compute. reflexivity. }
    change (add_condB Q3 (mkAC BC_GE (SOff 402 0) (SLit 0))) with Q3c in HFI3.
    pose proof HFI3 as (_ & _ & HMR3 & _).
    destruct (mr_model B MR LAWS _ _ _ _ HMR3) as (Hh3 & Hlz3 & _).
    apply (FI_seg_un API AX sgtbl sgtbl_ok_z s0s E0s 210 GBstk W2c Exc W2dec Wrange2 L2 A2 md2 E3 Q3c ms3 M3 600 [FFGB_RS_UNREF] 8 Q HFI3 m3_eq
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    * intros a Ha. destruct (WIN E3 Q3c a EA3 ltac:(vm_compute; reflexivity) Ha) as [Hs|Hw].
      -- left. unfold scratch_k. change (s_regs s0s) with regs. left. lia.
      -- right. left. exact Hw.
    * intros a Ha. right. destruct (WIN E3 Q3c a EA3 ltac:(vm_compute; reflexivity) Ha) as [Hs|Hw].
      -- intros Ho. pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR3 Ho). lia.
      -- unfold K.W1 in Hw. destruct Hw as [Hw|Hw]; [exact (proj2 (FWG _ _ HMR3 a Hw)) | exact (proj2 (CWG _ _ HMR3 a ltac:(lia)))].
    * exact Hh3.
    * exact Hlz3.
    * intros E4 ms4 HFI4 HA4 UN4.
      assert (EA34 : forall n, (n < 433)%nat -> ew E4 n = ew E3 n) by (intros n Hn; apply (proj1 HA4); vm_compute; lia).
      apply (K3 L2 A2 md2 E4 ms4 h2 HFI4).
      -- intros n Hn. rewrite EA34 by lia. exact (EA3 n Hn).
      -- destruct ATM2 as (a1 & a2 & a3 & a4 & a5 & a6 & a7 & a8 & a9 & a10 & Hv & T0 & T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8).
         exists a1, a2, a3, a4, a5, a6, a7, a8, a9, a10. split; [exact Hv|].
         assert (EE : forall n, (n < 392)%nat -> ew E4 n = ew E2 n)
           by (intros n Hn; rewrite EA34 by lia; unfold E3; exact (proj1 (env_post_agree E2 392 regs2 xv) n Hn)).
         rewrite !EE by lia. exact (conj T0 (conj T1 (conj T2 (conj T3 (conj T4 (conj T5 (conj T6 (conj T7 T8)))))))).
      -- split; [exact OL|]. split; [exact OA|]. split; [exact Omd|].
         assert (EX0 := env_post_x E2 392 regs2 xv).
         split; [exists pr1, pb1, pd1, pr2, pb2, pd2, pr3, pb3, pd3|].
         { unfold G.new3. rewrite OA. split; [exact N1|]. split; [exact N2|]. split; [exact N3|].
           split; [exact Bu1|]. split; [exact Bu2|]. split; [exact Bu3|].
           rewrite !EA34 by lia. unfold E3.
           exact (conj (EX0 0%nat) (conj (EX0 1%nat) (conj (EX0 2%nat) (conj (EX0 3%nat) (conj (EX0 4%nat) (conj (EX0 5%nat)
             (conj (EX0 6%nat) (conj (EX0 7%nat) (conj (EX0 8%nat) (conj DIST12 (conj DIST13 DIST))))))))))). }
         split; [intros p n Hp; destruct (Hkeep p n Hp) as [K1 K2]; rewrite OA in K1; rewrite OL in K2; exact (conj K1 K2)|].
         split; [rewrite <- OA; exact Hres2|].
         split; [rewrite <- OA; exact Hchain|].
         destruct Hvm as [vm' Hv]. exists vm'. rewrite <- Omd. exact Hv.
      -- intros x Hx Hns Hw1.
         assert (Hnw : ~ in_win E3 Q3c x).
         { intros Hi. destruct (WIN E3 Q3c x EA3 ltac:(vm_compute; reflexivity) Hi) as [Hs|Hw]; [|exact (Hw1 Hw)].
           apply Hns. unfold scratch_k. left. lia. }
         destruct (mb_eq' (ms_mem ms3) (ms_mem ms4) x (UN4 x Hx Hnw)) as [Q1' _].
         rewrite Q1', Hm3. symmetry.
         apply (proj1 (Om x Hx ltac:(intros Hc; apply Hns; exact (SUB (ms_regs ms2) FGstk x Hspm2 SG1 SG2 Hc)))).
Qed.
End p.
End c.
End NativeWorldImage.
