(* SPDX-License-Identifier: MIT *)
(* FgbSokP_5: PROVED: sok_m5.
   Content: success chain: refstruct allocation and the remaining segment.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FgbSokP_5.v (logical
   NativeWorld.Exp.Ffgb3.FgbSokP_5); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/FgbSok411_5.v;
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbSok2 FgbSegUn FgbSok3 FgbProps2 FgbEinv4 FgbSok4 FgbRes FgbG2d.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0r.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbSokP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FgbSP FgbSokP_2 FgbSokP_3 FgbSokP_4.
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

Variables (RUstk gv : Z).
Hypothesis RU : s_holds API (S_rs_unref_null RUstk) FFGB_RS_UNREF.
Hypothesis STKU : 16 <= RUstk /\ 80 + RUstk <= GBstk.
Hypothesis RS : s_holds API OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.S_refstruct_alloc0 FFGB_RS_ALLOC.
Hypothesis STKR : 80 + OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.RS_STACK <= GBstk.
(* class conditions of the refstruct allocation: room after fuzz_get_buffer2's nine allocations, and the image cells it
   reads (max_alloc_size, __malloc_replaced, the RefCount GOT word) at entry *)
Hypothesis HROOM : room (rb_fgb2_P b0 w ht) 72.
Hypothesis ERRNO_blk : forall L A m md p n i, MR L A m md -> In (p, n) (user_blocks A) -> 0 <= i < n ->
  ~ (errno_addr B <= ptr_addr L p + i < errno_addr B + 4).
Hypothesis HRSC : word_mem zsegs mem OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXV /\
  (forall i, 0 <= i < 4 -> mbyte zsegs mem (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL + i) = Some (Z_to_bv 8 0)) /\
  word_mem zsegs mem OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.RSGOT gv /\ 0 <= gv < 2 ^ 64.

(* the cells the refstruct allocation reads: plain image bytes, apart from errno, alloc_pixels and the allocator *)
Definition rs_cell (x : Z) : Prop :=
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA <= x < OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA + 8 \/
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL <= x < OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL + 4 \/
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.RSGOT <= x < OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.RSGOT + 8.
Definition RSC : list (Z * Z) :=
  [(OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA, 8); (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL, 4); (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.RSGOT, 8)].
Lemma rs_cell_in : forall x, rs_cell x -> exists a n, In (a, n) RSC /\ a <= x < a + n.
Proof.
intros x [Hx|[Hx|Hx]]; [exists OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA, 8 | exists OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL, 4 | exists OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.RSGOT, 8];
  (split; [cbn; tauto | lia]).
Qed.
Lemma rs_plain : forall x, rs_cell x -> in_img B x /\ ~ static_owned B x /\ ~ (ms_ctx B <= x < ms_ctx B + CTX_SIZE) /\
  AX_page_ro <= x < AX_page_end /\ ~ (errno_addr B <= x < errno_addr B + 4) /\ ~ (ALLOC_PIXELS_G <= x < ALLOC_PIXELS_G + 8).
Proof.
intros x Hx. pose proof (rs_cell_in x Hx) as (a & n & Hin & Ha).
assert (C : forallb (fun an => ((fst an + snd an <=? errno_addr B) || (errno_addr B + 4 <=? fst an)) &&
   ((fst an + snd an <=? ms_ctx B) || (ms_ctx B + CTX_SIZE <=? fst an)) &&
   ((fst an + snd an <=? ALLOC_PIXELS_G) || (ALLOC_PIXELS_G + 8 <=? fst an))) RSC = true) by (vm_compute; reflexivity).
rewrite forallb_forall in C. specialize (C (a, n) Hin). cbn [fst snd] in C.
apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2].
assert (Hi : in_img B x).
{ apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img. hnf. unfold RSC, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.RSGOT in Hin.
  cbn in Hin. repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; lia|]). destruct Hin. }
pose proof (img_rng x Hi) as Rg.
split; [exact Hi|]. split.
- unfold static_owned. cbn.
  unfold src0_D_malloc_lock, src0_D_libc, src0_D_got_stack_chk_guard, src0_D_stack_chk_guard, src0_D_debruijn32, src0_D_size_classes,
    src0_D_small_cnt_tab, src0_D_med_cnt_tab, src0_D_vmlock.
  unfold RSC, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.RSGOT in Hin.
  cbn in Hin. repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; lia|]). destruct Hin.
- split; [apply orb_prop in C2 as [C2|C2]; apply Z.leb_le in C2; lia|]. split; [lia|].
  split; [apply orb_prop in C1 as [C1|C1]; apply Z.leb_le in C1; lia|].
  apply orb_prop in C3 as [C3|C3]; apply Z.leb_le in C3; lia.
Qed.

Local Notation G2O := (g2_out L A mem md w ht b0).
Local Notation DDF := CA_decode_data_free.

Theorem sok_m5 : forall Q,
  (forall L3 A3 md3 E5 ms5 L2 A2 md2 h2 (m4 : word -> option byte) h3 r,
     FI API s0s E0s 210 GBstk W2c Exc L3 A3 md3 E5 M5 ms5 ->
     (forall n, (n < 210)%nat -> ew E5 n = ew E0s n) -> fp_atoms L A mem md c lpp fl E5 ->
     G2O L2 A2 md2 h2 E5 -> MR L2 A2 m4 md2 ->
     (forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B GBstk regs x -> ~ W1 x -> mbyte zsegs m4 x = mbyte zsegs (h_mem h2) x) ->
     h_L h3 = L3 -> h_A h3 = A3 -> h_md h3 = md3 ->
     sc_ret OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.S_refstruct_alloc0 (HS L2 A2 m4 md2) (40, 0, DDF, rb_fgb2_P b0 w ht, gv) h3 r ->
     ew E5 594 = Z_to_bv 64 r ->
     (forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B GBstk regs x -> ~ W1 x -> mbyte zsegs (ms_mem ms5) x = mbyte zsegs (h_mem h3) x) ->
     SR zsegs (mkCfg ms5 md3) Q) ->
  SR zsegs (mkCfg (@K.ms0s _ fx regs mem) md) Q.
Proof.
intros Q K5.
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
destruct STKU as (SU1 & SU2).
assert (RSV : OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.RS_STACK = 8336) by reflexivity. rewrite RSV in STKR.
destruct HRSC as (HMAXA & HREPL & HRSGOT & Rgv).
apply (sok_m3 API AX ERRNO_LOW L A regs mem md c f w ht maxp avci lpp CSstk GBstk pt fl gfl CS (conj S1 (conj S2 S3)) Hfrm Harg Hcp Hpre FP STKP
  b0 FGstk alloc maxa (conj SG1 SG2) STKG16 Hcls FGB).
intros L2 A2 md2 E3 ms3 h2 HFI3 EA3 ATM3 G2 MEM3.
pose proof G2 as (OL & OA & Omd & _ & Hkeep & Hres2 & Hchain & Hvm).
pose proof HFI3 as (HS3 & _ & HMR3 & _ & Hscr3 & HW3 & _). pose proof HS3 as ((HF3 & _) & _).
pose proof (st_okF_regs_ok zsegs E3 _ ms3 HF3) as R3.
assert (WF2 : WF A2) by exact (mr_wf B MR LAWS _ _ _ _ HMR3).
assert (BD2 : bounded A2) by exact (bounded_of_room A2 (rb_fgb2_P b0 w ht) 72 WF2 Hres2 HROOM).
assert (HinF2 : In (pF, nF) (user_blocks A2) /\ ptr_addr L2 pF = ptr_addr L pF) by exact (Hkeep pF nF HinF).
assert (HinC2 : In (pC, nC) (user_blocks A2) /\ ptr_addr L2 pC = ptr_addr L pC) by exact (Hkeep pC nC HinC).
assert (Hinit2 : st_init_done A2 = true) by exact (init_done_of_block A2 (pF, nF) WF2 (proj1 HinF2)).
assert (FWG : forall m md', MR L2 A2 m md' -> forall x, f <= x < f + 424 -> writable_at zsegs m x /\ ~ owned B L2 A2 x).
{ intros m md' HM x Hx. destruct HinF2 as [Hin2 Hp2].
  destruct (mr_blocks B MR LAWS L2 A2 m md' pF nF (x - ptr_addr L pF) HM Hin2 ltac:(lia)) as ([bb Hb] & _ & _ & Hn).
  rewrite Hp2 in Hb, Hn. replace (ptr_addr L pF + (x - ptr_addr L pF)) with x in Hb, Hn by lia.
  split; [unfold writable_at, wview; rewrite Hb; discriminate | exact Hn]. }
assert (CWG : forall m md', MR L2 A2 m md' -> forall x, c + 12 <= x < c + 144 -> writable_at zsegs m x /\ ~ owned B L2 A2 x).
{ intros m md' HM x Hx. destruct HinC2 as [Hin2 Hp2].
  destruct (mr_blocks B MR LAWS L2 A2 m md' pC nC (x - ptr_addr L pC) HM Hin2 ltac:(lia)) as ([bb Hb] & _ & _ & Hn).
  rewrite Hp2 in Hb, Hn. replace (ptr_addr L pC + (x - ptr_addr L pC)) with x in Hb, Hn by lia.
  split; [unfold writable_at, wview; rewrite Hb; discriminate | exact Hn]. }
(* the call state at the two calls (allocator state L2 A2) *)
assert (CALL2 : forall E S ms raz stk', FI API s0s E0s 210 GBstk W2c Exc L2 A2 md2 E S ms -> (forall n, (n < 210)%nat -> ew E n = ew E0s n) ->
  sr_get (ss_regs (bss S)) 1%bv = SLit raz -> sr_get (ss_regs (bss S)) 2%bv = SOff 2 (-80) -> sr_get (ss_regs (bss S)) 4%bv = SOff 4 0 ->
  ret_ok (Z_to_bv 64 raz) -> 0 <= stk' -> 80 + stk' <= GBstk ->
  getr (ms_regs ms) 1 = Z_to_bv 64 raz /\ spZ (ms_regs ms) = sp0 - 80 /\ call_pre_k B MR stk' L2 A2 (ms_regs ms) (ms_mem ms) md2).
{ intros E S ms raz stk' HFI EA R1 R2 R4 Hrz Hs1 Hs2.
  pose proof HFI as (HS & _ & HMR' & _ & Hscr' & _).
  pose proof HS as ((HF & _) & _). pose proof (st_okF_regs_ok zsegs E _ ms HF) as R.
  change (sx_ss (bx_e S)) with (bss S) in R.
  assert (G1 : getr (ms_regs ms) 1%bv = Z_to_bv 64 raz) by (rewrite (R 1%bv), R1; reflexivity).
  assert (G2' : getr (ms_regs ms) 2%bv = Z_to_bv 64 (sp0 - 80)).
  { rewrite (R 2%bv), R2. cbn [sv_denot]. rewrite EA by lia.
    change (bv_unsigned (ew E0s 2)) with (base_val E0s (Some 2%nat)). rewrite B2. reflexivity. }
  assert (Hspm : spZ (ms_regs ms) = sp0 - 80) by (unfold spZ at 1; rewrite G2'; apply U64e; lia).
  split; [exact G1|]. split; [exact Hspm|]. unfold call_pre_k. rewrite Hspm.
  refine (conj HMR' (conj WF2 (conj BD2 (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))));
    [rewrite G1; exact Hrz | rewrite Zminus_mod, Hsp16; reflexivity | lia | lia | | | | ].
  - intros x Hx. apply Hscr'. unfold scratch_k. change (s_regs s0s) with regs. left. lia.
  - rewrite (R 4%bv), R4. rewrite denot_off0, EA by lia. unfold K.E0s. rewrite h_ew_r by lia. exact Htp.
  - intros x Hx. apply Hscr'. unfold scratch_k. right. exact Hx.
  - intros Hf'. rewrite Hinit2 in Hf'. discriminate. }

assert (DRC0 : forall E S, (forall n, (n < 210)%nat -> ew E n = ew E0s n) ->
  combine (map skel (ss_mem (bss S))) scs0 = combine K.SKS scs0 ->
  forall r dr ad, In (r, (dr, ad)) (combine (ss_mem (bss S)) scs0) -> ad = [] /\
    ((r_base r = Some 2%nat /\ base_val E (r_base r) = sp0 /\ r_lo r = -96 /\ r_hi r = 0 /\ r_wlo r = -96 /\ r_whi r = 0 /\ dr = sdrop) \/
     (r_base r = Some 10%nat /\ base_val E (r_base r) = c /\ r_lo r = 12 /\ r_hi r = 880 /\ dr = []) \/
     (r_base r = Some 11%nat /\ base_val E (r_base r) = f /\ r_lo r = 0 /\ r_hi r = 424 /\ dr = []) \/
     (r_base r = None /\ base_val E (r_base r) = 0 /\ r_lo r = FFGB_DECODER /\ r_hi r = FFGB_DECODER + 192 /\ dr = []) \/
     (r_base r = None /\ base_val E (r_base r) = 0 /\ r_lo r = FFGB_DESCP /\ r_hi r = FFGB_DESCP + 112 /\ dr = []))).
{ intros E S EA CB r dr ad H.
  assert (Bx2 : base_val E (Some 2%nat) = sp0) by (cbn [base_val]; rewrite EA by lia; exact B2).
  assert (Bxc : base_val E (Some 10%nat) = c) by (cbn [base_val]; rewrite EA by lia; exact B10).
  assert (Bxf : base_val E (Some 11%nat) = f) by (cbn [base_val]; rewrite EA by lia; exact B11).
  assert (Bn : base_val E None = 0) by reflexivity.
  pose proof (in_combine_skel _ _ r _ H) as Hq. rewrite CB in Hq. unfold skel in Hq.
  cbn [combine K.SKS scs0 In] in Hq.
  destruct Hq as [Hq|[Hq|[Hq|[Hq|[Hq|[]]]]]]; injection Hq; intros; (split; [congruence|]);
    [left | right; left | right; right; left | right; right; right; left | right; right; right; right];
    repeat split; congruence. }
(* ===== av_refstruct_unref(&frame->private_ref), *p = NULL ===== *)
destruct (CALL2 E3 M3 ms3 (FG + 668) RUstk HFI3 EA3 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(lia) ltac:(lia)) as (G3 & Hspm3 & Hcp3).
assert (Bf3 : base_val E3 (Some 11%nat) = f) by (cbn [base_val]; rewrite EA3 by lia; exact B11).
assert (CF3 : Forall (chunk_ok zsegs E3 (ms_mem ms3) f) (r_chunks (nth 2 (ss_mem (bss M3)) sfr))).
{ pose proof HF3 as (_ & _ & _ & _ & _ & _ & _ & HM3 & _).
  assert (Hn : nth_error (ss_mem (bss M3)) 2 = Some (nth 2 (ss_mem (bss M3)) sfr)) by (vm_compute; reflexivity).
  destruct (mem_ok_region zsegs E3 (ms_mem ms3) _ _ HM3 (nth_error_In _ _ Hn)) as (_ & _ & _ & Hc).
  replace (r_base (nth 2 (ss_mem (bss M3)) sfr)) with (Some 11%nat) in Hc by (vm_compute; reflexivity).
  rewrite Bf3 in Hc. exact Hc. }
assert (Z376 : h8 (HS L2 A2 (ms_mem ms3) md2) (f + 376) 0).
{ intros k Hk. exact (lit_fld E3 (ms_mem ms3) f (r_chunks (nth 2 (ss_mem (bss M3)) sfr)) 376 8 0 ltac:(vm_compute; reflexivity) CF3 k Hk). }
apply (FI_call_mem API s0s E0s 210 GBstk W2c Exc Wrange2 (S_rs_unref_null RUstk) FFGB_RS_UNREF (f + 376)
  L2 A2 md2 E3 M3 ms3 (FG + 668) 520%nat scs0 [] [] Q RU).
- intros ? ? ? [].
- exact HFI3.
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- lia.
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- exact G3.
- exact Hcp3.
- intros i v Hn Hi. destruct i as [|i]; cbn [nth_error sc_a S_rs_unref_null] in Hn; [|destruct i; discriminate Hn].
  injection Hn as <-. match goal with |- getr _ ?r = _ => rewrite (R3 r) end.
  replace (sr_get _ _) with (SOff 11 376) by (vm_compute; reflexivity). cbn [sv_denot]. rewrite EA3 by lia.
  change (bv_unsigned (ew E0s 11)) with (base_val E0s (Some 11%nat)). rewrite B11. reflexivity.
- cbn [sc_pre S_rs_unref_null]. split; [lia|]. split; [lia|]. exact Z376.
- intros x Hx. cbn [sc_fp S_rs_unref_null] in Hx. cbn [sc_stk S_rs_unref_null]. unfold scratch_k. rewrite Hspm3. intros [Hs|Hs]; [lia | exact (NSW x ltac:(lia) Hs)].
- intros x Hx. exact (SUB (ms_regs ms3) RUstk x Hspm3 ltac:(lia) SU2 Hx).
- intros L3' A3' regs4 mem4 md4 h4 HMR4 OL4 OA4 Omd4 Om4 Hret4 Hscr4.
  cbn [sc_ret S_rs_unref_null] in Hret4. destruct Hret4 as (SLu & SAu & Smdu & Smu). cbn [h_L h_A h_md h_mem] in SLu, SAu, Smdu, Smu.
  assert (EL : L3' = L2) by congruence. assert (EA' : A3' = A2) by congruence. assert (Em : md4 = md2) by congruence.
  rewrite EL, EA', Em in HMR4. subst L3' A3' md4.
  assert (U4 : forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B RUstk (ms_regs ms3) x ->
    mbyte zsegs mem4 x = mbyte zsegs (ms_mem ms3) x /\ (writable_at zsegs (ms_mem ms3) x <-> writable_at zsegs mem4 x)).
  { intros x Hx Hn. destruct (Om4 x Hx Hn) as [O1 O2]. destruct (Smu x Hx (fun q => q)) as [S1' S2'].
    split; [congruence|]. rewrite S2'. exact O2. }
  exists (fun _ => Z_to_bv 64 0). split; [|split; [|split]].
  + intros x Hx Hn1 Hn2 Hn3. split; [exact Hn3|]. exact (Smu x Hx (fun q => q)).
  + intros x Hx Hn. assert (Hr : 0 <= x < 2 ^ 64) by (apply Wrange2; exact Hx).
    apply (proj1 (proj2 (Smu x Hr (fun q => q)))). destruct Hx as [Hx|Hx]; [exact (Hscr3 x Hx) | exact (HW3 x Hx)].
  + assert (CB3 : combine (map skel (ss_mem (bss M3))) scs0 = combine K.SKS scs0) by (vm_compute; reflexivity).
    unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
    * intros r dr ad Hin o Ho Hd. destruct (DRC0 E3 M3 EA3 CB3 r dr ad Hin) as (_ & Qr).
      destruct Qr as [(Qb & Qv & Ql & Qh & _ & _ & Qd)|[(Qb & Qv & Ql & Qh & Qd)|[(Qb & Qv & Ql & Qh & Qd)|
        [(Qb & Qv & Ql & Qh & Qd)|(Qb & Qv & Ql & Qh & Qd)]]]]; rewrite Ql, Qh in Ho; rewrite Qv; apply U4; try lia;
        unfold scratch_k; rewrite Hspm3; intros [Hs|Hs]; try lia.
      all: first
        [ (rewrite Qd in Hd; cbn in Hd; destruct ((-96 <=? o) && (o <? -80)) eqn:Eo; [discriminate Hd|];
           apply andb_false_iff in Eo as [Eo|Eo]; [apply Z.leb_gt in Eo | apply Z.ltb_ge in Eo]; lia)
        | (refine (NSW _ _ Hs); lia)
        | (rewrite ?Z.add_0_l in Hs; refine (proj2 (ffgb_ro_lowP _ _) Hs); apply ro_cell_in;
           first [exists FFGB_DECODER, 192; split; [right; left; reflexivity | lia] | exists FFGB_DESCP, 112; split; [left; reflexivity | lia]]) ].
    * intros r dr ad Hin o Ho Hd. destruct (DRC0 E3 M3 EA3 CB3 r dr ad Hin) as (_ & Qr).
      destruct Qr as [(Qb & Qv & Ql & Qh & Qwl & Qwh & Qd)|[(_ & _ & _ & _ & Qd)|[(_ & _ & _ & _ & Qd)|
        [(_ & _ & _ & _ & Qd)|(_ & _ & _ & _ & Qd)]]]]; rewrite Qd in Hd; try discriminate Hd.
      cbn in Hd. destruct ((-96 <=? o) && (o <? -80)) eqn:Eo; [|discriminate Hd].
      apply andb_true_iff in Eo as [Eo1 Eo2]. apply Z.leb_le in Eo1. apply Z.ltb_lt in Eo2.
      rewrite Qv. apply Hscr4. cbn [sc_stk S_rs_unref_null]. unfold scratch_k. rewrite Hspm3. left. lia.
    * intros r dr ad Hin. destruct (DRC0 E3 M3 EA3 CB3 r dr ad Hin) as (Qa & _). rewrite Qa. constructor.
    * constructor.
    * exact I.
    * intros r y _ [].
    * exact I.
  + intros ms4' Hm4 HFI4'. rewrite EL, EA', Em in HFI4'. rewrite Em. change (post_bx M3 (FG + 668) 520 scs0 [] []) with Q4 in HFI4'.
    set (E4 := env_post E3 520 regs4 (fun _ => Z_to_bv 64 0)) in *.
    assert (EA4 : forall n, (n < 210)%nat -> ew E4 n = ew E0s n)
      by (intros n Hn; unfold E4; rewrite (proj1 (env_post_agree E3 520 regs4 _) n ltac:(lia)); apply EA3; exact Hn).
    destruct (mr_model B MR LAWS _ _ _ _ HMR4) as (Hhl4 & Hlz4 & _).
    apply (FI_seg_un API AX sgtbl sgtbl_ok_z s0s E0s 210 GBstk W2c Exc W2dec Wrange2 L2 A2 md2 E4 Q4 ms4' M4 600 [FFGB_RS_ALLOC] 8 Q HFI4' m4_eq
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    * intros a Ha. destruct (WIN E4 Q4 a EA4 ltac:(vm_compute; reflexivity) Ha) as [Hs|Hw].
      -- left. unfold scratch_k. change (s_regs s0s) with regs. left. lia.
      -- right. left. exact Hw.
    * intros a Ha. right. destruct (WIN E4 Q4 a EA4 ltac:(vm_compute; reflexivity) Ha) as [Hs|Hw].
      -- intros Ho. pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR4 Ho). lia.
      -- unfold K.W1 in Hw. destruct Hw as [Hw|Hw]; [exact (proj2 (FWG _ _ HMR4 a Hw)) | exact (proj2 (CWG _ _ HMR4 a ltac:(lia)))].
    * exact Hhl4.
    * exact Hlz4.
    * intros E4' ms4 HFI4 HA4 UN4.
      assert (EA4' : forall n, (n < 210)%nat -> ew E4' n = ew E0s n) by (intros n Hn; rewrite (proj1 HA4 n ltac:(vm_compute; lia)); exact (EA4 n Hn)).
      assert (MEM4 : forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B GBstk regs x -> ~ W1 x -> mbyte zsegs (ms_mem ms4) x = mbyte zsegs (h_mem h2) x).
      { intros x Hx Hns Hw1.
        assert (Hnw : ~ in_win E4 Q4 x).
        { intros Hi. destruct (WIN E4 Q4 x EA4 ltac:(vm_compute; reflexivity) Hi) as [Hs|Hw]; [|exact (Hw1 Hw)].
          apply Hns. unfold scratch_k. left. lia. }
        destruct (mb_eq' (ms_mem ms4') (ms_mem ms4) x (UN4 x Hx Hnw)) as [Q1' _]. rewrite Q1', Hm4.
        rewrite (proj1 (U4 x Hx ltac:(intros Hc; apply Hns; exact (SUB (ms_regs ms3) RUstk x Hspm3 ltac:(lia) SU2 Hc)))).
        exact (MEM3 x Hx Hns Hw1). }
      pose proof HFI4 as (HS4 & _ & HMR4' & Hout4 & Hscr4' & HW4' & _). pose proof HS4 as ((HF4 & _) & _).
      pose proof (st_okF_regs_ok zsegs E4' _ ms4 HF4) as R4.
(* ===== av_refstruct_alloc_ext_c(40, 0, NULL, decode_data_free) ===== *)
      assert (RSS : 0 <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.RS_STACK /\ 80 + OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.RS_STACK <= GBstk)
        by (rewrite RSV; lia).
      destruct (CALL2 E4' M4 ms4 (FG + 692) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.RS_STACK HFI4 EA4' ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
        ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) (proj1 RSS) (proj2 RSS)) as (G4 & Hspm4 & Hcp4).
      (* the image cells the allocation reads are unchanged since entry *)
      assert (CELL4 : forall x, rs_cell x -> mbyte zsegs (ms_mem ms4) x = mbyte zsegs mem x).
      { intros x Hx. destruct (rs_plain x Hx) as (P1' & P2' & P3' & P4' & P5' & P6').
        refine (proj1 (Hout4 x ltac:(lia) _ _ _)).
        - unfold scratch_k. change (s_regs s0s) with regs. intros [Hs|Hs]; [lia | exact (P5' Hs)].
        - unfold W2, K.W1. lia.
        - unfold Exg. intros [(_ & Q' & _)|[Q'|Q']]; [exact (Q' P1') | exact (P2' Q') | exact (P3' Q')]. }
      assert (WM : forall a v, (forall k, 0 <= k < 8 -> rs_cell (a + k)) -> word_mem zsegs mem a v -> word_mem zsegs (ms_mem ms4) a v).
      { intros a v Hc Hw k Hk. rewrite CELL4 by (apply Hc; lia). exact (Hw k Hk). }
      apply (FI_call_mem API s0s E0s 210 GBstk W2c Exc Wrange2 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.S_refstruct_alloc0 FFGB_RS_ALLOC
        (40, 0, DDF, rb_fgb2_P b0 w ht, gv) L2 A2 md2 E4' M4 ms4 (FG + 692) 584%nat scs0 [] rs_fa Q RS).
      -- intros ? ? ? [].
      -- exact HFI4.
      -- vm_compute. reflexivity.
      -- vm_compute. reflexivity.
      -- vm_compute. reflexivity.
      -- lia.
      -- vm_compute. reflexivity.
      -- vm_compute. reflexivity.
      -- exact G4.
      -- exact Hcp4.
      -- intros i v Hn Hi. cbn [sc_a OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.S_refstruct_alloc0] in Hn.
         destruct i as [|[|[|[|i]]]]; cbn [nth_error] in Hn; [| | | | destruct i; discriminate Hn];
           injection Hn as <-; match goal with |- getr _ ?r = _ => rewrite (R4 r) end;
           [replace (sr_get _ _) with (SLit 40) by (vm_compute; reflexivity)
           |replace (sr_get _ _) with (SLit 0) by (vm_compute; reflexivity)
           |replace (sr_get _ _) with (SLit 0) by (vm_compute; reflexivity)
           |replace (sr_get _ _) with (SLit DDF) by (vm_compute; reflexivity)]; reflexivity.
      -- cbn [sc_pre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.S_refstruct_alloc0 h_mem h_A].
         assert (DR : 0 <= DDF < 2 ^ 64) by lia.
         split; [unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXV; lia|]. split; [lia|]. split; [exact DR|]. split; [exact Rgv|].
         split; [apply WM; [intros k Hk; unfold rs_cell; lia | exact HMAXA]|].
         split; [intros i Hi; rewrite CELL4 by (unfold rs_cell; lia); exact (HREPL i Hi)|].
         split; [apply WM; [intros k Hk; unfold rs_cell; lia | exact HRSGOT]|].
         split; [exact Hres2 | exact HROOM].
      -- intros x [].
      -- intros x Hx. exact (SUB (ms_regs ms4) _ x Hspm4 (proj1 RSS) (proj2 RSS) Hx).
      -- intros L3 A3 regs5 mem5 md3 h3 HMR5 OL5 OA5 Omd5 Om5 Hret5 Hscr5.
         pose proof Hret5 as Hret5c.
         cbn [sc_ret OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.S_refstruct_alloc0] in Hret5.
         destruct Hret5 as (p3 & l1 & l2 & Ub3 & Ub2 & Hr5 & Hres3 & Hfr3 & _).
         cbn [h_L h_A h_md h_mem] in Ub2, Hfr3.
         destruct Hfr3 as (HWF3 & Hbd3 & _ & Hpa3 & _ & C5 & C6). cbn [h_L h_A h_md h_mem] in Hpa3, C5, C6.
         rewrite OA5 in Ub3, Hpa3, C5, C6. rewrite OL5 in Hr5, Hpa3, C5.
         assert (IN3 : forall p n, In (p, n) (user_blocks A2) -> In (p, n) (user_blocks A3)).
         { intros p n Hp. rewrite Ub3. rewrite Ub2 in Hp. apply in_app_or in Hp as [Hp|Hp]; apply in_or_app; [left; exact Hp | right; right; exact Hp]. }
         assert (In3 : In (p3, 72) (user_blocks A3)) by (rewrite Ub3; apply in_or_app; right; left; reflexivity).
         pose proof (mr_blocks_range B MR LAWS L3 A3 mem5 md3 p3 72 HMR5 In3) as Pr3.
         assert (NCS5 : forall x, 0 <= x < 2 ^ 64 -> ~ scratch_k B GBstk regs x ->
           ~ scratch_k B OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.RS_STACK (ms_regs ms4) x)
           by (intros x Hx Hns Hc; apply Hns; exact (SUB (ms_regs ms4) _ x Hspm4 (proj1 RSS) (proj2 RSS) Hc)).
         (* entry blocks are kept through both allocations at the entry address *)
         assert (KB : forall bp n, In (bp, n) (user_blocks A) -> In (bp, n) (user_blocks A2) /\ In (bp, n) (user_blocks A3) /\
           ptr_addr L2 bp = ptr_addr L bp /\ ptr_addr L3 bp = ptr_addr L bp).
         { intros bp n Hb. destruct (Hkeep bp n Hb) as [K1 K2]. pose proof (IN3 bp n K1) as K3.
           split; [exact K1|]. split; [exact K3|]. split; [exact K2|]. rewrite (Hpa3 bp n K1 K3). exact K2. }
         assert (BW : forall m md' L' A' bp n i, MR L' A' m md' -> In (bp, n) (user_blocks A') -> 0 <= i < n ->
           writable_at zsegs m (ptr_addr L' bp + i)).
         { intros m md' L' A' bp n i HM Hb Hi. destruct (mr_blocks B MR LAWS L' A' m md' bp n i HM Hb Hi) as ([bb Hbb] & _).
           unfold writable_at, wview. rewrite Hbb. discriminate. }
         (* memory the allocation does not change: above the ceiling, plain image bytes, and entry blocks *)
         assert (UN5 : forall a, 0 <= a < 2 ^ 64 -> ~ static_owned B a -> ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE) ->
           (alloc_ceiling <= a \/ in_img B a \/ (exists bp n, In (bp, n) (user_blocks A) /\ ptr_addr L bp <= a < ptr_addr L bp + n)) ->
           mbyte zsegs (h_mem h3) a = mbyte zsegs (ms_mem ms4) a /\ (writable_at zsegs (ms_mem ms4) a <-> writable_at zsegs (h_mem h3) a)).
         { intros a Ha Hst Hcx Hc. destruct Hc as [Hc|[Hc|(bp & n & Hb & Hba)]].
           - apply C5; [left; lia | | | exact Hcx | intros []].
             + exact (high_not_owned API L2 A2 (ms_mem ms4) md2 a HMR4' Hc).
             + exact (high_not_owned API L3 A3 mem5 md3 a HMR5 Hc).
           - apply C5; [right; exact Hc | | | exact Hcx | intros []].
             + exact (plain_not_owned API AX L2 A2 (ms_mem ms4) md2 a HMR4' Hc Hcx Hst).
             + exact (plain_not_owned API AX L3 A3 mem5 md3 a HMR5 Hc Hcx Hst).
           - destruct (KB bp n Hb) as (K1 & K3 & K2 & K4).
             pose proof (C6 bp n (a - ptr_addr L bp) K1 K3 ltac:(lia) (fun q => q)) as Q6.
             cbn [h_L] in Q6. rewrite K2 in Q6. replace (ptr_addr L bp + (a - ptr_addr L bp)) with a in Q6 by lia.
             split; [exact Q6|]. split; intros _.
             + assert (Hn5 : ~ scratch_k B OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.RS_STACK (ms_regs ms4) a).
               { unfold scratch_k. rewrite Hspm4. pose proof (mr_blocks_range B MR LAWS L A mem md bp n HMR Hb).
                 intros [Hs|Hs]; [lia | exact (ERRNO_blk L3 A3 mem5 md3 bp n (a - ptr_addr L bp) HMR5 K3 ltac:(lia) ltac:(rewrite K4; replace (ptr_addr L bp + (a - ptr_addr L bp)) with a by lia; exact Hs))]. }
               apply (proj2 (proj2 (Om5 a Ha Hn5))). pose proof (BW mem5 md3 L3 A3 bp n (a - ptr_addr L bp) HMR5 K3 ltac:(lia)) as Bw.
               rewrite K4 in Bw. replace (ptr_addr L bp + (a - ptr_addr L bp)) with a in Bw by lia. exact Bw.
             + pose proof (BW (ms_mem ms4) md2 L2 A2 bp n (a - ptr_addr L bp) HMR4' K1 ltac:(lia)) as Bw.
               rewrite K2 in Bw. replace (ptr_addr L bp + (a - ptr_addr L bp)) with a in Bw by lia. exact Bw. }
set (r := bv_unsigned (getr regs5 10)) in *.
         assert (Rr : 4096 <= r <= 2 ^ 47) by (pose proof (YM05.alloc_ceiling_val); lia).
         exists (fun _ => Z_to_bv 64 0). split; [|split; [|split]].
         ++ intros x Hx Hn1 Hn2 Hn3. split; [exact Hn3|].
            unfold Exg in Hn3. apply UN5; [exact Hx | tauto | tauto |].
            destruct (Z_lt_le_dec x alloc_ceiling) as [Hl|Hl]; [|left; exact Hl]. right.
            destruct (Classical_Prop.classic (in_img B x)) as [Hi|Hi]; [left; exact Hi|]. right.
            destruct (Classical_Prop.classic (in_blk (HS L A mem md) x)) as [Hb|Hb]; [exact Hb|].
            exfalso. apply Hn3. left. split; [lia|]. split; [exact Hi | exact Hb].
         ++ intros x Hx Hns. assert (Hr' : 0 <= x < 2 ^ 64) by (apply Wrange2; exact Hx).
            destruct Hx as [Hs|Hw].
            ** unfold scratch_k in Hs, Hns. change (s_regs s0s) with regs in Hs. rewrite Hspm4 in Hns.
               assert (Hx' : sp0 - GBstk <= x < sp0) by (destruct Hs as [Hs|Hs]; [exact Hs | exfalso; apply Hns; right; exact Hs]).
               apply (proj1 (proj2 (UN5 x Hr' ltac:(intros Q'; pose proof (SPG x Q'); lia) ltac:(lia) ltac:(left; lia)))).
               apply Hscr4'. unfold scratch_k. change (s_regs s0s) with regs. left. exact Hx'.
            ** unfold W2, K.W1 in Hw. destruct Hw as [[Hw|Hw]|Hw]; [| |exact (ap_w _ x Hw)];
                 apply (proj2 (proj2 (Om5 x Hr' Hns))).
               --- destruct (KB pF nF HinF) as (_ & K3 & _ & K4).
                   pose proof (BW mem5 md3 L3 A3 pF nF (x - ptr_addr L pF) HMR5 K3 ltac:(lia)) as Bw.
                   rewrite K4 in Bw. replace (ptr_addr L pF + (x - ptr_addr L pF)) with x in Bw by lia. exact Bw.
               --- destruct (KB pC nC HinC) as (_ & K3 & _ & K4).
                   pose proof (BW mem5 md3 L3 A3 pC nC (x - ptr_addr L pC) HMR5 K3 ltac:(lia)) as Bw.
                   rewrite K4 in Bw. replace (ptr_addr L pC + (x - ptr_addr L pC)) with x in Bw by lia. exact Bw.
         ++ assert (CB4 : combine (map skel (ss_mem (bss M4))) scs0 = combine K.SKS scs0) by (vm_compute; reflexivity).
            assert (T5 : forall a, 0 <= a < 2 ^ 64 -> ~ scratch_k B OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.RS_STACK (ms_regs ms4) a ->
              ~ static_owned B a -> ~ (ms_ctx B <= a < ms_ctx B + CTX_SIZE) ->
              (alloc_ceiling <= a \/ in_img B a \/ (exists bp n, In (bp, n) (user_blocks A) /\ ptr_addr L bp <= a < ptr_addr L bp + n)) ->
              mbyte zsegs mem5 a = mbyte zsegs (ms_mem ms4) a /\ (writable_at zsegs (ms_mem ms4) a <-> writable_at zsegs mem5 a)).
            { intros a Ha Hn Hst Hcx Hc. destruct (Om5 a Ha Hn) as [O1 O2]. destruct (UN5 a Ha Hst Hcx Hc) as [S1' S2'].
              split; [congruence|]. rewrite S2'. exact O2. }
            unfold reentry_obl. split; [|split; [|split; [|split; [|split; [|split]]]]].
            ** intros rg dr ad Hin o Ho Hd. destruct (DRC0 E4' M4 EA4' CB4 rg dr ad Hin) as (_ & Qr).
               destruct Qr as [(Qb & Qv & Ql & Qh & _ & _ & Qd)|[(Qb & Qv & Ql & Qh & Qd)|[(Qb & Qv & Ql & Qh & Qd)|
                 [(Qb & Qv & Ql & Qh & Qd)|(Qb & Qv & Ql & Qh & Qd)]]]]; rewrite Ql, Qh in Ho; rewrite Qv.
               --- rewrite Qd in Hd. cbn in Hd. destruct ((-96 <=? o) && (o <? -80)) eqn:Eo; [discriminate Hd|].
                   apply andb_false_iff in Eo as [Eo|Eo]; [apply Z.leb_gt in Eo | apply Z.ltb_ge in Eo]; [lia|].
                   apply T5; [lia | | intros Q'; pose proof (SPG _ Q'); lia | lia | left; lia].
                   unfold scratch_k. rewrite Hspm4. intros [Hs|Hs]; lia.
               --- apply T5; [lia | | intros Q'; pose proof (SPG _ Q'); lia | lia |].
                   +++ unfold scratch_k. rewrite Hspm4. intros [Hs|Hs]; [lia | exact (NSW (c + o) ltac:(lia) Hs)].
                   +++ right; right. exists pC9, nC9. split; [exact HinC9 | lia].
               --- apply T5; [lia | | intros Q'; pose proof (SPG _ Q'); lia | lia |].
                   +++ unfold scratch_k. rewrite Hspm4. intros [Hs|Hs]; [lia | exact (NSW (f + o) ltac:(lia) Hs)].
                   +++ right; right. exists pF, nF. split; [exact HinF | lia].
               --- assert (Hro' : ro_cell FFGB_ROP o) by (apply ro_cell_in; exists FFGB_DECODER, 192; split; [right; left; reflexivity | lia]).
                   destruct (ffgb_ro_lowP o Hro') as [Ro1 Ro2]. destruct (ro_plain o Hro') as (Pl1 & Pl2 & Pl3).
                   rewrite Z.add_0_l. apply T5; [lia | | exact Pl2 | exact Pl3 | right; left; exact Pl1].
                   unfold scratch_k. rewrite Hspm4. intros [Hs|Hs]; [lia | exact (Ro2 Hs)].
               --- assert (Hro' : ro_cell FFGB_ROP o) by (apply ro_cell_in; exists FFGB_DESCP, 112; split; [left; reflexivity | lia]).
                   destruct (ffgb_ro_lowP o Hro') as [Ro1 Ro2]. destruct (ro_plain o Hro') as (Pl1 & Pl2 & Pl3).
                   rewrite Z.add_0_l. apply T5; [lia | | exact Pl2 | exact Pl3 | right; left; exact Pl1].
                   unfold scratch_k. rewrite Hspm4. intros [Hs|Hs]; [lia | exact (Ro2 Hs)].
            ** intros rg dr ad Hin o Ho Hd. destruct (DRC0 E4' M4 EA4' CB4 rg dr ad Hin) as (_ & Qr).
               destruct Qr as [(Qb & Qv & Ql & Qh & Qwl & Qwh & Qd)|[(_ & _ & _ & _ & Qd)|[(_ & _ & _ & _ & Qd)|
                 [(_ & _ & _ & _ & Qd)|(_ & _ & _ & _ & Qd)]]]]; rewrite Qd in Hd; try discriminate Hd.
               cbn in Hd. destruct ((-96 <=? o) && (o <? -80)) eqn:Eo; [|discriminate Hd].
               apply andb_true_iff in Eo as [Eo1 Eo2]. apply Z.leb_le in Eo1. apply Z.ltb_lt in Eo2.
               rewrite Qv. apply Hscr5. cbn [sc_stk OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.S_refstruct_alloc0]. unfold scratch_k. rewrite Hspm4. left.
               rewrite RSV. lia.
            ** intros rg dr ad Hin. destruct (DRC0 E4' M4 EA4' CB4 rg dr ad Hin) as (Qa & _). rewrite Qa. constructor.
            ** constructor.
            ** exact I.
            ** intros rg y _ [].
            ** cbn [atoms_ok rs_fa]. unfold afact_ok. cbn [af_lo af_hi af_al2].
               replace (ew (env_post E4' 584 regs5 (fun _ => Z_to_bv 64 0)) 594) with (getr regs5 (Z_to_bv 5 (Z.of_nat 10)))
                 by (symmetry; exact (env_post_reg E4' 584 regs5 _ 10 ltac:(lia))).
               change (getr regs5 (Z_to_bv 5 (Z.of_nat 10))) with (getr regs5 10). fold r. rewrite Z.mod_1_r. repeat split; lia.
         ++ intros ms5' Hm5 HFI5'. change (post_bx M4 (FG + 692) 584 scs0 [] rs_fa) with Q5 in HFI5'.
            set (E5 := env_post E4' 584 regs5 (fun _ => Z_to_bv 64 0)) in *.
            assert (EA5 : forall n, (n < 210)%nat -> ew E5 n = ew E0s n)
              by (intros n Hn; unfold E5; rewrite (proj1 (env_post_agree E4' 584 regs5 _) n ltac:(lia)); apply EA4'; exact Hn).
            pose proof HFI5' as (_ & _ & HMR5' & _).
            destruct (mr_model B MR LAWS _ _ _ _ HMR5') as (Hh5 & Hlz5 & _).
            assert (FWG3 : forall m md', MR L3 A3 m md' -> forall x, (f <= x < f + 424 \/ c + 12 <= x < c + 144) -> ~ owned B L3 A3 x).
            { intros m md' HM x Hx. destruct Hx as [Hx|Hx].
              - destruct (KB pF nF HinF) as (_ & K3 & _ & K4).
                destruct (mr_blocks B MR LAWS L3 A3 m md' pF nF (x - ptr_addr L pF) HM K3 ltac:(lia)) as (_ & _ & _ & Hn).
                rewrite K4 in Hn. replace (ptr_addr L pF + (x - ptr_addr L pF)) with x in Hn by lia. exact Hn.
              - destruct (KB pC nC HinC) as (_ & K3 & _ & K4).
                destruct (mr_blocks B MR LAWS L3 A3 m md' pC nC (x - ptr_addr L pC) HM K3 ltac:(lia)) as (_ & _ & _ & Hn).
                rewrite K4 in Hn. replace (ptr_addr L pC + (x - ptr_addr L pC)) with x in Hn by lia. exact Hn. }
            apply (FI_seg_un API AX sgtbl sgtbl_ok_z s0s E0s 210 GBstk W2c Exc W2dec Wrange2 L3 A3 md3 E5 Q5 ms5' M5 600 [FG + 844] 8 Q HFI5' m5_eq
              ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
            ** intros a Ha. destruct (WIN E5 Q5 a EA5 ltac:(vm_compute; reflexivity) Ha) as [Hs|Hw].
               --- left. unfold scratch_k. change (s_regs s0s) with regs. left. lia.
               --- right. left. exact Hw.
            ** intros a Ha. right. destruct (WIN E5 Q5 a EA5 ltac:(vm_compute; reflexivity) Ha) as [Hs|Hw].
               --- intros Ho. pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR5' Ho). lia.
               --- unfold K.W1 in Hw. exact (FWG3 _ _ HMR5' a ltac:(lia)).
            ** exact Hh5.
            ** exact Hlz5.
            ** intros E6 ms6 HFI6 HA6 UN6.
               assert (EA56 : forall n, (n < 648)%nat -> ew E6 n = ew E5 n) by (intros n Hn; apply (proj1 HA6); vm_compute; lia).
               assert (EE : forall n, (n < 584)%nat -> ew E6 n = ew E4' n)
                 by (intros n Hn; rewrite EA56 by lia; unfold E5; exact (proj1 (env_post_agree E4' 584 regs5 _) n Hn)).
               assert (EE4 : forall n, (n < 520)%nat -> ew E4' n = ew E3 n)
                 by (intros n Hn; rewrite (proj1 HA4 n ltac:(vm_compute; lia)); unfold E4; exact (proj1 (env_post_agree E3 520 regs4 _) n Hn)).
               apply (K5 L3 A3 md3 E6 ms6 L2 A2 md2 h2 (ms_mem ms4) h3 r HFI6).
               --- intros n Hn. rewrite EE by lia. exact (EA4' n Hn).
               --- destruct ATM3 as (a1 & a2 & a3 & a4 & a5 & a6 & a7 & a8 & a9 & a10 & Hv & T0 & T1 & T2 & T3 & T4 & T5' & T6 & T7 & T8).
                   exists a1, a2, a3, a4, a5, a6, a7, a8, a9, a10. split; [exact Hv|].
                   rewrite !EE, !EE4 by lia. exact (conj T0 (conj T1 (conj T2 (conj T3 (conj T4 (conj T5' (conj T6 (conj T7 T8)))))))).
               --- destruct G2 as (Q1' & Q2' & Q3' & (q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & N1 & N2 & N3 & Bu1 & Bu2 & Bu3 &
                     X0 & X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8) & Q5' & Q6' & Q7' & Q8').
                   split; [exact Q1'|]. split; [exact Q2'|]. split; [exact Q3'|].
                   split; [|exact (conj Q5' (conj Q6' (conj Q7' Q8')))].
                   exists q1, q2, q3, q4, q5, q6, q7, q8, q9. rewrite !EE, !EE4 by lia.
                   repeat (split; [assumption|]). exact X8.
               --- exact HMR4'.
               --- exact MEM4.
               --- exact OL5.
               --- exact OA5.
               --- exact Omd5.
               --- exact Hret5c.
               --- rewrite EA56 by lia. unfold E5. change 594%nat with (584 + 10)%nat. rewrite env_post_reg by lia.
                   unfold r. symmetry. apply Z_to_bv_bv_unsigned.
               --- intros x Hx Hns Hw1.
                   assert (Hnw : ~ in_win E5 Q5 x).
                   { intros Hi. destruct (WIN E5 Q5 x EA5 ltac:(vm_compute; reflexivity) Hi) as [Hs|Hw]; [|exact (Hw1 Hw)].
                     apply Hns. unfold scratch_k. left. lia. }
                   destruct (mb_eq' (ms_mem ms5') (ms_mem ms6) x (UN6 x Hx Hnw)) as [Q1' _]. rewrite Q1', Hm5.
                   symmetry. exact (proj1 (Om5 x Hx (NCS5 x Hx Hns))).
Qed.
End p.
End c.
End NativeWorldImage.
