(* SPDX-License-Identifier: MIT *)
(* FgbSokP_6: PROVED: ffgb_ok_run, ffgb_ok_holds_P7, ffgb_ok_holds_P.
   Content: ff_get_buffer's SUCCESS contract with fuzz_get_buffer2's contract S_fgb2_okd_P as a
   hypothesis (FGB), the decoder's row widths rowY / rowC under ROWS; post GBok_e7P (revision 2), GBok_e6P by weakening.
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FgbSokP_6.v (logical
   NativeWorld.Exp.Ffgb3.FgbSokP_6); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/Codec/Gb411/FgbSok411_6.v;
   generator chain: runs/ffgb-post-strength/scripts/gen.py (HAND rewrites + SUBS + POST edits, asserted).
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
(* Revision 3 (runs/sets-rev3, B068): call flags gfl in Harg; ffgb_ok_holds_flP7 (any flags); ffgb_ok_holds_P7 / ffgb_ok_holds_P derived at 0.  Source runs/sets-rev3/ffgb3/src/ from the recorded edits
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbSok2 FgbSegUn FgbSok3 FgbProps2 FgbEinv3 FgbEinv4 FgbSok4 FgbRes FgbG2d FgbSok5.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0r.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216SpecNl.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbFuzz3.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec5 FgbOkAux FgbOkPre FfgbSpec6.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FgbOkPreP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbSokP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FgbSP FgbSokP_2 FgbSokP_3 FgbSokP_4 FgbSokP_5.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigG.Fg2ArG OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigG.SokDims.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require GbFmt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import Fg2SpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import Fg2CbSpecP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbGenP FfgbStrP.
Import ListNotations.
Open Scope Z_scope.

Module K := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FgbSokP.
Module G := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Chainr2.
Module MC := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.

(* the frame bytes outside FRAME_W2: literal chunks, the same at entry ([fdx_chunks]) and at the return
   ([final_frame]) *)
Definition fnw : list chunk :=
  [mkChunk 112 (CZero 4); mkChunk 132 (CZero 4); mkChunk 144 (CVal 8 (SLit (2 ^ 63))); mkChunk 152 (CVal 8 (SLit (2 ^ 32)));
   mkChunk 160 (CZero 8); mkChunk 176 (CZero 8); mkChunk 248 (CZero 28); mkChunk 300 (CZero 4);
   mkChunk 304 (CVal 8 (SLit (2 ^ 63))); mkChunk 312 (CZero 64); mkChunk 384 (CZero 24); mkChunk 420 (CZero 4)].
Lemma fnw_final : cover_ok final_frame fnw = true. Proof. vm_compute. reflexivity. Qed.
Lemma fnw_entry : cover_ok fdx_chunks fnw = true. Proof. vm_compute. reflexivity. Qed.
Lemma fnw_cover : forall i, 0 <= i < 424 ->
  (exists o n, In (o, n) FRAME_W2 /\ o <= i < o + n) \/ (exists ch, In ch fnw /\ covers ch i = true).
Proof.
assert (C : forallb (fun k => existsb (fun on => (fst on <=? Z.of_nat k) && (Z.of_nat k <? fst on + snd on)) FRAME_W2 ||
   existsb (fun ch => covers ch (Z.of_nat k)) fnw) (seq 0 424) = true) by (vm_compute; reflexivity).
intros i Hi. rewrite forallb_forall in C. specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
apply orb_prop in C as [C|C].
- left. apply existsb_exists in C as ((o, n) & Hin & Hc). apply andb_prop in Hc as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
  exists o, n. cbn [fst snd] in *. split; [exact Hin | lia].
- right. apply existsb_exists in C. exact C.
Qed.
Lemma fnw_lit : forall ch, In ch fnw -> lit_chunk ch = true.
Proof.
assert (C : forallb lit_chunk fnw = true) by (vm_compute; reflexivity).
intros ch Hch. rewrite forallb_forall in C. exact (C ch Hch).
Qed.
(* avctx's chunks at the return *)
Definition final_ctx : list chunk := Eval vm_compute in r_chunks (nth 1 (ss_mem (bss M5)) sctx).
Lemma final_ctx_eq : r_chunks (nth 1 (ss_mem (bss M5)) sctx) = final_ctx. Proof. vm_compute. reflexivity. Qed.
Lemma final_frame_eq : r_chunks (nth 2 (ss_mem (bss M5)) sfr) = final_frame. Proof. vm_compute. reflexivity. Qed.
Lemma find_in : forall (l : list chunk) off ch, find (fun c => Z.eqb (c_off c) off) l = Some ch -> In ch l.
Proof. intros l off ch H. exact (proj1 (find_some _ _ H)). Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma ro_ap : forall x, ro_cell FFGB_ROP x -> ~ (ALLOC_PIXELS_G <= x < ALLOC_PIXELS_G + 8).
Proof.
intros x Hx. apply ro_cell_in in Hx as (a & n & Hin & Hr).
assert (C : forallb (fun an => (fst an + snd an <=? ALLOC_PIXELS_G) || (ALLOC_PIXELS_G + 8 <=? fst an)) FFGB_ROP = true)
  by (vm_compute; reflexivity).
rewrite forallb_forall in C. specialize (C (a, n) Hin). cbn [fst snd] in C.
apply orb_prop in C as [C|C]; apply Z.leb_le in C; lia.
Qed.

Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Hypothesis CTXO : forall L A m md x, MR L A m md -> ctxX x -> owned B L A x.
Variables (rowY rowC : Z -> Z).
Hypothesis ROWS : forall w, 1 <= w < 2 ^ 21 -> 0 <= rowY w <= GbFmt.ls0f Params.pf w /\ 0 <= rowC w <= GbFmt.ls12f Params.pf w.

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
Hypothesis FGB : s_holds API (S_fgb2_okd_P (AL_PREP Params.PIXDESC Params.AL_JT) b0 CA_av_buffer_default_free FGstk) FGB2.
Variables (RUstk gv : Z).
Hypothesis RU : s_holds API (S_rs_unref_null RUstk) FFGB_RS_UNREF.
Hypothesis STKU : 16 <= RUstk /\ 80 + RUstk <= GBstk.
Hypothesis RS : s_holds API OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.S_refstruct_alloc0 FFGB_RS_ALLOC.
Hypothesis STKR : 80 + OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.RS_STACK <= GBstk.
Hypothesis HROOM : room (rb_fgb2_P b0 w ht) 72.
Hypothesis ERRNO_blk : forall L A m md p n i, MR L A m md -> In (p, n) (user_blocks A) -> 0 <= i < n ->
  ~ (errno_addr B <= ptr_addr L p + i < errno_addr B + 4).
Hypothesis HRSC : word_mem zsegs mem OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXA OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.MAXV /\
  (forall i, 0 <= i < 4 -> mbyte zsegs mem (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.REPL + i) = Some (Z_to_bv 8 0)) /\
  word_mem zsegs mem OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RsRun.RSGOT gv /\ 0 <= gv < 2 ^ 64.
Hypothesis Hgv : gv = CA_av_free.
Variable sar_ok : Z -> Z -> Z -> Prop.
Variable GBpre' : hstate -> Z * Z -> Prop.

Local Notation s0s := (@K.s0s fx L A regs mem md).
Local Notation E0s := (@K.E0s fx regs w ht maxp pt fl).
Local Notation W1 := (K.W1 c f).
Local Notation W2c := (W2 c f).
Local Notation Exc := (Exg L A mem md).
Local Notation sp0 := (spZ regs).
Local Notation SOK := (S_ff_get_buffer_nrP rowY rowC GBstk GBpre' (GBok_e7P sar_ok MC.mchain)).

Theorem ffgb_ok_run :
  SR zsegs (mkCfg (@K.ms0s _ fx regs mem) md) (fc_out (to_fc API SOK) (FS fx L A regs mem md) (c, f, w, ht)).
Proof.
pose proof Hpre as (Hro & Hfro & Hc0 & Hc1 & Hf0 & Hf1 & Ha0 & Ha1 & Hl0 & Hl1 & D1 & D2 & D3 & D4 & D5 & D6 &
  H12 & H16 & Hw4 & Hh4 & Hwh8 & Hcw4 & Hch4 & H136 & H408 & H536 & H720 & H792 & Rw & Rh & Rm & Hsz &
  H40 & H64 & H128 & H784 & H856 & Hsdp & Hi56 & Hp56 & Hvals & ((Hdf & Hd96) & Hpt & Hfl & Rpt & Rfl) & (pF & nF & HinF & HFb1 & HFb2) &
  (pC & nC & HinC & HCb1 & HCb2)).
destruct (K.sok_dims w ht maxp Rw Rh Rm Hsz) as (Rw' & Rh' & Rwh & Rfa); clear Rw Rh; rename Rw' into Rw; rename Rh' into Rh.
cbn [h_mem h_L h_A] in HinF, HFb1, HFb2, HinC, HCb1, HCb2.
assert (Ha0' : 4096 <= avci) by (destruct Ha0; lia). assert (Hl0' : 4096 <= lpp) by (destruct Hl0; lia).
clear Ha0 Hl0 D2 D3 D4 D5 D6. (* the disjunctions are not needed here; fewer disjunctions for lia *)
pose proof Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & Hlast).
pose proof YM05.alloc_ceiling_val as ACV. pose proof eimg as EIMG.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) in Rsp.
destruct STK as (S1 & S2 & S3).
apply (sok_m5 API AX ERRNO_LOW L A regs mem md c f w ht maxp avci lpp CSstk GBstk pt fl gfl CS (conj S1 (conj S2 S3)) Hfrm Harg Hcp Hpre FP STKP
  b0 FGstk alloc maxa STKG STKG16 Hcls FGB RUstk gv RU STKU RS STKR HROOM ERRNO_blk HRSC).
intros L3 A3 md3 E5 ms5 L2 A2 md2 h2 m4 h3 r HFI EA5 ATM G2 HMR4 MEM4 OL OA Omd Hret5 E594 MEM5.
set (memF := ms_mem ms5) in *.
(* hide disjunctive placement facts from lia *)
pose proof Hcls as (_ & _ & _ & _ & _ & _ & HPIX & _).
clear Hpre Hcls HRSC.
pose proof HFI as (HS5 & _ & HMR5 & Hout5 & Hscr5 & HW5 & _).
pose proof HS5 as ((HF5 & _) & _).
pose proof HF5 as (_ & _ & _ & _ & _ & _ & _ & HM5 & _).
pose proof (st_okF_regs_ok zsegs E5 _ ms5 HF5) as R5.
destruct (mr_model B MR LAWS _ _ _ _ HMR5) as (Hh5 & Hlz5 & _).
assert (W10 : ew E0s 10 = Z_to_bv 64 c) by (unfold K.E0s; rewrite h_ew_r by lia; exact (Harg 0%nat c eq_refl ltac:(lia))).
assert (W11 : ew E0s 11 = Z_to_bv 64 f) by (unfold K.E0s; rewrite h_ew_r by lia; exact (Harg 1%nat f eq_refl ltac:(lia))).
assert (Bf : base_val E5 (Some 11%nat) = f) by (cbn [base_val]; rewrite EA5 by lia; rewrite W11; apply U64e; lia).
assert (Bc : base_val E5 (Some 10%nat) = c) by (cbn [base_val]; rewrite EA5 by lia; rewrite W10; apply U64e; lia).
assert (CF : Forall (chunk_ok zsegs E5 memF f) final_frame).
{ assert (Hn : nth_error (ss_mem (bss M5)) 2 = Some (nth 2 (ss_mem (bss M5)) sfr)) by (vm_compute; reflexivity).
  destruct (mem_ok_region zsegs E5 memF _ _ HM5 (nth_error_In _ _ Hn)) as (_ & _ & _ & Hc).
  replace (r_base (nth 2 (ss_mem (bss M5)) sfr)) with (Some 11%nat) in Hc by (vm_compute; reflexivity).
  rewrite Bf, final_frame_eq in Hc. exact Hc. }
assert (CC : Forall (chunk_ok zsegs E5 memF c) final_ctx).
{ assert (Hn : nth_error (ss_mem (bss M5)) 1 = Some (nth 1 (ss_mem (bss M5)) sctx)) by (vm_compute; reflexivity).
  destruct (mem_ok_region zsegs E5 memF _ _ HM5 (nth_error_In _ _ Hn)) as (_ & _ & _ & Hc).
  replace (r_base (nth 1 (ss_mem (bss M5)) sctx)) with (Some 10%nat) in Hc by (vm_compute; reflexivity).
  rewrite Bc, final_ctx_eq in Hc. exact Hc. }
assert (FA8 : forall off n z, find (fun ch => Z.eqb (c_off ch) off) final_frame = Some (mkChunk off (CVal 8 (SOff n 0))) ->
   ew E5 n = Z_to_bv 64 z -> 0 <= z < 2 ^ 64 -> fld (HS L3 A3 memF md3) 8 (f + off) z).
{ intros off n z Hf Hv Hz. rewrite Forall_forall in CF.
  refine (chunk_fld8 E5 memF f off (SOff n 0) z Hz _ _); [rewrite denot_off0; exact Hv | exact (CF _ (find_in _ _ _ Hf))]. }
assert (FA4 : forall off n z, find (fun ch => Z.eqb (c_off ch) off) final_frame = Some (mkChunk off (CVal 4 (SOff n 0))) ->
   ew E5 n = Z_to_bv 64 z -> 0 <= z < 2 ^ 32 -> fld (HS L3 A3 memF md3) 4 (f + off) z).
{ intros off n z Hf Hv Hz. rewrite Forall_forall in CF.
  refine (chunk_fld4 E5 memF f off (SOff n 0) z Hz _ _); [rewrite denot_off0; exact Hv | exact (CF _ (find_in _ _ _ Hf))]. }
assert (FL : forall off n v, lit_fld_ok final_frame off n v = true -> fld (HS L3 A3 memF md3) n (f + off) v)
  by (intros off n v H; exact (lit_fld E5 memF f final_frame off n v H CF)).
(* the heap view at the return *)
set (m' := mmerge (sp0 - GBstk) sp0 mem (mmerge (errno_addr B) (errno_addr B + 4) mem memF)).
assert (MIN : forall a, 0 <= a < 2 ^ 64 -> scratch_k B GBstk regs a ->
  mbyte zsegs m' a = mbyte zsegs mem a /\ (writable_at zsegs mem a <-> writable_at zsegs m' a)).
{ intros a Ha Hs. apply mb_eq'. unfold m'. unfold scratch_k in Hs.
  destruct (Classical_Prop.classic (sp0 - GBstk <= a < sp0)) as [H|H]; [rewrite mmerge_in by (rewrite U64e by lia; lia); reflexivity|].
  rewrite mmerge_out by (rewrite U64e by lia; exact H). rewrite mmerge_in by (rewrite U64e by lia; tauto). reflexivity. }
assert (MOUT : forall a, 0 <= a < 2 ^ 64 -> ~ scratch_k B GBstk regs a ->
  mbyte zsegs m' a = mbyte zsegs memF a /\ (writable_at zsegs memF a <-> writable_at zsegs m' a)).
{ intros a Ha Hs. unfold scratch_k in Hs. apply mb_eq'. unfold m'.
  rewrite mmerge_out by (rewrite U64e by lia; tauto). rewrite mmerge_out by (rewrite U64e by lia; tauto). reflexivity. }
assert (TRm : forall y, 0 <= y < alloc_ceiling -> ~ (errno_addr B <= y < errno_addr B + 4) ->
  mbyte zsegs m' y = mbyte zsegs memF y /\ (writable_at zsegs memF y <-> writable_at zsegs m' y)).
{ intros y Hy Ne. apply MOUT; [lia|]. unfold scratch_k. intros [Hs|Hs]; [lia | exact (Ne Hs)]. }
assert (FT : forall n off v, 0 <= off -> 0 <= n -> off + n <= 424 -> fld (HS L3 A3 memF md3) n (f + off) v ->
  fld (HS L3 A3 m' md3) n (f + off) v).
{ intros n off v H0 H1 H2 F. apply (fld_bytes (HS L3 A3 memF md3) _ n _ v H1); [|exact F]. intros k Hk. cbn [h_mem].
  exact (proj1 (TRm (f + off + k) ltac:(lia) ltac:(lia))). }
(* fuzz_get_buffer2's outcome and the refstruct allocation's post *)
destruct G2 as (OL2 & OA2 & Omd2 & (pr1 & pb1 & pd1 & pr2 & pb2 & pd2 & pr3 & pb3 & pd3 & N1 & N2 & N3 & Bu1 & Bu2 & Bu3 &
  X0 & X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & DIST12 & DIST13 & DIST) & Hkeep & Hres2 & (l9 & Hch9 & Hl9) & (vm2 & Hvm2)).
unfold G.new3 in N1, N2, N3. rewrite OA2 in N1, N2, N3. cbn [h_A] in N1, N2, N3.
destruct N1 as (Ir1 & Nr1 & Ib1 & Nb1 & Id1 & Nd1). destruct N2 as (Ir2 & Nr2 & Ib2 & Nb2 & Id2 & Nd2).
destruct N3 as (Ir3 & Nr3 & Ib3 & Nb3 & Id3 & Nd3).
assert (DISTp : pd2 <> pd3) by (intros E; apply DIST; rewrite E; reflexivity). clear DIST.
assert (DISTp12 : pd1 <> pd2) by (intros E; apply DIST12; rewrite E; reflexivity). clear DIST12.
assert (DISTp13 : pd1 <> pd3) by (intros E; apply DIST13; rewrite E; reflexivity). clear DIST13.
unfold G.buf3 in Bu1, Bu2, Bu3. rewrite OL2 in Bu1, Bu2, Bu3.
pose proof Hret5 as Hret5'. cbn [sc_ret OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.S_refstruct_alloc0] in Hret5'.
destruct Hret5' as (p3 & l1 & l2 & Ub3 & Ub2 & Hr5 & Hres3 & Hfr3 & R0 & R8 & R16 & R24 & Hz & Hst).
cbn [h_L h_A h_md h_mem] in Ub2, Hst. rewrite OA in Ub3, Hst. rewrite OL in Hr5, R0, R8, R16, R24.
assert (E72 : 40 + 32 = 72) by reflexivity. rewrite ?E72 in Ub3, Hst.
destruct Hfr3 as (HWF3 & Hbd3 & _ & Hpa3 & Hvm3 & C5 & C6). cbn [h_L h_A h_md h_mem] in Hpa3, C5, C6, Hvm3.
rewrite OA in HWF3, Hbd3, Hpa3, C5, C6. rewrite OL in Hpa3, C5. rewrite Omd in Hvm3.
assert (IN3 : forall p n, In (p, n) (user_blocks A2) -> In (p, n) (user_blocks A3)).
{ intros p n Hp. rewrite Ub3. rewrite Ub2 in Hp. apply in_app_or in Hp as [Hp|Hp]; apply in_or_app; [left; exact Hp | right; right; exact Hp]. }
assert (In3 : In (p3, 72) (user_blocks A3)) by (rewrite Ub3; apply in_or_app; right; left; reflexivity).
assert (AL3 : forall p n, In (p, n) (user_blocks A2) -> ptr_addr L3 p = ptr_addr L2 p) by (intros p n Hp; exact (Hpa3 p n Hp (IN3 p n Hp))).
assert (KB : forall p n, In (p, n) (user_blocks A) -> In (p, n) (user_blocks A2) /\ In (p, n) (user_blocks A3) /\
  ptr_addr L2 p = ptr_addr L p /\ ptr_addr L3 p = ptr_addr L p).
{ intros p n Hp. destruct (Hkeep p n Hp) as [K1 K2]. split; [exact K1|]. split; [exact (IN3 p n K1)|]. split; [exact K2|].
  rewrite (AL3 p n K1). exact K2. }
assert (Np3 : ~ In (p3, 72) (user_blocks A)).
{ intros Hp. apply (new_notin API L3 A3 memF md3 l1 l2 p3 72 HMR5 Ub3 ltac:(lia)). rewrite <- Ub2. exact (proj1 (KB _ _ Hp)). }
assert (NE : forall q k p n, ~ In (q, k) (user_blocks A) -> In (p, n) (user_blocks A) -> (q, k) <> (p, n))
  by (intros q k p n H1 H2 E; rewrite E in H1; exact (H1 H2)).
destruct (KB pF nF HinF) as (KF2 & KF3 & KF2a & KF3a). destruct (KB pC nC HinC) as (KC2 & KC3 & KC2a & KC3a).
(* sizes *)
pose proof (gb_ranges_P w ht Rw Rh Rwh) as (GR1 & GR2 & _ & _ & GR5 & GR6 & _).
pose proof (gb_ranges_P w ht Rw Rh Rwh) as (_ & _ & S12a & S12b & _).
assert (S12 : 73 <= sz12_P w ht /\ 73 <= sz0_P w ht) by lia.
(* new blocks of fuzz_get_buffer2 lie outside the frame and avctx->sw_pix_fmt *)
assert (NW2 : forall q k y, In (q, k) (user_blocks A2) -> ~ In (q, k) (user_blocks A) -> ptr_addr L2 q <= y < ptr_addr L2 q + k -> ~ W1 y).
{ intros q k y Hq Nq Hy Hw.
  pose proof (blk_disj API L2 A2 m4 md2 q k pF nF HMR4 Hq KF2 (NE q k pF nF Nq HinF)) as DF.
  pose proof (blk_disj API L2 A2 m4 md2 q k pC nC HMR4 Hq KC2 (NE q k pC nC Nq HinC)) as DC.
  rewrite KF2a in DF. rewrite KC2a in DC. unfold K.W1 in Hw. clear - Hy Hw DF DC HFb1 HFb2 HCb1 HCb2. lia. }
assert (NW3 : forall y, ptr_addr L3 p3 <= y < ptr_addr L3 p3 + 72 -> ~ W1 y).
{ intros y Hy Hw.
  pose proof (blk_disj API L3 A3 memF md3 p3 72 pF nF HMR5 In3 KF3 (NE p3 72 pF nF Np3 HinF)) as DF.
  pose proof (blk_disj API L3 A3 memF md3 p3 72 pC nC HMR5 In3 KC3 (NE p3 72 pC nC Np3 HinC)) as DC.
  rewrite KF3a in DF. rewrite KC3a in DC. unfold K.W1 in Hw. clear - Hy Hw DF DC HFb1 HFb2 HCb1 HCb2. lia. }
assert (TB2 : forall q k i, In (q, k) (user_blocks A2) -> ~ In (q, k) (user_blocks A) -> 0 <= i < k ->
  mbyte zsegs m' (ptr_addr L2 q + i) = mbyte zsegs (h_mem h2) (ptr_addr L2 q + i)).
{ intros q k i Hq Nq Hi. pose proof (mr_blocks_range B MR LAWS L2 A2 m4 md2 q k HMR4 Hq) as (Q1 & Q2).
  pose proof (ERRNO_blk L2 A2 m4 md2 q k i HMR4 Hq Hi) as NEr.
  pose proof (NW2 q k (ptr_addr L2 q + i) Hq Nq ltac:(lia)) as Nw.
  assert (Ny : ~ scratch_k B GBstk regs (ptr_addr L2 q + i)) by (unfold scratch_k; intros [Hs|Hs]; [lia | exact (NEr Hs)]).
  rewrite (proj1 (TRm (ptr_addr L2 q + i) ltac:(lia) NEr)).
  rewrite (MEM5 (ptr_addr L2 q + i) ltac:(lia) Ny Nw).
  pose proof (C6 q k i Hq (IN3 q k Hq) Hi (fun z => z)) as C6y. rewrite C6y.
  exact (MEM4 (ptr_addr L2 q + i) ltac:(lia) Ny Nw). }
assert (FB2 : forall q k a n v, In (q, k) (user_blocks A2) -> ~ In (q, k) (user_blocks A) -> ptr_addr L2 q <= a -> a + n <= ptr_addr L2 q + k ->
  0 <= n -> fld h2 n a v -> fld (HS L3 A3 m' md3) n a v).
{ intros q k a n v Hq Nq H1 H2 Hn F. apply (fld_bytes h2 _ n a v Hn); [|exact F]. intros j Hj. cbn [h_mem].
  replace (a + j) with (ptr_addr L2 q + (a + j - ptr_addr L2 q)) by lia. apply (TB2 q k); [exact Hq | exact Nq | lia]. }
assert (FB3 : forall a n v, ptr_addr L3 p3 <= a -> a + n <= ptr_addr L3 p3 + 72 -> 0 <= n -> fld h3 n a v -> fld (HS L3 A3 m' md3) n a v).
{ intros a n v H1 H2 Hn F. apply (fld_bytes h3 _ n a v Hn); [|exact F]. intros j Hj. cbn [h_mem].
  pose proof (mr_blocks_range B MR LAWS L3 A3 memF md3 p3 72 HMR5 In3) as (Q1 & Q2).
  pose proof (ERRNO_blk L3 A3 memF md3 p3 72 (a + j - ptr_addr L3 p3) HMR5 In3 ltac:(lia)) as NEr.
  replace (ptr_addr L3 p3 + (a + j - ptr_addr L3 p3)) with (a + j) in NEr by lia.
  assert (Ny : ~ scratch_k B GBstk regs (a + j)) by (unfold scratch_k; intros [Hs|Hs]; [lia | exact (NEr Hs)]).
  rewrite (proj1 (TRm (a + j) ltac:(lia) NEr)). exact (MEM5 (a + j) ltac:(lia) Ny (NW3 (a + j) ltac:(lia))). }
(* the plane blocks and the blocks holding the post's cells *)
pose proof (IN3 _ _ Id1) as Id1'. pose proof (IN3 _ _ Id2) as Id2'. pose proof (IN3 _ _ Id3) as Id3'.
pose proof (AL3 _ _ Id1) as ALd1. pose proof (AL3 _ _ Id2) as ALd2. pose proof (AL3 _ _ Id3) as ALd3.
pose proof (AL3 _ _ Ib1) as ALb1. pose proof (AL3 _ _ Ib2) as ALb2. pose proof (AL3 _ _ Ib3) as ALb3.
pose proof (AL3 _ _ Ir1) as ALr1. pose proof (AL3 _ _ Ir2) as ALr2. pose proof (AL3 _ _ Ir3) as ALr3.
set (x := GBX (ptr_addr L3 pd1) (ptr_addr L3 pd2) (ptr_addr L3 pd3) (GbFmt.ls0f Params.pf w) (GbFmt.ls12f Params.pf w) (GbFmt.ls12f Params.pf w)
  (ptr_addr L3 pd1 + sz0_P w ht) (ptr_addr L3 pd2 + sz12_P w ht) (ptr_addr L3 pd3 + sz12_P w ht)).
assert (PL : forall y, planes x y -> exists d s, In (d, s) (user_blocks A3) /\ ~ In (d, s) (user_blocks A) /\ 73 <= s /\
  ptr_addr L3 d <= y < ptr_addr L3 d + s).
{ intros y Hp. unfold planes, x in Hp. cbn [gd0 gd1 gd2 ge0 ge1 ge2] in Hp. destruct Hp as [Hp|[Hp|Hp]].
  - exists pd1, (sz0_P w ht). split; [exact Id1'|]. split; [exact Nd1|]. split; [lia | lia].
  - exists pd2, (sz12_P w ht). split; [exact Id2'|]. split; [exact Nd2|]. split; [lia | lia].
  - exists pd3, (sz12_P w ht). split; [exact Id3'|]. split; [exact Nd3|]. split; [lia | lia]. }
assert (NOTIN2 : forall q k d s y, In (q, k) (user_blocks A3) -> (k <= 72 \/ In (q, k) (user_blocks A)) ->
  In (d, s) (user_blocks A3) -> ~ In (d, s) (user_blocks A) -> 73 <= s ->
  ptr_addr L3 q <= y < ptr_addr L3 q + k -> ptr_addr L3 d <= y < ptr_addr L3 d + s -> False).
{ intros q k d s y Hq Hk Hd Nd Hs Hy1 Hy2.
  assert (Ne : (q, k) <> (d, s)) by (intros E; injection E as -> ->; destruct Hk as [Hk|Hk]; [lia | exact (Nd Hk)]).
  pose proof (blk_disj API L3 A3 memF md3 q k d s HMR5 Hq Hd Ne). lia. }
pose proof (IN3 _ _ Ib1) as Ib1'. pose proof (IN3 _ _ Ib2) as Ib2'. pose proof (IN3 _ _ Ib3) as Ib3'.
pose proof (IN3 _ _ Ir1) as Ir1'. pose proof (IN3 _ _ Ir2) as Ir2'. pose proof (IN3 _ _ Ir3) as Ir3'.
set (P := fun i : nat => match i with 0%nat => pd1 | 1%nat => pd2 | 2%nat => pd3 | 3%nat => pb1 | 4%nat => pb2 | 5%nat => pb3
  | 6%nat => pr1 | 7%nat => pr2 | 8%nat => pr3 | _ => p3 end).
set (ad := fun i => ptr_addr (h_L (HS L3 A3 m' md3)) (P i)).
assert (REG : forall y, Rg c f ad y -> exists q k, In (q, k) (user_blocks A3) /\ (k <= 72 \/ In (q, k) (user_blocks A)) /\
  ptr_addr L3 q <= y < ptr_addr L3 q + k).
{ intros y Hy. unfold Rg, ad, P in Hy. cbn [h_L] in Hy.
  destruct Hy as [Hy|[Hy|[Hy|[Hy|[Hy|[Hy|[Hy|[Hy|Hy]]]]]]]].
  - exists pF, nF. split; [exact KF3|]. split; [right; exact HinF|]. rewrite KF3a. lia.
  - exists pC, nC. split; [exact KC3|]. split; [right; exact HinC|]. rewrite KC3a. lia.
  - exists pb1, 48. split; [exact Ib1'|]. split; [left; lia | lia].
  - exists pb2, 48. split; [exact Ib2'|]. split; [left; lia | lia].
  - exists pb3, 48. split; [exact Ib3'|]. split; [left; lia | lia].
  - exists pr1, 24. split; [exact Ir1'|]. split; [left; lia | lia].
  - exists pr2, 24. split; [exact Ir2'|]. split; [left; lia | lia].
  - exists pr3, 24. split; [exact Ir3'|]. split; [left; lia | lia].
  - exists p3, 72. split; [exact In3|]. split; [left; lia | lia]. }
assert (NPX : forall y, Rg c f ad y -> 0 <= y < alloc_ceiling /\ ~ planes x y).
{ intros y Hy. destruct (REG y Hy) as (q & k & Hq & Hk & Hyq).
  pose proof (mr_blocks_range B MR LAWS L3 A3 memF md3 q k HMR5 Hq). split; [lia|].
  intros Hp. destruct (PL y Hp) as (d & s & Hd & Nd & Hs & Hyd). exact (NOTIN2 q k d s y Hq Hk Hd Nd Hs Hyq Hyd). }
assert (NPF : forall y, f <= y < f + 424 -> ~ planes x y) by (intros y Hy; apply (NPX y); unfold Rg; left; exact Hy).
(* ----- the post's cells in the return view ----- *)
destruct ATM as (pf & v1 & v2 & v3 & v4 & v5 & v6 & pts & dur & pfl & FV & A360 & A361 & A362 & A363 & A364 & A365 & A366 & A367 & A368).
pose proof FV as (V136 & V144 & V148 & V152 & V156 & V160 & V860 & Vpts & Vdur & Vpfl & Rpf & Rv1 & Rv2 & Rv3 & Rv4 & Rv5 & Rv6 & Rpts & Rdur & Rpfl).
assert (RL : 0 <= Z.lor fl (Z.land pfl 4) < 2 ^ 32).
{ destruct (land4_cases pfl ltac:(lia)) as [E|E]; rewrite E; [rewrite Z.lor_0_r; lia | pose proof (lor4_range fl ltac:(lia)); lia]. }
pose proof (mr_blocks_range B MR LAWS L2 A2 m4 md2 _ _ HMR4 Id1) as PRd1. pose proof (mr_blocks_range B MR LAWS L2 A2 m4 md2 _ _ HMR4 Id2) as PRd2.
pose proof (mr_blocks_range B MR LAWS L2 A2 m4 md2 _ _ HMR4 Id3) as PRd3.
pose proof (mr_blocks_range B MR LAWS L2 A2 m4 md2 _ _ HMR4 Ir1) as PRr1. pose proof (mr_blocks_range B MR LAWS L2 A2 m4 md2 _ _ HMR4 Ir2) as PRr2.
pose proof (mr_blocks_range B MR LAWS L2 A2 m4 md2 _ _ HMR4 Ir3) as PRr3.
pose proof (mr_blocks_range B MR LAWS L3 A3 memF md3 _ _ HMR5 In3) as PR3.
assert (FTb : forall n off v, ((0 <=? off) && (0 <=? n) && (off + n <=? 424)) = true -> fld (HS L3 A3 memF md3) n (f + off) v ->
  fld (HS L3 A3 m' md3) n (f + off) v).
{ intros n off v Hb F. apply andb_prop in Hb as [Hb H3]. apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3. exact (FT n off v H1 H2 H3 F). }
assert (FB2b : forall q k off n v, In (q, k) (user_blocks A2) -> ~ In (q, k) (user_blocks A) ->
  ((0 <=? off) && (0 <=? n) && (off + n <=? k)) = true -> fld h2 n (ptr_addr L2 q + off) v -> fld (HS L3 A3 m' md3) n (ptr_addr L2 q + off) v).
{ intros q k off n v Hq Nq Hb F. apply andb_prop in Hb as [Hb H3]. apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3.
  exact (FB2 q k (ptr_addr L2 q + off) n v Hq Nq ltac:(lia) ltac:(lia) H2 F). }
assert (FB2z : forall q k n v, In (q, k) (user_blocks A2) -> ~ In (q, k) (user_blocks A) ->
  ((0 <=? n) && (n <=? k)) = true -> fld h2 n (ptr_addr L2 q) v -> fld (HS L3 A3 m' md3) n (ptr_addr L2 q) v).
{ intros q k n v Hq Nq Hb F. apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2.
  exact (FB2 q k (ptr_addr L2 q) n v Hq Nq ltac:(lia) ltac:(lia) H1 F). }
assert (FB3b : forall off n v, ((0 <=? off) && (0 <=? n) && (off + n <=? 72)) = true ->
  fld h3 n (ptr_addr L3 p3 + off) v -> fld (HS L3 A3 m' md3) n (ptr_addr L3 p3 + off) v).
{ intros off n v Hb F. apply andb_prop in Hb as [Hb H3]. apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3.
  exact (FB3 (ptr_addr L3 p3 + off) n v ltac:(lia) ltac:(lia) H2 F). }
assert (FB3z : forall n v, ((0 <=? n) && (n <=? 72)) = true -> fld h3 n (ptr_addr L3 p3) v -> fld (HS L3 A3 m' md3) n (ptr_addr L3 p3) v).
{ intros n v Hb F. apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2. exact (FB3 (ptr_addr L3 p3) n v ltac:(lia) ltac:(lia) H1 F). }
assert (F0 : fld (HS L3 A3 m' md3) 8 (f + 0) (ptr_addr L2 pd1)) by (apply FT; [lia|lia|lia|]; apply (FA8 0 424%nat); [vm_compute; reflexivity | exact X0 | lia]).
assert (F8 : fld (HS L3 A3 m' md3) 8 (f + 8) (ptr_addr L2 pd2)) by (apply FT; [lia|lia|lia|]; apply (FA8 8 425%nat); [vm_compute; reflexivity | exact X1 | lia]).
assert (F16 : fld (HS L3 A3 m' md3) 8 (f + 16) (ptr_addr L2 pd3)) by (apply FT; [lia|lia|lia|]; apply (FA8 16 426%nat); [vm_compute; reflexivity | exact X2 | lia]).
assert (F64 : fld (HS L3 A3 m' md3) 4 (f + 64) (GbFmt.ls0f Params.pf w)) by (apply FT; [lia|lia|lia|]; apply (FA4 64 427%nat); [vm_compute; reflexivity | exact X3 | lia]).
assert (F68 : fld (HS L3 A3 m' md3) 4 (f + 68) (GbFmt.ls12f Params.pf w)) by (apply FT; [lia|lia|lia|]; apply (FA4 68 428%nat); [vm_compute; reflexivity | exact X4 | lia]).
assert (F72 : fld (HS L3 A3 m' md3) 4 (f + 72) (GbFmt.ls12f Params.pf w)) by (apply FT; [lia|lia|lia|]; apply (FA4 72 429%nat); [vm_compute; reflexivity | exact X5 | lia]).
assert (F184 : fld (HS L3 A3 m' md3) 8 (f + 184) (ptr_addr L2 pr1)) by (apply FT; [lia|lia|lia|]; apply (FA8 184 430%nat); [vm_compute; reflexivity | exact X6 | lia]).
assert (F192 : fld (HS L3 A3 m' md3) 8 (f + 192) (ptr_addr L2 pr2)) by (apply FT; [lia|lia|lia|]; apply (FA8 192 431%nat); [vm_compute; reflexivity | exact X7 | lia]).
assert (F200 : fld (HS L3 A3 m' md3) 8 (f + 200) (ptr_addr L2 pr3)) by (apply FT; [lia|lia|lia|]; apply (FA8 200 432%nat); [vm_compute; reflexivity | exact X8 | lia]).
assert (F96 : fld (HS L3 A3 m' md3) 8 (f + 96) f)
  by (apply FT; [lia|lia|lia|]; apply (FA8 96 11%nat); [vm_compute; reflexivity | (rewrite EA5 by lia; exact W11) | lia]).
assert (F120 : fld (HS L3 A3 m' md3) 4 (f + 120) pt)
  by (apply FT; [lia|lia|lia|]; apply (FA4 120 204%nat); [vm_compute; reflexivity | (rewrite EA5 by lia; exact (h_ew_x regs fp_regs _ 4%nat)) | lia]).
assert (F136 : fld (HS L3 A3 m' md3) 8 (f + 136) pts) by (apply FT; [lia|lia|lia|]; apply (FA8 136 360%nat); [vm_compute; reflexivity | exact A360 | lia]).
assert (F276 : fld (HS L3 A3 m' md3) 4 (f + 276) (Z.lor fl (Z.land pfl 4))) by (apply FT; [lia|lia|lia|]; apply (FA4 276 361%nat); [vm_compute; reflexivity | exact A361 | exact RL]).
assert (F280 : fld (HS L3 A3 m' md3) 4 (f + 280) v4) by (apply FT; [lia|lia|lia|]; apply (FA4 280 362%nat); [vm_compute; reflexivity | exact A362 | lia]).
assert (F284 : fld (HS L3 A3 m' md3) 4 (f + 284) v1) by (apply FT; [lia|lia|lia|]; apply (FA4 284 363%nat); [vm_compute; reflexivity | exact A363 | lia]).
assert (F288 : fld (HS L3 A3 m' md3) 4 (f + 288) v2) by (apply FT; [lia|lia|lia|]; apply (FA4 288 364%nat); [vm_compute; reflexivity | exact A364 | lia]).
assert (F292 : fld (HS L3 A3 m' md3) 4 (f + 292) v3) by (apply FT; [lia|lia|lia|]; apply (FA4 292 365%nat); [vm_compute; reflexivity | exact A365 | lia]).
assert (F296 : fld (HS L3 A3 m' md3) 4 (f + 296) v5) by (apply FT; [lia|lia|lia|]; apply (FA4 296 366%nat); [vm_compute; reflexivity | exact A366 | lia]).
assert (F408 : fld (HS L3 A3 m' md3) 8 (f + 408) dur) by (apply FT; [lia|lia|lia|]; apply (FA8 408 367%nat); [vm_compute; reflexivity | exact A367 | lia]).
assert (F416 : fld (HS L3 A3 m' md3) 4 (f + 416) v6) by (apply FT; [lia|lia|lia|]; apply (FA4 416 368%nat); [vm_compute; reflexivity | exact A368 | lia]).
assert (F376 : fld (HS L3 A3 m' md3) 8 (f + 376) (ptr_addr L3 p3 + 32))
  by (apply FT; [lia|lia|lia|]; apply (FA8 376 594%nat); [vm_compute; reflexivity | (rewrite E594, Hr5; reflexivity) | lia]).
assert (F124 : fld (HS L3 A3 m' md3) 8 (f + 124) (2 ^ 32)) by (apply FT; [lia|lia|lia|]; apply FL; vm_compute; reflexivity).
(* width / height: the 8-byte copy of avctx+112 *)
assert (X203 : ew E5 203 = Z_to_bv 64 (w + 2 ^ 32 * ht)) by (rewrite EA5 by lia; exact (h_ew_x regs fp_regs _ 3%nat)).
pose proof (FA8 104 203%nat (w + 2 ^ 32 * ht) ltac:(vm_compute; reflexivity) X203 ltac:(lia)) as Q104.
unfold fld in Q104. cbn [h_mem] in Q104. change (Z.to_nat 8) with 8%nat in Q104.
assert (F104 : fld (HS L3 A3 m' md3) 4 (f + 104) w).
{ apply FT; [lia|lia|lia|]. intros k Hk. cbn [h_mem]. change (Z.to_nat 4) with 4%nat in Hk |- *.
  rewrite (Q104 k ltac:(lia)). unfold h8, h4, fld8, fld4, word_mem in Hwh8, Hw4. cbn [h_mem] in Hwh8, Hw4.
  rewrite <- (Hwh8 k ltac:(lia)). exact (Hw4 k Hk). }
assert (F108 : fld (HS L3 A3 m' md3) 4 (f + 108) ht).
{ apply FT; [lia|lia|lia|]. intros k Hk. cbn [h_mem]. change (Z.to_nat 4) with 4%nat in Hk |- *.
  replace (f + 108 + Z.of_nat k) with (f + 104 + Z.of_nat (4 + k)) by lia.
  rewrite (Q104 (4 + k)%nat ltac:(lia)). unfold h8, h4, fld8, fld4, word_mem in Hwh8, Hh4. cbn [h_mem] in Hwh8, Hh4.
  rewrite <- (Hwh8 (4 + k)%nat ltac:(lia)). replace (c + 112 + Z.of_nat (4 + k)) with (c + 116 + Z.of_nat k) by lia. exact (Hh4 k Hk). }
assert (C140 : fld (HS L3 A3 m' md3) 4 (c + 140) Params.FMT).
{ apply (fld_bytes (HS L3 A3 memF md3) _ 4 _ Params.FMT ltac:(lia)); [|exact (lit_fld E5 memF c final_ctx 140 4 Params.FMT ltac:(vm_compute; reflexivity) CC)].
  intros k Hk. cbn [h_mem]. exact (proj1 (TRm (c + 140 + k) ltac:(lia) ltac:(lia))). }
(* avctx's bytes below sw_pix_fmt are unchanged *)
assert (AVC : forall y, c + 12 <= y < c + 140 -> mbyte zsegs m' y = mbyte zsegs mem y).
{ intros y Hy. rewrite (proj1 (TRm y ltac:(lia) ltac:(lia))).
  destruct (mr_blocks B MR LAWS L A mem md pC nC (y - ptr_addr L pC) HMR HinC ltac:(lia)) as (_ & _ & _ & Nown).
  replace (ptr_addr L pC + (y - ptr_addr L pC)) with y in Nown by lia.
  refine (proj1 (Hout5 y ltac:(lia) _ _ _)).
  - change (s_regs s0s) with regs. unfold scratch_k. intros [Hs|Hs]; lia.
  - pose proof ap_page as (APg & APr). unfold W2, K.W1. clear - Hy Hc0 Hf0 D1 APg APr. unfold ALLOC_PIXELS_G in *. lia.
  - unfold Exg. intros [(_ & _ & Hnb)|[Hso|Hcx]].
    + apply Hnb. exists pC, nC. cbn [h_L h_A]. split; [exact HinC | lia].
    + apply Nown. right. exact Hso.
    + exact (Nown (CTXO L A mem md y HMR Hcx)). }
(* the FrameDecodeData block's zero body *)
rewrite Hgv in R24.
assert (ZR : forall o, o = 32 \/ o = 40 \/ o = 48 \/ o = 56 \/ o = 64 -> fld h3 8 (ptr_addr L3 p3 + o) 0).
{ intros o Ho. replace (ptr_addr L3 p3 + o) with (r + (o - 32)) by lia. apply (fld_zero h3 r 40 (o - 32) 8 Hz); lia. }
pose proof (ZR 32 ltac:(lia)) as Z32. pose proof (ZR 40 ltac:(lia)) as Z40. pose proof (ZR 48 ltac:(lia)) as Z48.
pose proof (ZR 56 ltac:(lia)) as Z56. pose proof (ZR 64 ltac:(lia)) as Z64.
cbv zeta in Bu1, Bu2, Bu3.
destruct Bu1 as (B1a & B1b & B1c & B1d & B1e & B1f & B1g & B1h & B1i & B1j & B1k).
destruct Bu2 as (B2a & B2b & B2c & B2d & B2e & B2f & B2g & B2h & B2i & B2j & B2k).
destruct Bu3 as (B3a & B3b & B3c & B3d & B3e & B3f & B3g & B3h & B3i & B3j & B3k).
(* ===== the return ===== *)
apply (FI_ret API sgtbl sgtbl_ok_z s0s E0s 210 GBstk W2c Exc L3 A3 md3 E5 M5 ms5 _ HFI).
- vm_compute. reflexivity.
- vm_compute. reflexivity.
- replace (sr_get (ss_regs (bss M5)) 1%bv) with (SOff 1 0) by (vm_compute; reflexivity).
  rewrite denot_off0, EA5 by lia. unfold K.E0s. rewrite h_ew_r by lia. reflexivity.
- exact Hret.
- intros r0 Hr0. unfold callee_saved in Hr0.
  assert (Cr : r0 = 2 \/ r0 = 3 \/ r0 = 4 \/ r0 = 8 \/ r0 = 9 \/ r0 = 18 \/ r0 = 19 \/ r0 = 20 \/ r0 = 21 \/ r0 = 22 \/ r0 = 23 \/
     r0 = 24 \/ r0 = 25 \/ r0 = 26 \/ r0 = 27) by lia.
  repeat (destruct Cr as [->|Cr];
    [ match goal with |- sv_denot _ ?v = _ => let v' := eval vm_compute in v in change v with v' end;
      rewrite denot_off0, EA5 by lia; unfold K.E0s; rewrite h_ew_r by lia; reflexivity |]).
  subst r0. match goal with |- sv_denot _ ?v = _ => let v' := eval vm_compute in v in change v with v' end;
    rewrite denot_off0, EA5 by lia; unfold K.E0s; rewrite h_ew_r by lia; reflexivity.
- exact Hh5.
- exact Hlz5.
- intros s' SL SA Smd Smem Sregs Hstd Hscr HW Hout.
  exists s'. left. split; [reflexivity|]. split; [exact Hstd|]. split; [exact Hscr|].
  exists (HS L3 A3 m' md3). split.
  { split; [cbn [h_L]; rewrite SL; reflexivity|]. split; [cbn [h_A]; rewrite SA; reflexivity|]. split; [cbn [h_md]; rewrite Smd; reflexivity|].
    intros a Ha Hn. cbn [h_mem]. rewrite Smem. fold memF. destruct (MOUT a Ha Hn) as [M1 M2]. split; [exact M1 | tauto]. }
  cbn [sc_ret S_ff_get_buffer_nrP S_ff_get_bufferP S_ff_get_buffer_gnl hs s_L s_A s_mem s_md h_L h_A h_md h_mem].
  (* ----- the frame clause ----- *)
  split.
  { refine (conj HWF3 (conj Hbd3 (conj _ (conj _ (conj _ _))))).
    - intros p n Hp Hp3. cbn [hs s_L s_A s_mem s_md h_L h_A] in *. destruct (Hkeep p n Hp) as [K1 K2]. rewrite (AL3 p n K1). exact K2.
    - cbn [h_md]. destruct Hvm3 as [vm3 Hv3]. exists vm3. rewrite Hv3, Hvm2. apply with_vmmaps_twice.
    - intros a Ha No No3 _ Nfp. cbn [hs s_L s_A s_mem s_md h_L h_A h_mem] in *.
      assert (Ra : 0 <= a < 2 ^ 64) by (destruct Ha as [Ha|Ha]; [lia | pose proof (img_rng a Ha); lia]).
      destruct (Classical_Prop.classic (scratch_k B GBstk regs a)) as [Hs|Hs]; [exact (MIN a Ra Hs)|].
      destruct (MOUT a Ra Hs) as [M1 M2]. rewrite M1, <- M2.
      refine (Hout5 a Ra _ _ _).
      + change (s_regs s0s) with regs. exact Hs.
      + unfold W2, K.W1. unfold GBfp_e2, ALLOC_PIXELS in Nfp. unfold ALLOC_PIXELS_G.
        destruct Ha as [Ha|Ha]; [|pose proof (img_rng a Ha)]; intros Q; apply Nfp; lia.
      + unfold Exg. intros [(Hl & Hni & _)|[Hso|Hcx]].
        * destruct Ha as [Ha|Ha]; [lia | exact (Hni Ha)].
        * apply No. right. exact Hso.
        * apply No. exact (CTXO L A mem md a HMR Hcx).
    - intros p n i Hp Hp3 Hi Nfp. cbn [hs s_L s_A s_mem s_md h_L h_A h_mem] in *.
      pose proof (mr_blocks_range B MR LAWS L A mem md p n HMR Hp) as (Q1 & Q2).
      pose proof (ERRNO_blk L A mem md p n i HMR Hp Hi) as NEr.
      transitivity (mbyte zsegs memF (ptr_addr L p + i)); [exact (proj1 (TRm (ptr_addr L p + i) ltac:(lia) NEr))|].
      destruct (Classical_Prop.classic (W1 (ptr_addr L p + i))) as [Hw|Hw].
      + unfold K.W1 in Hw. destruct Hw as [Hw|Hw]; [|exfalso; apply Nfp; unfold GBfp_e2; right; left; exact Hw].
        set (i' := ptr_addr L p + i - f).
        replace (ptr_addr L p + i) with (f + i') by (unfold i'; lia).
        destruct (fnw_cover i' ltac:(unfold i'; lia)) as [(o & n' & Hin & Ho)|(ch & Hin & Hcv)].
        * exfalso. apply Nfp. unfold GBfp_e2. left. exists o, n'. split; [exact Hin | subst i'; lia].
        * pose proof (cover_chunks E5 E5 memF f final_frame fnw fnw_final CF) as Q. rewrite Forall_forall in Q.
          pose proof (cover_chunks E5 E5 mem f fdx_chunks fnw fnw_entry (Hdf E5)) as Q'. rewrite Forall_forall in Q'.
          rewrite (lit_byte E5 memF f ch i' (fnw_lit ch Hin) (Q ch Hin) Hcv).
          rewrite (lit_byte E5 mem f ch i' (fnw_lit ch Hin) (Q' ch Hin) Hcv). reflexivity.
      + assert (Rx : 0 <= ptr_addr L p + i < 2 ^ 64) by lia.
        refine (proj1 (Hout5 _ Rx _ _ _)).
        * change (s_regs s0s) with regs. unfold scratch_k. intros [Hs|Hs]; [lia | exact (NEr Hs)].
        * unfold W2. intros [Q|Q]; [exact (Hw Q)|]. apply Nfp. unfold GBfp_e2, ALLOC_PIXELS. unfold ALLOC_PIXELS_G in Q. right; right; exact Q.
        * destruct (mr_blocks B MR LAWS L A mem md p n i HMR Hp Hi) as (_ & _ & _ & Nown).
          unfold Exg. intros [(_ & _ & Hnb)|[Hso|Hcx]].
          -- apply Hnb. exists p, n. cbn [h_L h_A]. split; [exact Hp | lia].
          -- apply Nown. right. exact Hso.
          -- exact (Nown (CTXO L A mem md _ HMR Hcx)). }
  split; [intros b Hb; cbn [h_A] in *; destruct b as [p n]; exact (proj1 (proj2 (KB p n Hb)))|].
  right. split.
  { rewrite Sregs. rewrite (R5 10%bv). change (ss_regs (sx_ss (bx_e M5))) with (ss_regs (bss M5)).
    replace (sr_get (ss_regs (bss M5)) 10%bv) with (SLit 0) by (vm_compute; reflexivity). reflexivity. }
  exists x. split; [|split].
  (* ----- gb_okP rowY rowC ----- *)
  { unfold gb_okP, x. cbn [gd0 gd1 gd2 gl0 gl1 gl2 ge0 ge1 ge2]. rewrite ALd1, ALd2, ALd3.
    assert (HR : forall q k, In (q, k) (user_blocks A3) -> 0 <= ptr_addr L3 q -> hrange (HS L3 A3 m' md3) (ptr_addr L3 q) k).
    { intros q k Hq _. pose proof (mr_blocks_range B MR LAWS L3 A3 memF md3 q k HMR5 Hq) as (Q1 & Q2).
      split; [lia|]. split; [lia|]. intros i Hi.
      destruct (mr_blocks B MR LAWS L3 A3 memF md3 q k i HMR5 Hq Hi) as ([bb Hb] & _ & _ & Hn).
      pose proof (ERRNO_blk L3 A3 memF md3 q k i HMR5 Hq Hi) as NEr.
      split; [|exact Hn]. cbn [h_mem]. apply (proj2 (TRm (ptr_addr L3 q + i) ltac:(lia) NEr)). unfold writable_at, wview. rewrite Hb. discriminate. }
    pose proof (HR _ _ Id1' ltac:(lia)) as H1. pose proof (HR _ _ Id2' ltac:(lia)) as H2. pose proof (HR _ _ Id3' ltac:(lia)) as H3.
    rewrite ALd1 in H1. rewrite ALd2 in H2. rewrite ALd3 in H3.
    assert (D12 : (pd1, sz0_P w ht) <> (pd2, sz12_P w ht)) by (intros E; injection E as E; exact (DISTp12 E)).
    assert (D13 : (pd1, sz0_P w ht) <> (pd3, sz12_P w ht)) by (intros E; injection E as E; exact (DISTp13 E)).
    assert (D23 : (pd2, sz12_P w ht) <> (pd3, sz12_P w ht)) by (intros E; injection E as E; exact (DISTp E)).
    pose proof (blk_disj API L3 A3 memF md3 _ _ _ _ HMR5 Id1' Id2' D12) as J12.
    pose proof (blk_disj API L3 A3 memF md3 _ _ _ _ HMR5 Id1' Id3' D13) as J13.
    pose proof (blk_disj API L3 A3 memF md3 _ _ _ _ HMR5 Id2' Id3' D23) as J23.
    rewrite ALd1, ALd2 in J12. rewrite ALd1, ALd3 in J13. rewrite ALd2, ALd3 in J23.
    pose proof (gb_rowsP rowY rowC w ht maxp ROWS ltac:(lia) ltac:(rewrite <- Rfa; exact Hsz) ltac:(lia) (ptr_addr L2 pd1) (ptr_addr L2 pd2) (ptr_addr L2 pd3)) as GE.
    assert (F0' : h8 (HS L3 A3 m' md3) f (ptr_addr L2 pd1)) by (pose proof F0 as Q; rewrite Z.add_0_r in Q; exact Q).
    refine (conj F0' (conj F8 (conj F16 (conj F64 (conj F68 (conj F72 _)))))).
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [intros _; lia|].
    replace (ptr_addr L2 pd1 + sz0_P w ht - ptr_addr L2 pd1) with (sz0_P w ht) by lia.
    replace (ptr_addr L2 pd2 + sz12_P w ht - ptr_addr L2 pd2) with (sz12_P w ht) by lia.
    replace (ptr_addr L2 pd3 + sz12_P w ht - ptr_addr L2 pd3) with (sz12_P w ht) by lia.
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; (apply (fld_bytes (HS L A mem md) _ 4); [lia | | assumption]); intros k Hk; cbn [h_mem]; apply AVC; lia. }
  (* ----- fresh planes ----- *)
  { intros y Hp. destruct (PL y Hp) as (d & s & Hd & Nd & Hs & Hyd).
    pose proof (mr_blocks_range B MR LAWS L3 A3 memF md3 d s HMR5 Hd) as (Q1 & Q2).
    split; [lia|]. split.
    - pose proof (ERRNO_blk L3 A3 memF md3 d s (y - ptr_addr L3 d) HMR5 Hd ltac:(lia)) as NEr.
      replace (ptr_addr L3 d + (y - ptr_addr L3 d)) with y in NEr by lia. exact NEr.
    - intros (bp & n & Hb & Hy). cbn [h_L h_A] in Hb, Hy. destruct (KB bp n Hb) as (_ & Kb3 & _ & Kb3a).
      apply (NOTIN2 bp n d s y Kb3 (or_intror Hb) Hd Nd Hs ltac:(rewrite Kb3a; exact Hy) Hyd). }
  (* ----- GBok_e6P: GBok_e5P and the planes off the image (each plane lies in a new user block) ----- *)
  unfold GBok_e7P. split.
  2:{ (* ----- gb_geoP (ffgb-post-strength): exact linesizes, planes = the three fresh blocks, checked dimensions ----- *)
      unfold gb_geoP, x. cbn [gd0 gd1 gd2 gl0 gl1 gl2 ge0 ge1 ge2 h_A h_L].
      exists w, ht. split; [exact Hw4|]. split; [exact Hh4|].
      split; [clear - Rw; lia|]. split; [clear - Rh; lia|]. split; [clear - Rwh; lia|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      exists pd1, pd2, pd3.
      split; [exact Id1'|]. split; [exact Nd1|]. split; [reflexivity|].
      split; [exact Id2'|]. split; [exact Nd2|]. split; [reflexivity|].
      split; [exact Id3'|]. split; [exact Nd3 | reflexivity]. }
  unfold GBok_e6P. split.
  2:{ split; [|split; [|unfold lines_pos, x; cbn [gl0 gl1 gl2]; destruct (ls_rng_P w Rw) as (CW1 & CW2); clear - CW1 CW2; lia]].
      - intros y Hp. destruct (PL y Hp) as (d & s & Hd & _ & _ & Hyd).
        pose proof (ax_blocks_img AX L3 A3 memF md3 d s (y - ptr_addr L3 d) HMR5 Hd ltac:(lia)) as Q.
        replace (ptr_addr L3 d + (y - ptr_addr L3 d)) with y in Q by lia. exact Q.
      - exists w, ht, (l9 ++ [(p3, 72)]). cbn [fst h_A]. split; [exact Hw4|]. split; [exact Hh4|].
        split; [lia|]. split; [lia|]. split; [exact HPIX|].
        split; [exact (MC.mchain_app _ _ _ _ _ Hch9 (MC.mchain_one _ _ _ _ Hst))|]. rewrite map_app, Hl9. reflexivity. }
  (* ----- GBok_e5P ----- *)
  split; [split|split].
  { (* GBok_eP *)
    unfold GBok_eP. exists P, (fun i : nat => match i with 0%nat => sz0_P w ht | _ => sz12_P w ht end),
      (fun i : nat => match i with 0%nat => 2 ^ 32 | 1%nat => pts | 4%nat => v4 | 5%nat => v1 | 6%nat => v2 | 7%nat => v3
                      | 8%nat => v5 | 9%nat => dur | 10%nat => v6 | _ => 0 end), w, ht.
    split; [exact Hw4|]. split; [exact Hh4|]. split; [lia|]. split; [lia|].
    split.
    { intros i Hi. cbn [h_A].
      destruct i as [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]; cbn [P blen];
        [ exact (conj Id1' Nd1) | exact (conj Id2' Nd2) | exact (conj Id3' Nd3) | exact (conj Ib1' Nb1) | exact (conj Ib2' Nb2)
        | exact (conj Ib3' Nb3) | exact (conj Ir1' Nr1) | exact (conj Ir2' Nr2) | exact (conj Ir3' Nr3) | exact (conj In3 Np3) | lia ]. }
    split; [intros i Hi; destruct i as [|i]; lia|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    change (fun i => ptr_addr (h_L (HS L3 A3 m' md3)) (P i)) with ad.
    split; [|exact (cells_safe_ofP c f w ht x ad _ _ NPX)].
    unfold cells_at, tdec_cellsP, frame_postP, buf_cells, ref_cells. cbn [map app Nat.add].
    unfold ad, P, x. cbn [h_L gl0 gl1 gl2].
    rewrite ALd1, ALd2, ALd3, ALb1, ALb2, ALb3, ALr1, ALr2, ALr3.
    repeat apply Forall_cons; try apply Forall_nil; cbn beta iota;
      first [ eassumption
            | (apply FTb; [reflexivity | apply FL; vm_compute; reflexivity])
            | (apply (FB2b pb1 48); [exact Ib1 | exact Nb1 | reflexivity | assumption])
            | (apply (FB2z pb1 48); [exact Ib1 | exact Nb1 | reflexivity | assumption])
            | (apply (FB2b pb2 48); [exact Ib2 | exact Nb2 | reflexivity | assumption])
            | (apply (FB2z pb2 48); [exact Ib2 | exact Nb2 | reflexivity | assumption])
            | (apply (FB2b pb3 48); [exact Ib3 | exact Nb3 | reflexivity | assumption])
            | (apply (FB2z pb3 48); [exact Ib3 | exact Nb3 | reflexivity | assumption])
            | (apply (FB2b pr1 24); [exact Ir1 | exact Nr1 | reflexivity | assumption])
            | (apply (FB2z pr1 24); [exact Ir1 | exact Nr1 | reflexivity | assumption])
            | (apply (FB2b pr2 24); [exact Ir2 | exact Nr2 | reflexivity | assumption])
            | (apply (FB2z pr2 24); [exact Ir2 | exact Nr2 | reflexivity | assumption])
            | (apply (FB2b pr3 24); [exact Ir3 | exact Nr3 | reflexivity | assumption])
            | (apply (FB2z pr3 24); [exact Ir3 | exact Nr3 | reflexivity | assumption])
            | (apply FB3b; [reflexivity | assumption])
            | (apply FB3z; [reflexivity | assumption]) ]. }

  { (* exact_ok *)
    unfold exact_ok. exists avci, lpp, fl, pfl, (2 ^ 32), w, ht.
    unfold fldL. cbn [h_mem].
    split; [split; [lia|]; split; [lia|]; split; [lia | exact H40]|].
    split; [split; [lia|]; split; [lia|]; split; [lia | exact Hi56]|].
    split; [split; [lia|]; split; [lia|]; split; [lia | exact Hfl]|].
    split; [split; [lia|]; split; [lia|]; split; [lia | exact Vpfl]|].
    split; [split; [lia|]; split; [lia|]; split; [lia | exact Hw4]|].
    split; [split; [lia|]; split; [lia|]; split; [lia | exact Hh4]|].
    split; [split; [lia|]; split; [lia|]; split; [lia | exact H128]|].
    split; [split; [lia|]; split; [lia|]; split; [lia | exact F276]|].
    split.
    { unfold copied, fldL. repeat apply Forall_cons; try apply Forall_nil; cbn beta iota.
      - exists v4. split; (split; [lia|]; split; [lia|]; split; [lia|]); [exact V156 | exact F280].
      - exists v1. split; (split; [lia|]; split; [lia|]; split; [lia|]); [exact V144 | exact F284].
      - exists v2. split; (split; [lia|]; split; [lia|]; split; [lia|]); [exact V148 | exact F288].
      - exists v3. split; (split; [lia|]; split; [lia|]; split; [lia|]); [exact V152 | exact F292].
      - exists v5. split; (split; [lia|]; split; [lia|]; split; [lia|]); [exact V160 | exact F296].
      - exists v6. split; (split; [lia|]; split; [lia|]; split; [lia|]); [exact V860 | exact F416].
      - exists pts. split; (split; [lia|]; split; [lia|]; split; [lia|]); [exact Vpts | exact F136].
      - exists dur. split; (split; [lia|]; split; [lia|]; split; [lia|]); [exact Vdur | exact F408].
      - exists pt. split; (split; [lia|]; split; [lia|]; split; [lia|]); [exact Hpt | exact F120]. }
    split; [intros _; split; [lia|]; split; [lia|]; split; [lia | exact F124]|].
    split; [intros _; split; [lia|]; split; [lia|]; split; [lia | exact F124]|].
    exact (noplanes_of f x NPF). }
  { (* ROP *)
    apply (img_ro_eq FFGB_ROP (HS L A mem md) _); [|exact Hro].
    intros y Hy. cbn [h_mem]. destruct (ffgb_ro_lowP y Hy) as [Ry Ny]. destruct (ro_plain y Hy) as (Pi & Ps & Pc).
    pose proof (img_rng y Pi) as Ri.
    rewrite (proj1 (TRm y ltac:(lia) Ny)).
    refine (proj1 (Hout5 y ltac:(lia) _ _ _)).
    - change (s_regs s0s) with regs. unfold scratch_k. intros [Hs|Hs]; [lia | exact (Ny Hs)].
    - unfold W2, K.W1. pose proof (ro_ap y Hy). lia.
    - unfold Exg. intros [(_ & Hni & _)|[Hso|Hcx]]; [exact (Hni Pi) | exact (Ps Hso) | exact (Pc Hcx)]. }
  { (* the chain and the resource clause *)
    exists w, ht. cbn [fst h_A]. split; [exact Hw4|]. split; [exact Hh4|].

    exists (l9 ++ [(p3, 72)]).
    assert (Hmap : map snd (l9 ++ [(p3, 72)]) = ffgb_sizesP w ht) by (rewrite map_app, Hl9; reflexivity).
    split; [exact (MC.mchain_app _ _ _ _ _ Hch9 (MC.mchain_one _ _ _ _ Hst))|]. split; [exact Hmap|].
    intros b Hb Hr. rewrite <- Hmap. apply (mchain_res _ _ _ (MC.mchain_app _ _ _ _ _ Hch9 (MC.mchain_one _ _ _ _ Hst)) b HWF Hb).
    rewrite Hmap. exact Hr. }
Qed.
End p.

(* ---------- the success contract: class precondition [GBpre_okP], OBLIGATION4's nr form with [GBok_e5P] ---------- *)
Section w.
Variables (CSstk GBstk FGstk RUstk : Z).
Hypothesis CS : s_holds API (S_check_size2_pos CSstk) FFGB_CHECK_SIZE2.
Hypothesis STK : 16 <= CSstk /\ 80 + CSstk <= GBstk /\ 96 <= GBstk.
Hypothesis FP : s_holds API OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BigS.FgbProps2GS.S_frame_props_c2g FFGB_FRAME_PROPS.
Hypothesis STKP : 80 + FP_STK <= GBstk.
Hypothesis STKG : 0 <= FGstk /\ 80 + FGstk <= GBstk.
Hypothesis STKG16 : 16 <= FGstk.
Hypothesis FGB : forall b0, s_holds API (S_fgb2_okd_P (AL_PREP Params.PIXDESC Params.AL_JT) b0 CA_av_buffer_default_free FGstk) FGB2.
Hypothesis RU : s_holds API (S_rs_unref_null RUstk) FFGB_RS_UNREF.
Hypothesis STKU : 16 <= RUstk /\ 80 + RUstk <= GBstk.
Hypothesis RS : s_holds API OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.S_refstruct_alloc0 FFGB_RS_ALLOC.
Hypothesis STKR : 80 + OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc.Rs.RS_STACK <= GBstk.
Hypothesis ERRNO_blk : forall L A m md p n i, MR L A m md -> In (p, n) (user_blocks A) -> 0 <= i < n ->
  ~ (errno_addr B <= ptr_addr L p + i < errno_addr B + 4).
Variable sar_ok : Z -> Z -> Z -> Prop.

(* revision 3: every call-flags value gfl (S_ff_get_buffer_nr_flP; sc_a [c; f; gfl]) *)
Theorem ffgb_ok_holds_flP7 : forall gfl, s_holds API (S_ff_get_buffer_nr_flP gfl rowY rowC GBstk GBpre_okP (GBok_e7P sar_ok MC.mchain)) FF_GET_BUFFER_PC.
Proof.
intros gfl [fx L A regs mem md] [[[c f] w0] ht0] ((Hfrm & Harg & Hcp) & Hfp & Hpre).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_ff_get_buffer_nr_flP S_ff_get_buffer_flP S_ff_get_buffer_gnl GBpre_okP]
  in Hfrm, Harg, Hcp, Hfp, Hpre.
destruct Hpre as ((w & ht & maxp & avci & lpp & pt & fl & alloc & maxa & b0 & Hs & Hc & Hrm & Hm1 & Hm2 & Hm3) & Hw0 & Hh0 & Rw0 & Rh0).
pose proof Hs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hw4 & Hh4 & _ & _ & _ & _ & _ & _ & _ & _ &
  Rw & Rh & Rm & Hsz & _).
destruct (K.sok_dims w ht maxp Rw Rh Rm Hsz) as (Rw' & Rh' & _ & _).
assert (Ew : w0 = w) by (apply (h4_inj _ _ _ _ Hw0 Hw4); lia).
assert (Eh : ht0 = ht) by (apply (h4_inj _ _ _ _ Hh0 Hh4); lia).
subst w0 ht0.
assert (CAF : 0 <= CA_av_free < 2 ^ 64) by lia.
exact (@ffgb_ok_run fx L A regs mem md c f w ht maxp avci lpp CSstk GBstk pt fl gfl CS STK Hfrm Harg Hcp Hs FP STKP
  b0 FGstk alloc maxa STKG STKG16 Hc (FGB b0) RUstk CA_av_free RU STKU RS STKR Hrm ERRNO_blk (conj Hm1 (conj Hm2 (conj Hm3 CAF)))
  eq_refl sar_ok GBpre_okP).
Qed.

(* the revision-2 statement (call flags 0), unchanged type: the instance gfl = 0 (conversion, flags_nr_zeroP) *)
Theorem ffgb_ok_holds_P7 : s_holds API (S_ff_get_buffer_nrP rowY rowC GBstk GBpre_okP (GBok_e7P sar_ok MC.mchain)) FF_GET_BUFFER_PC.
Proof. exact (ffgb_ok_holds_flP7 0). Qed.
(* the installed statement (post GBok_e6P), unchanged, by weakening the strengthened one *)
Theorem ffgb_ok_holds_P : s_holds API (S_ff_get_buffer_nrP rowY rowC GBstk GBpre_okP (GBok_e6P sar_ok MC.mchain)) FF_GET_BUFFER_PC.
Proof. exact (ffgbP_post_weak API _ _ _ _ _ _ _ _ _ _ (GBok_e7_e6 sar_ok MC.mchain) ffgb_ok_holds_P7). Qed.
End w.
End c.
End NativeWorldImage.
