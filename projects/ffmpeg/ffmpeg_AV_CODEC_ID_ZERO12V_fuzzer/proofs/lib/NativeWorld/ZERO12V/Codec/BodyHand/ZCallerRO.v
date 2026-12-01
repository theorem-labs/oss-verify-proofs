From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZScalar.
(* SCRATCH, runtime receipt pending; PLAYBOOK rule 9. Buffer precondition supplies live frame/context blocks; allocator block/image separation then discharges readonly-constant footprint exclusion. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtLin ExtMem ExtBDef ExtBSnd ExtBLoop ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase ZdenBase FnBaseH LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase CallSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvLogEnt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.ZERO12VCodecFacts OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.OkHelpP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWG OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonV.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWX OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.OkAdP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.GbFmt OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.Params.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require CallKit.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN3h OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import GbSpec3.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness GbFuzz2 GbFuzz3.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbGenP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbJoinP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.FfgbEP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.FfgbP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbCsNeg OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbUnrefN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZFrame ZInv ZTbl ZImpl1 ZSpec ZGbPost.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3 Require Import FfgbStrP FfgbJoinP.
Import ListNotations.
Open Scope Z_scope.


From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import DecCanon.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZAux ZSiteTools.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZRod ZAuxReduce.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon Require Import FfgbEP FfgbP OkHelpP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbFail5 FfgbSpec.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section r. Context {rc : RunCeil} {fx : FPState}.
Local Notation API := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx rc) (only parsing).
Local Notation GBP := (GBpre_jP (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbCsNeg.csn_pre native_image_ctx) av_log_pre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbUnrefN.fu_pre_n GB_STK) (only parsing).
Lemma gbpre_blocks : forall h c f w ht,
 GBP h (c,f) -> 0 <= w < 2 ^ 32 -> 0 <= ht < 2 ^ 32 -> h4 h (c+112) w -> h4 h (c+116) ht ->
 blk_atH h f 424 /\ blk_atH h (c+140) 4.
Proof.
intros h c f w ht HG RW RH HW HH. destruct HG as [E|[E|O]].
- unfold GBpre_ev3 in E. destruct E as (_ & _ & BC & All).
  destruct (All w ht RW RH HW HH) as [PRE _]. cbn [sc_pre S_ffgb_einval] in PRE.
  repeat match type of PRE with _ /\ _ => destruct PRE as [_ PRE] end.
  split; [exact PRE|]. destruct BC as (q & n & Hq & R1 & R2).
  exists q,n. split; [exact Hq|]. split; clear - R1 R2; lia.
- unfold GBpre_em3P in E. destruct E as (_ & _ & All).
  pose proof (All w ht RW RH HW HH) as PRE. unfold em_preP in PRE.
  repeat match type of PRE with _ /\ (_ /\ _) => destruct PRE as [_ PRE] end.
  destruct PRE as [BF BC]. split; [exact BF|]. destruct BC as (q & n & Hq & R1 & R2).
  exists q,n. split; [exact Hq|]. split; clear - R1 R2; lia.
- unfold GBpre_okP in O. destruct O as (w0 & h0 & maxp & avci & lpp & pt & fl & al & maxa & b0 & PRE & _).
  unfold sok_preP in PRE.
  repeat match type of PRE with _ /\ (_ /\ _) => destruct PRE as [_ PRE] end.
  destruct PRE as [BF BC]. split; [exact BF|]. destruct BC as (q & n & Hq & R1 & R2).
  exists q,n. split; [exact Hq|]. split; clear - R1 R2; lia.
Qed.
Lemma frameW2_bounds : forall o n, In (o,n) FRAME_W2 -> 0 <= o /\ o+n <= 424.
Proof.
intros o n H.
assert (forallb (fun t => (0 <=? fst t) && (fst t+snd t <=? 424)) FRAME_W2 = true) as C by (vm_compute; reflexivity).
rewrite forallb_forall in C. specialize (C _ H). apply andb_prop in C as [C1 C2].
apply Z.leb_le in C1,C2. exact (conj C1 C2).
Qed.
Lemma block_not_image : forall h a n y,
 aa_MR API (h_L h) (h_A h) (h_mem h) (h_md h) -> blk_atH h a n -> a <= y < a+n -> ~ in_img B y.
Proof.
intros h a n y HM (q & k & Hq & R1 & R2) Ry.
replace y with (ptr_addr (h_L h) q+(y-ptr_addr (h_L h) q)) by ring.
exact (ax_blocks_img (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire.vnull_AX native_image_ctx rc) (h_L h) (h_A h) (h_mem h) (h_md h) q k (y-ptr_addr (h_L h) q) HM Hq ltac:(clear - R1 R2 Ry; lia)).
Qed.
Theorem ROFP_of_pre : forall h c f g p sz w ht d,
 aa_MR API (h_L h) (h_A h) (h_mem h) (h_md h) -> sc_pre (@S_zero12v native_image_ctx rc) h (c,f,g,p,sz,w,ht,d) ->
 forall i, 0 <= i < 8 -> ~ GBfp_e2 (c,f) (ZSpec.RO_Z+i).
Proof.
intros h c f g p sz w ht d HM HP i Hi HF.
cbn [sc_pre S_zero12v] in HP. destruct HP as [H3 _].
pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP.cpreF3_cpreF _ _ _ _ H3) as H1.
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP.cpreF in H1.
destruct H1 as (HW & HH & DD & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HG & _).
destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.OkHelpP.dims_g_rng w ht DD) as [RW RH].
destruct (gbpre_blocks h c f w ht HG ltac:(clear - RW; lia) ltac:(clear - RH; lia) HW HH) as [BF BC].
pose proof (rod_image i Hi) as RI.
destruct HF as [(o & n & Hin & Rf)|[Rc|Ra]].
- destruct (frameW2_bounds o n Hin) as [Ro Rn].
  exact (block_not_image h f 424 (ZSpec.RO_Z+i) HM BF ltac:(clear - Rf Ro Rn; lia) RI).
- exact (block_not_image h (c+140) 4 (ZSpec.RO_Z+i) HM BC ltac:(clear - Rc; lia) RI).
- assert (AP : ZSpec.RO_Z+8 <= OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Spec.ALLOC_PIXELS_G).
  { apply Z.leb_le. vm_compute. reflexivity. }
  change (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Spec.ALLOC_PIXELS_G <= ZSpec.RO_Z+i < OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.Gb2Spec.ALLOC_PIXELS_G+8) in Ra.
  clear - AP Hi Ra; lia.
Qed.
End r.
End NativeWorldImage.
