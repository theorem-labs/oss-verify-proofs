(* Experiment 15: av_free as an FnForm2 contract (exp13's S_free at av_free's entry), by a generic tail-jump rule. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0k.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare SeqExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0g YO0q.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require YN0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlProof AlPre AlGlue PostK PmPre PmGlue AlBig4 Mset0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Refuse.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvPreAll AvGlueAll AvmzRun AvmzRun2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc Require Import PmBridge AvBridgeAll Avmz AllocFacts.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import AbSpec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK1a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc Require Import FreeBridge.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FrRun.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc Require Import FreeChain.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
Import ListNotations.
Open Scope Z_scope.






Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section d. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.

(* a two-instruction tail jump (auipc t1; jr off(t1)) inherits the target's contract: t1 is caller-saved and not an argument *)
Theorem tail_t1 {Args} (S : scontract Args) (pc tgt : Z) (w0 w1 : bv 32) (i20 : bv 20) (i12 : bv 12) (t1v : word) :
  (forall fx : FPState, fetch_word zsegs (Z_to_bv 64 pc) = Some w0) -> is_ecall w0 = false -> decode_any w0 = Some (Auipc 6 i20, 4%Z) ->
  v_auipc (Z_to_bv 64 pc) (Z.shiftl (bv_signed i20) 12) = t1v -> v_addi (Z_to_bv 64 pc) 4 = Z_to_bv 64 (pc + 4) ->
  (forall fx : FPState, fetch_word zsegs (Z_to_bv 64 (pc + 4)) = Some w1) -> is_ecall w1 = false -> decode_any w1 = Some (Jalr 0 6 i12, 4%Z) ->
  v_jalr t1v (bv_signed i12) = Z_to_bv 64 tgt ->
  (forall a, (length (sc_a S a) <= 8)%nat) ->
  s_holds API S tgt -> s_holds API S pc.
Proof.
intros F0 E0 D0 V0 V4 F1 E1 D1 V1 Hlen GS [fx L A regs mem md] a ((Hfrm & Harg & Hcp) & Hfp & Hp).
cbn [s_fx s_L s_A s_regs s_mem s_md hs] in *.
set (regs1 := regupd regs 6 t1v).
assert (GO : forall r : reg, r <> 6%bv -> getr regs1 r = getr regs r) by (intros r Hr; unfold regs1; apply getr_other; exact Hr).
assert (SPE : spZ regs1 = spZ regs) by (unfold spZ; rewrite GO by discriminate; reflexivity).
assert (SCE : forall stk x, scratch_k B stk regs1 x <-> scratch_k B stk regs x) by (intros stk x; unfold scratch_k; rewrite SPE; tauto).
assert (N6 : forall k, 0 <= k < 32 -> k <> 6 -> Z_to_bv 5 k <> (6%bv : reg)).
{ intros k Hk Hne E. apply (f_equal bv_unsigned) in E. rewrite Z_to_bv_unsigned in E. unfold bv_wrap in E. change (bv_modulus 5) with 32 in E.
  rewrite Z.mod_small in E by lia. change (bv_unsigned (6%bv : reg)) with 6 in E. lia. }
pose proof Hcp as (HMR0 & HWF0 & Hbd0 & Hret & Hal & Hceil & Hsp63 & Hstk & Htp & Herr & Hauxv).
destruct (mr_model B MR LAWS _ _ _ _ HMR0) as (Hh & Hlz & _).
set (s1 := FS fx L A regs1 mem md).
assert (Hpre1 : fc_pre (to_fc API S) s1 a).
{ split; [split; [exact Hfrm | split]|split]; cbn [s1 s_fx s_L s_A s_regs s_mem s_md hs].
  - intros i v Hi Hlt. rewrite GO; [exact (Harg i v Hi Hlt)|]. apply N6; lia.
  - unfold call_pre_k. rewrite SPE, !GO by discriminate.
    exact (conj HMR0 (conj HWF0 (conj Hbd0 (conj Hret (conj Hal (conj Hceil (conj Hsp63 (conj Hstk (conj Htp (conj Herr Hauxv)))))))))).
  - intros x Hx Hs. apply (Hfp x Hx). apply SCE. exact Hs.
  - exact Hp. }
unfold f_entry, f_at. cbn [s_fx s_regs s_mem s_md].
eapply SR_step; [exact Hh | exact Hlz | reflexivity | apply (step_auipc_at zsegs regs (Z_to_bv 64 pc) mem _ w0 6 i20 t1v (F0 fx) E0 D0 eq_refl V0) |].
fold regs1. rewrite V4.
eapply SR_step; [exact Hh | exact Hlz | reflexivity | apply (step_jalr_x0 zsegs regs1 (Z_to_bv 64 (pc + 4)) mem _ w1 6 i12 t1v (F1 fx) E1 D1); unfold regs1; apply getr_same; discriminate |].
rewrite V1.
eapply SR_mono; [exact (GS s1 a Hpre1)|].
intros c' (s2 & [(-> & (Hstd & Hscr & (h' & Hoff & Hr))) | (xpc & -> & HMRx & (h' & Hoff & Hex))]).
- exists s2. left. cbn [s1 s_regs] in *. split; [rewrite GO by discriminate; reflexivity|].
  destruct Hstd as (Hfk & Hprs & HMR2).
  split; [split; [exact Hfk|split; [|exact HMR2]]|].
  { intros r Hcs. rewrite (Hprs r Hcs). apply GO. apply N6; unfold callee_saved in Hcs; lia. }
  split; [intros x Hx; apply Hscr; apply SCE; exact Hx|].
  exists h'. split; [|exact Hr].
  destruct Hoff as (O1 & O2 & O3 & O4). split; [exact O1|]. split; [exact O2|]. split; [exact O3|].
  intros x Hx Hns. apply (O4 x Hx). intros Hs. apply Hns. apply SCE. exact Hs.
- exists s2. right. exists xpc. split; [reflexivity|]. split; [exact HMRx|]. exists h'. split; [|exact Hex].
  destruct Hoff as (O1 & O2 & O3 & O4). split; [exact O1|]. split; [exact O2|]. split; [exact O3|].
  intros x Hx Hns. apply (O4 x Hx). intros Hs. apply Hns. apply SCE. exact Hs.
Qed.

Hypothesis FRH : s_holds API (@S_free native_image_ctx rc) (ms_free B).
Theorem av_free_holds : s_holds API (@S_free native_image_ctx rc) AVF.
Proof.
apply (tail_t1 S_free AVF (ms_free B) AVF_W0 AVF_W1 AVF_I20 AVF_I12 AVF_T1).
- intros fx. exact fetch_avf0.
- exact avf_e0.
- exact avf_d0.
- exact avf_v0.
- exact avf_v4.
- intros fx. exact fetch_avf1.
- exact avf_e1.
- exact avf_d1.
- exact avf_v1.
- intros [[a n] b]. cbn. lia.
- exact FRH.
Qed.
(* the same for the contract that exports the abstract free path *)
Hypothesis FRH2 : s_holds API (@S_free2 native_image_ctx rc) (ms_free B).
Theorem av_free2_holds : s_holds API (@S_free2 native_image_ctx rc) AVF.
Proof.
apply (tail_t1 S_free2 AVF (ms_free B) AVF_W0 AVF_W1 AVF_I20 AVF_I12 AVF_T1).
- intros fx. exact fetch_avf0.
- exact avf_e0.
- exact avf_d0.
- exact avf_v0.
- exact avf_v4.
- intros fx. exact fetch_avf1.
- exact avf_e1.
- exact avf_d1.
- exact avf_v1.
- intros [[a n] b]. cbn. lia.
- exact FRH2.
Qed.
End d.
End NativeWorldImage.
Print Assumptions av_free_holds.
