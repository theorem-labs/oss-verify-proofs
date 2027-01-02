(* SPDX-License-Identifier: MIT *)
(** ff_get_buffer's EINVAL exit for invalid dimensions: [FfgbSpec.S_ffgb_einval] proved from the callee contracts
    of av_image_check_size2 (refusal case, [S_check_size2_neg]: a premise), av_log (proved: [AvLog.av_log_holds],
    passed as a hypothesis here) and av_frame_unref on an unreferenced frame ([S_frame_unref_nobuf]: a premise).
    Structure: engine segments (FnInv.FI_seg) between four contract calls (FnInv.FI_call), the return (FnRet.FI_ret).
      entry -> av_image_check_size2 call        L0
      (returns < 0)  -> av_log call             L1  (the refusal branch is an added condition: a0 < 0)
      -> second av_log call                     L2
      -> av_frame_unref call                    L3  (re-entry drops the frame and adds get_frame_defaults' fields)
      -> ret                                     L4 *)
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
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame EngBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry LibEntry.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvLogEnt.
Import ListNotations.
Open Scope Z_scope.

Definition FG : Z := CA_ff_get_buffer.
Definition gbtbl : ctable := Eval vm_compute in build_table Plain.M.loaded_segments FG 232 TEmpty.
Definition estk : YP09.region := YP09.mkRegion (Some 2%nat) (-80) 0 (-80) 0 [].
Definition ectx : YP09.region := YP09.mkRegion (Some 10%nat) 12 800 12 12
  [mkChunk 12 (CVal 4 (SLit 0)); mkChunk 16 (CVal 8 (SLit FFGB_DECODER)); mkChunk 112 (CVal 4 (SOff 200 0));
   mkChunk 116 (CVal 4 (SOff 201 0)); mkChunk 536 (CVal 8 (SLit 0)); mkChunk 792 (CVal 8 (SOff 202 0))].
(* the frame: no engine window (this exit never writes it; av_frame_unref's post re-enters with the default bytes),
   so the function-level invariant can run with an empty write set up to the av_frame_unref call *)
Definition efr : YP09.region := YP09.mkRegion (Some 11%nat) 0 424 0 0 [].
Definition edec : YP09.region := YP09.mkRegion None FFGB_DECODER (FFGB_DECODER + 192) FFGB_DECODER FFGB_DECODER [mkChunk FFGB_DECODER (CImg 192)].
Definition e_facts : facts := mkFacts [(200%nat, mkAF 0 (2^31-9) 0); (201%nat, mkAF 0 (2^31-1) 0); (202%nat, mkAF 0 (2^63-1) 0)] [] [].
Definition e_inv : bx := BX (SX (mkSST FG h_regs frs [estk; ectx; efr; edec] None e_facts) (XS [] [])) [] [] [] 210.
Definition cs0 : list (list (Z * Z) * list chunk) := [([], []); ([], []); ([], []); ([], [])].
(* get_frame_defaults' bytes as chunks of the frame region: FfgbSpec.fdef_chunks and extended_data = the frame *)
Definition fd_chunks : list chunk := Eval cbv in (fdef_chunks ++ [mkChunk 96 (CVal 8 (SOff 11 0))]).
Definition cs3 : list (list (Z * Z) * list chunk) := [([], []); ([], []); ([(0, 424)], fd_chunks); ([], [])].

Definition l0s : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments gbtbl 300 [FFGB_CHECK_SIZE2] 6 e_inv with Some l => l | None => [] end.
Definition L0 : bx := nth 0 l0s e_inv.
Definition P1 : bx := post_bx L0 (FG + 140) 264 cs0 [] [].
Definition cond1 : acond := mkAC BC_LT (SOff 274 0) (SLit 0).
Definition P1c : bx := add_condB P1 cond1.
Definition l1s : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments gbtbl 300 [AV_LOG] 6 P1c with Some l => l | None => [] end.
Definition L1 : bx := nth 0 l1s P1c.
Definition P2 : bx := post_bx L1 (FG + 244) 328 cs0 [] [].
Definition l2s : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments gbtbl 300 [AV_LOG] 6 P2 with Some l => l | None => [] end.
Definition L2 : bx := nth 0 l2s P2.
Definition P3 : bx := post_bx L2 (FG + 792) 392 cs0 [] [].
Definition l3s : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments gbtbl 300 [FFGB_FRAME_UNREF] 6 P3 with Some l => l | None => [] end.
Definition L3 : bx := nth 0 l3s P3.
Definition P4 : bx := post_bx L3 (FG + 800) 456 cs3 [] [].
Definition l4s : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments gbtbl 300 [FG + 844] 6 P4 with Some l => l | None => [] end.
Definition L4 : bx := nth 0 l4s P4.

Lemma zdec_e : forall lo a hi, lo <= a < hi \/ ~ (lo <= a < hi).
Proof. intros. lia. Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma gbtbl_def : gbtbl = build_table Plain.M.loaded_segments FG 232 TEmpty.
Proof. vm_compute. reflexivity. Qed.
Lemma gbtbl_in_z : forallb (fun k => match clookup gbtbl (FG + 4 * Z.of_nat k), clookup ztbl (FG + 4 * Z.of_nat k) with
  | Some a, Some b => Z.eqb a b | None, _ => true | _, _ => false end) (seq 0 232) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma gbtbl_ok_z : table_ok zsegs gbtbl.
Proof.
intros q w H. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok.
pose proof H as H0. rewrite gbtbl_def in H0.
destruct (build_table_keys Plain.M.loaded_segments 232 FG TEmpty q w ltac:(unfold FG; lia) H0) as [H1|(k & Hk & ->)].
- unfold clookup in H1. destruct (0 <=? q); [destruct (ckey q); cbn in H1; discriminate | discriminate].
- pose proof gbtbl_in_z as C. rewrite forallb_forall in C. specialize (C k (proj2 (in_seq 232 0 k) ltac:(lia))).
  rewrite H in C. destruct (clookup ztbl (FG + 4 * Z.of_nat k)) as [b|]; [|discriminate].
  apply Z.eqb_eq in C. subst. reflexivity.
Qed.
Lemma l0_eq : exploreB zsegs gbtbl 300 [FFGB_CHECK_SIZE2] 6 e_inv = Some [L0]. Proof. vm_compute. reflexivity. Qed.
Lemma l1_eq : exploreB zsegs gbtbl 300 [AV_LOG] 6 P1c = Some [L1]. Proof. vm_compute. reflexivity. Qed.
Lemma l2_eq : exploreB zsegs gbtbl 300 [AV_LOG] 6 P2 = Some [L2]. Proof. vm_compute. reflexivity. Qed.
Lemma l3_eq : exploreB zsegs gbtbl 300 [FFGB_FRAME_UNREF] 6 P3 = Some [L3]. Proof. vm_compute. reflexivity. Qed.
Lemma l4_eq : exploreB zsegs gbtbl 300 [FG + 844] 6 P4 = Some [L4]. Proof. vm_compute. reflexivity. Qed.
Lemma img_some_d2 : forall i, 0 <= i < 192 -> img_byte zsegs (FFGB_DECODER + i) <> None.
Proof.
assert (C : forallb (fun k => match img_byte zsegs (FFGB_DECODER + Z.of_nat k) with Some _ => true | None => false end) (seq 0 192) = true)
  by (vm_compute; reflexivity).
intros i Hi. rewrite forallb_forall in C. specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
destruct (img_byte zsegs (FFGB_DECODER + i)); [discriminate | discriminate C].
Qed.
Lemma U64e : forall a, 0 <= a < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 a) = a.
Proof. intros a Ha. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; lia. Qed.
End NativeWorldImage.
