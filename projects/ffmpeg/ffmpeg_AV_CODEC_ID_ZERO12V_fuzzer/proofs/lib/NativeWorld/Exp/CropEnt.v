(* SPDX-License-Identifier: MIT *)
(* Engine states and runs for av_frame_apply_cropping on the zero-crop path of a three-plane frame of
   format 47 (2026-11-17).  Computation only; the contract and its proof are in Codec/Link/Crop.v. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vHarness.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBFrame EngBase FnBaseH.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
Import ListNotations.
Open Scope Z_scope.
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).

Definition CR_ENTRY : Z := CA_export_av_frame_apply_cropping.
Definition CR_RET : Z := (CA_export_av_frame_apply_cropping + 0x36c).
Definition CR_DESC : Z := CA_export_av_pix_fmt_descriptors_p1490.
Definition cr_stack : region := mkRegion (Some 2%nat) (-64) 0 (-64) 0 [].
Definition cr_data : region := mkRegion (Some 10%nat) 0 32 0 32
  [mkChunk 0 (CVal 8 (SOff 200 0)); mkChunk 8 (CVal 8 (SOff 201 0)); mkChunk 16 (CVal 8 (SOff 202 0)); mkChunk 24 (CVal 8 (SLit 0))].
Definition cr_ls : region := mkRegion (Some 10%nat) 64 76 0 0
  [mkChunk 64 (CVal 4 (SOff 203 0)); mkChunk 68 (CVal 4 (SOff 204 0)); mkChunk 72 (CVal 4 (SOff 205 0))].
Definition cr_wh : region := mkRegion (Some 10%nat) 104 120 104 112
  [mkChunk 104 (CVal 4 (SOff 206 0)); mkChunk 108 (CVal 4 (SOff 207 0)); mkChunk 116 (CVal 4 (SLit 47))].
Definition cr_crop : region := mkRegion (Some 10%nat) 344 376 344 376
  [mkChunk 344 (CVal 8 (SLit 0)); mkChunk 352 (CVal 8 (SLit 0)); mkChunk 360 (CVal 8 (SLit 0)); mkChunk 368 (CVal 8 (SLit 0))].
Definition cr_desc : region := mkRegion None CR_DESC (CR_DESC + 112) CR_DESC CR_DESC [mkChunk CR_DESC (CImg 112)].
Definition cr_mem : list region := [cr_stack; cr_data; cr_ls; cr_wh; cr_crop; cr_desc].
Definition cr_atoms : list (nat * afact) :=
  [(200%nat, mkAF 1 (2 ^ 64 - 1) 0); (201%nat, mkAF 1 (2 ^ 64 - 1) 0); (202%nat, mkAF 1 (2 ^ 64 - 1) 0);
   (206%nat, mkAF 1 (2 ^ 31 - 1) 0); (207%nat, mkAF 1 (2 ^ 31 - 1) 0)].
Definition cr_inv (cs : list acond) : bx :=
  BX (SX (mkSST CR_ENTRY h_regs frs cr_mem None (mkFacts cr_atoms cs [])) (XS [] [])) [] [] [] 210.
(* the two run conditions: the branch on flags & AV_FRAME_CROP_UNALIGNED (b = true: set), and the three plane offsets,
   which the engine leaves as 0 + 0 * sext32(linesize[i]) *)
Definition cr_t : sv := SAlu ALU_AND (SOff 11 0) (SLit 1).
Definition cr_off (n : nat) : sv := SAlu ALU_ADD (SLit 0) (SMd M_MUL (SLit 0) (SExt true 32 (SOff n 0))).
Definition cr_cz : list acond := map (fun n => mkAC BC_EQ (cr_off n) (SLit 0)) [203; 204; 205]%nat.
Definition cr_invb (b : bool) : bx := cr_inv (mkAC (if b then BC_NE else BC_EQ) cr_t (SLit 0) :: cr_cz).
Definition crLeavesT : list bx :=
  Eval vm_compute in match exploreB Plain.M.loaded_segments ztbl 600 [CR_RET] 2 (cr_invb true) with Some l => l | None => [] end.
Definition crLeavesF : list bx :=
  Eval vm_compute in match exploreB Plain.M.loaded_segments ztbl 600 [CR_RET] 2 (cr_invb false) with Some l => l | None => [] end.
Definition Lcr (b : bool) : bx := if b then nth 0 crLeavesT (cr_invb true) else nth 0 crLeavesF (cr_invb false).
Definition lib_keep : list nat := [1; 2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%nat.
(* the written frame regions at the return: the same values (data[i] + 0, width, height, the zero crop fields) *)
Definition cr_data' : region := mkRegion (Some 10%nat) 0 32 0 32
  [mkChunk 16 (CVal 8 (SAlu ALU_ADD (SOff 202 0) (cr_off 205))); mkChunk 8 (CVal 8 (SAlu ALU_ADD (SOff 201 0) (cr_off 204)));
   mkChunk 0 (CVal 8 (SAlu ALU_ADD (SOff 200 0) (cr_off 203))); mkChunk 24 (CVal 8 (SLit 0))].
Definition cr_wh' : region := mkRegion (Some 10%nat) 104 120 104 112
  [mkChunk 108 (CVal 4 (SOff 207 0)); mkChunk 104 (CVal 4 (SOff 206 0)); mkChunk 116 (CVal 4 (SLit 47))].
Definition cr_crop' : region := mkRegion (Some 10%nat) 344 376 344 376
  [mkChunk 368 (CVal 8 (SLit 0)); mkChunk 360 (CVal 8 (SLit 0)); mkChunk 352 (CVal 8 (SLit 0)); mkChunk 344 (CVal 8 (SLit 0))].
Lemma Lcr_shape : forall b,
  ss_pc (bss (Lcr b)) = CR_RET /\ ss_resv (bss (Lcr b)) = None /\ ss_fregs (bss (Lcr b)) = frs /\
  clookup ztbl (ss_pc (bss (Lcr b))) = Some 0x8067 /\
  sr_get (ss_regs (bss (Lcr b))) 10%bv = SLit 0 /\
  forallb (fun n => sv_eqb (sr_get (ss_regs (bss (Lcr b))) (Z_to_bv 5 (Z.of_nat n))) (SOff n 0)) lib_keep = true /\
  nth_error (ss_mem (bss (Lcr b))) 1 = Some cr_data' /\ nth_error (ss_mem (bss (Lcr b))) 3 = Some cr_wh' /\
  nth_error (ss_mem (bss (Lcr b))) 4 = Some cr_crop'.
Proof. intros [|]; vm_compute; repeat split. Qed.
Lemma cr_side : forall b,
  sk_lt (bx_fl (cr_invb b)) (skB (cr_invb b)) (xbB (cr_invb b)) = true /\ xbB (cr_invb b) = [] /\ Nat.leb 210 (bx_fl (cr_invb b)) = true /\
  ss_fregs (bss (Lcr b)) = ss_fregs (bss (cr_invb b)) /\ regs_atoms_lt (bx_fl (cr_invb b)) (ss_fregs (bss (cr_invb b))) = true /\
  skB (cr_invb b) = [(Some 2%nat, -64, 0, -64, 0); (Some 10%nat, 0, 32, 0, 32); (Some 10%nat, 64, 76, 0, 0);
     (Some 10%nat, 104, 120, 104, 112); (Some 10%nat, 344, 376, 344, 376);
     (None, CR_DESC, CR_DESC + 112, CR_DESC, CR_DESC)].
Proof. intros [|]; vm_compute; repeat split. Qed.
