(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushHeadA.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Definition stage_return : Z := (addr! (AddrAUS.f_dsl_step + 0x18fc)).
Definition input_base : Z := (addr! (AddrAUS.d_sc_in - 660)).
Definition output_base : Z := (addr! (AddrAUS.d_sc_out - 672)).
Section Guard.
Context {rc : runConstT}.
Lemma stage_or_skip : forall (Q : machine_state -> Prop) (R : footprint) (stream input output : Z) (m : word -> option byte)
    (fr : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < stream < 2 ^ 64 -> 0 <= input < 2 ^ 64 -> 0 <= output < 2 ^ 64 ->
  rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz input)] ->
  rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz output)] ->
  rng R AddrAUS.d_sc_in 8 -> rng R AddrAUS.d_sc_out 8 ->
  (input = 0 -> evtF psegsAUS R Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz stream) (wz input) x12 x13 x14 x15 x16 x17
         x18 x19 x20 (wz 2) x22 (wz input_base) x24 x25 x26 x27 x28 x29 x30 x31)
        fr (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
  (input <> 0 -> output = 0 -> evtF psegsAUS R Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz output) (wz input) x12 x13 x14 x15 x16 x17
         x18 x19 x20 (wz 2) (wz stream) (wz input_base) x24 (wz output_base) x26 x27 x28 x29 x30 x31)
        fr (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
  (input <> 0 -> output <> 0 -> evtF psegsAUS R Q
    (MS (mkR (wz stage_return) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz input) (wz 8192) (wz 2) x14 x15 x16 x17
         x18 x19 x20 (wz 2) (wz stream) (wz input_base) x24 (wz output_base) x26 x27 x28 x29 x30 x31)
        fr (wz AddrAUS.f_stage_bytes) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz stream) x11 x12 x13 x14 x15 x16 x17
         x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        fr (wz InflatePushHeadA.handle_found) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros stream_range input_range output_range ci co ri ro no_input no_output ready.
  unfold InflatePushHeadA.handle_found, input_base, output_base, stage_return, SAU_DEPI in *.
  do 3 zstep.
  destruct (Z.eq_dec input 0) as [->|hi].
  - brF_f H. zstep. exact (no_input eq_refl).
  - brF_t H. do 4 zstep.
    destruct (Z.eq_dec output 0) as [->|ho].
    + brF_f H1. zstep. exact (no_output hi eq_refl).
    + brF_t H1. do 4 zstep. exact (ready hi ho).
Qed.
End Guard.
