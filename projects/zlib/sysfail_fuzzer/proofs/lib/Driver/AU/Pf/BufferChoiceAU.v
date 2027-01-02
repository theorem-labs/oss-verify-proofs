(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A37_wdefs.
Import ListNotations. Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A37_walk.
Lemma choice {rc : runConstT} (Q : machine_state -> Prop) (RNG : footprint) (p b : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) :
  0<=p<2^64 -> 0<=b<256 ->
  (p=0 -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz p) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
  (p<>0 -> forall q0 q1 q2 : word, evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 q0 q1 q2 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz p) x23 (wz (SA37_TAB + 4*(b mod 21))) x25 x26 x27 x28 x29 x30 x31) FR (wz SA37_LOAD) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz p) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA37_RET_BYTE) fc None m (seg_rom psegsAUS)).
Proof.
  intros PV BY K0 K. unfold SA37_RET_BYTE, SA37_LOAD, SAU_DEPI, SA37_TAB in *.
  zstep. destruct (Z.eq_dec p 0) as [->|NZ].
  - brF_f B0. zstep. exact (K0 eq_refl).
  - brF_t B0. do 9 zstep. do 3 zstep. do 3 zstep. do 2 zstep. zstep.
    SU_A37_walk.byte_mod37 b 21 BY.
    rewrite !Z.shiftl_mul_pow2 by lia. change (2^2) with 4.
    pose proof (Z.mod_pos_bound b 21 ltac:(lia)) as BND.
    zstep. brF_t B1. replace (b mod 21 * 4 + AddrAUS.d_dsl_step__sizes) with (AddrAUS.d_dsl_step__sizes + 4*(b mod 21)) by lia.
    exact (K NZ _ _ _).
Qed.
