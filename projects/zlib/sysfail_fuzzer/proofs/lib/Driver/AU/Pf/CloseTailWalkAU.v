(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Tac Image ZBridge Walk Arr Bytes AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA RTlsA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A58_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
Import ListNotations. Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Definition count := 0x8f6a8.
Definition after_count := 0x8f6ac.
Definition after_note := 0x8f6cc.
Definition fmt := 0x23ce0.
Section Tail.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32).
  Variables (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word).
  Let state r pc a0 a1 a2 a3 a4 a5 a6 a7 :=
   evtF psegsAUS R Q (MS (mkR r sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      FR (wz pc) fc None m (seg_rom psegsAUS)).
  Lemma begin_count a0 a1 a2 a3 a4 a5 a6 a7 :
   state (wz after_count) AddrAUS.f_tramp_sysm_nfds a0 a1 a2 a3 a4 a5 a6 a7 -> state ra count a0 a1 a2 a3 a4 a5 a6 a7.
  Proof. intro K;unfold state,count in *;zrun_toA K. Qed.
  Lemma begin_note a0 a1 a2 a3 a4 a5 a6 a7 :
   state (wz after_note) AddrAUS.f_dsl_note s11 (wz fmt) s5 s7 s6 a0 a6 a7 ->
   state ra after_count a0 a1 a2 a3 a4 a5 a6 a7.
  Proof. intro K;unfold state,after_count in *;zrun_toA K. Qed.
End Tail.
Section Result.
 Context {rc:runConstT}.
 Variables (R:footprint) (Q:machine_state->Prop) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32).
 Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6:word).
 Let state pc s5 r := evtF psegsAUS R Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
   s2 s3 s4 s5 s6 (wz r) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz pc) fc None m (seg_rom psegsAUS)).
 Lemma finish r s5 : -2^31<=r<2^31 -> state SAU_DEPI (wz (if r=?0 then 0 else 1)) r -> state after_note s5 r.
 Proof.
   intros R0 K. unfold state,after_note in *. do 2 zstep.
   rewrite (SU_A58_walk.snez_rc58 _ R0). exact K.
 Qed.
End Result.
