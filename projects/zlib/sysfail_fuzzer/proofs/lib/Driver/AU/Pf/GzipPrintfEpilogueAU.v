(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation at_pc off := (wz (AddrAUS.f_gzprintf+off)).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section Return.
Context {rc : runConstT}.
Lemma restore (Q : machine_state -> Prop) (R : footprint) (top : Z)
    (ra0 sp0 gp tp t0 t1 t2 s1x a0 a1 a2 a3 a4 a5 a6 a7 s2x s3x s4x s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     ra s0 s1 s2 s3 s4 : word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) :
  128 <= top <= 2^47 -> rng R (top-128) 128 -> mem_inv image m ->
  rw_cells image m (top-96) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  evtF image R Q (MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom image)) ->
  evtF image R Q (MS (mkR ra0 sp0 gp tp t0 t1 t2 (wz (top-48)) s1x a0 a1 a2 a3 a4 a5 a6 a7
    s2x s3x s4x s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (at_pc 0x17c) fc None m (seg_rom image)).
Proof.
  intros bounds stack inv saved returned.
  replace (top-96) with (top + -96) in saved by lia.
  replace (top-48) with (top + -48) by lia.
  do 9 zstep. exact returned.
Qed.
End Return.
