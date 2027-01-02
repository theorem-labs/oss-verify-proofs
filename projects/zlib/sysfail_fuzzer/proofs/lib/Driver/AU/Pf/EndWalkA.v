(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem AddrEval MState.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Open Scope Z_scope.
Local Notation wz z := (Z_to_bv 64 z).
Definition start:Z:= 0x8d5dc.
Definition flag:Z:= 0x8d5e4.
Definition drop_:Z:= 0x8d5f8.
Definition note:Z:= 0x8f220.
Definition format:Z:= AddrAUS.d___str__72.
Definition wordptr (which:bool):Z:=if which then AddrAUS.d___str__73 else AddrAUS.d___str__74.
Definition code (found:bool):Z:=if found then 0 else 2.
Definition kind (which:bool):Z:=if which then 3 else 4.
Section Walk.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:footprint) (Q:machine_state->Prop) (m:mem).
Variables (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Definition state rcw link v0 v1 v2 v3 r6 p :=
 MS (arm_regsSAU F FB rcw link (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 v0 v1 v2 v3 a4 a5 a6 a7 r6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr p fc None m (seg_rom psegsAUS).
#[local] Abbreviation run := (evtF psegsAUS R Q).
Lemma enter : run (state (wz 2) (wz flag) (wz (V_A F)) a1 a2 a3 s6 (wz AddrAUS.f_dsl_flag)) ->
 run (state (wz 2) ra a0 a1 a2 a3 s6 (wz (SAU_ARM_ENTRY 25))).
Proof. intros next. change (SAU_ARM_ENTRY 25) with start. unfold state,arm_regsSAU,start,flag in *. do 2 zstep. exact next. Qed.
Lemma handle (which:bool): run (state (wz 2) (wz drop_) (wz (V_A F)) (wz (kind which)) a2 a3 (wz (Z.b2z which)) (wz AddrAUS.f_dsl_hdrop)) ->
 run (state (wz 2) ra (wz (Z.b2z which)) a1 a2 a3 s6 (ret_pc (wz flag))).
Proof. intros next. rewrite (ret_pc_even flag) by (vm_compute;intuition congruence).
 unfold state,arm_regsSAU,drop_,flag,kind in *. destruct which;cbn [Z.b2z] in *;do 5 zstep;exact next. Qed.
Lemma print_ (which found:bool):
 run (state (wz (Z.b2z found)) (wz note) (wz (V_A F)) (wz format) (wz (wordptr which)) (wz (Z.b2z found)) (wz (Z.b2z which)) (wz AddrAUS.f_dsl_note)) ->
 run (state (wz 2) ra (wz (Z.b2z found)) a1 a2 a3 (wz (Z.b2z which)) (ret_pc (wz drop_))).
Proof.
 intros next. rewrite (ret_pc_even drop_) by (vm_compute;intuition congruence).
 unfold state,arm_regsSAU,note,drop_,format,wordptr in *. destruct which;cbn [Z.b2z] in *.
 - do 2 zstep. brF_t nonzero. do 8 zstep. exact next.
 - do 2 zstep. brF_f zero. do 8 zstep. exact next.
Qed.
Lemma finish (which found:bool):
 (forall x10,run (state (wz (code found)) ra x10 a1 a2 a3 (wz (Z.b2z which)) (wz SAU_DEPI))) ->
 run (state (wz (Z.b2z found)) ra a0 a1 a2 a3 (wz (Z.b2z which)) (ret_pc (wz note))).
Proof. intros next. rewrite (ret_pc_even note) by (vm_compute;intuition congruence).
 unfold state,arm_regsSAU,note,code,SAU_DEPI in *. destruct found;cbn [Z.b2z] in *;do 3 zstep;apply next. Qed.
End Walk.
