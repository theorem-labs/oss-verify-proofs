(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem AddrEval MState.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Pf Require A_A21_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
Open Scope Z_scope.
Local Notation wz z := (Z_to_bv 64 z).
Definition start:Z:=(addr! (AddrAUS.f_dsl_step+0x1bf4)).
Definition wi:Z:=(addr! (AddrAUS.f_dsl_step+0x1c00)).
Definition mark:Z:=(addr! (AddrAUS.f_dsl_step+0x1c0c)).
Definition note:Z:=(addr! (AddrAUS.f_dsl_step+0x1c24)).
Definition fmt:Z:=AddrAUS.d___str__66.
Section Walk.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (R:footprint) (Q:machine_state->Prop) (m:mem).
Variables (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Definition state rcw link v0 v1 v2 p :=
 MS (arm_regsSAU F FB rcw link (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 v0 v1 v2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr p fc None m (seg_rom psegsAUS).
#[local] Abbreviation run := (evtF psegsAUS R Q).
Lemma entry : run (state (wz 2) (wz wi) (wz (V_A F)) (wz 0) a2 (wz AddrAUS.f_want_inf)) ->
 run (state (wz 2) ra a0 a1 a2 (wz (SAU_ARM_ENTRY 21))).
Proof. intros K. change (SAU_ARM_ENTRY 21) with start. unfold state,arm_regsSAU,start,wi in *. do 3 zstep. exact K. Qed.
Lemma skip : run (state (wz 2) ra (wz 0) a1 a2 (wz SAU_DEPI)) ->
 run (state (wz 2) ra (wz 0) a1 a2 (ret_pc (wz wi))).
Proof. intros K. rewrite (ret_pc_even wi) by (vm_compute;intuition congruence).
 unfold state,arm_regsSAU,wi,SAU_DEPI in *. zstep. brF_f B0. zstep. exact K. Qed.
Lemma found (pv:Z) : 0<pv<2^64 ->
 run (state (wz 2) (wz mark) (wz pv) a1 a2 (wz AddrAUS.f_inflateMark)) ->
 run (state (wz 2) ra (wz pv) a1 a2 (ret_pc (wz wi))).
Proof. intros B K. rewrite (ret_pc_even wi) by (vm_compute;intuition congruence).
 unfold state,arm_regsSAU,wi,mark in *. zstep. brF_t B0. zstep. exact K. Qed.
Lemma output v : run (state (wz v) (wz note) (wz (V_A F)) (wz fmt) (wz v) (wz AddrAUS.f_dsl_note)) ->
 run (state (wz 2) ra (wz v) a1 a2 (ret_pc (wz mark))).
Proof. intros K. rewrite (ret_pc_even mark) by (vm_compute;intuition congruence).
 unfold state,arm_regsSAU,mark,note,fmt in *. do 6 zstep. exact K. Qed.
Lemma finish v : -2^63<=v<2^63 ->
 (forall x10, run (state (wz (if v =? -65536 then 1 else 0)) ra x10 a1 a2 (wz SAU_DEPI))) ->
 run (state (wz v) ra a0 a1 a2 (ret_pc (wz note))).
Proof. intros b K. rewrite (ret_pc_even note) by (vm_compute;intuition congruence).
 unfold state,arm_regsSAU,note,SAU_DEPI in *. do 3 zstep. change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia. rewrite (A_A21_walk.seqz_mark21A _ b). zstep. apply K. Qed.
End Walk.
