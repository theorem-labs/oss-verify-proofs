(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import StreamFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamFieldAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Module W := StreamFieldAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mem := (word -> option byte).
Section Fold.
Variables (R : footprint) (FR : bvmap 5 word) (fc : bv 32)
  (sp gp tp s0 s1 s2 s3 s7 s8 s9 s10 S : word) (pv : Z).
Let cpu := W.cpu FR fc sp gp tp s0 s1 s2 s3 s7 s8 s9 s10 S pv.
Variables (P : list Z -> mem -> Prop) (z : zstrm) (msg : word).
Definition at_pc pc saved acc ms :=
  exists r1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m,
    ms=cpu (wz pc) r1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m /\ P acc m.
Hypothesis write_u32 : forall acc m ret v saved t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
 P acc m -> ret mod 2=0 ->
 evtF psegsAUS R (at_pc ret saved (acc++DslState.ser_u32 v))
   (cpu (wz AddrAUS.f_dsl_ser_u32) (wz ret) t0 t1 t2 S (wz v) a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m).
Hypothesis PTR : 0<pv /\ pv mod 8=0 /\ pv+112<=2^47 /\ rng R pv 112 /\ rng R (shadow_of pv) 14.
Hypothesis VIEW : forall acc m, P acc m -> mem_inv psegsAUS m /\ shz0 psegsAUS m pv 112
  /\ (forall fld, range fld (value fld z) /\ rw_cells psegsAUS m (pv+offset fld) [W.cell_for fld (value fld z)])
  /\ rw_cells psegsAUS m (pv+48) [C8 msg].

Lemma field_bytes deflate fld acc m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 :
 P acc m ->
 evtF psegsAUS R (at_pc (W.at_field deflate fld 48) (wz (value fld z)) (acc++bytes fld (value fld z)))
  (cpu (wz (W.at_field deflate fld 0)) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m).
Proof.
 intro P0. destruct PTR as (POS & AL & HI & RP & RS). destruct (VIEW _ _ P0) as (MI & SZ & C & _).
 destruct (C fld) as (RV & CELL).
 eapply evtF_cut;[eapply W.low; eassumption|]. intros ms ->.
 eapply evtF_cut;[apply write_u32;[exact P0|destruct deflate,fld;reflexivity]|].
 intros ms (r1 & b0 & b1 & b2 & u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & b3 & b4 & b5 & b6 & m1 & -> & P1).
 eapply evtF_cut;[apply W.high|]. intros ms ->.
 rewrite <- (StreamFields.words fld _ RV),app_assoc.
 apply write_u32;[exact P1|destruct deflate,fld;reflexivity].
Qed.

Variable string : list Z.
Hypothesis write_string : forall acc m ret saved t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
 P acc m -> ret mod 2=0 ->
 evtF psegsAUS R (at_pc ret saved (acc++string))
   (cpu (wz AddrAUS.f_dsl_ser_str) (wz ret) t0 t1 t2 S msg a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m).
Lemma msg_bytes deflate acc m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 :
 P acc m ->
 evtF psegsAUS R (at_pc (W.at_field deflate DataType 80) saved (acc++string))
  (cpu (wz (W.at_field deflate DataType 48)) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m).
Proof.
 intro P0. destruct PTR as (POS & AL & HI & RP & RS). destruct (VIEW _ _ P0) as (MI & SZ & _ & CELL).
 eapply evtF_cut;[eapply W.message; eassumption|]. intros ms ->.
 apply write_string; [exact P0|destruct deflate;reflexivity].
Qed.
Lemma fold deflate acc m ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 :
 P acc m ->
 evtF psegsAUS R (at_pc (W.at_field deflate DataType 80) (wz (zs_data_type z))
    (acc++DslState.ser_u64 (zs_total_in z)++DslState.ser_u64 (zs_total_out z)++
       DslState.ser_u64 (zs_adler z)++DslState.ser_i64 (zs_data_type z)++string))
  (cpu (wz (W.at_field deflate TotalIn 0)) ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 saved t3 t4 t5 t6 m).
Proof.
 intro P0.
 Ltac emit defl fld init :=
   eapply evtF_cut;[eapply (field_bytes defl fld);exact init|];
   clear init;let H := fresh in intros ? H;
   destruct H as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & -> & init).
 emit deflate TotalIn P0. replace (W.at_field deflate TotalIn 48) with (W.at_field deflate TotalOut 0) by (destruct deflate;reflexivity).
 emit deflate TotalOut P0. replace (W.at_field deflate TotalOut 48) with (W.at_field deflate Adler 0) by (destruct deflate;reflexivity).
 emit deflate Adler P0. replace (W.at_field deflate Adler 48) with (W.at_field deflate DataType 0) by (destruct deflate;reflexivity).
 emit deflate DataType P0.
 rewrite !app_assoc. eapply msg_bytes;exact P0.
Qed.
End Fold.
