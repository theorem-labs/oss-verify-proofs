(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipUngetc Require Asan.
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverGzipFrames GzipUngetcPosition GzipUngetcNoRoom GzipUngetcModel GzipUngetcReached GzReadM GzRdSFuel SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2 GzRdOpsKSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverScopedOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcCallerA GzipGetcInvokeA
  GzipUngetcDriverA GzipUngetcModeA GzipUngetcInitializedA GzipUngetcInvokeA.
Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Module Driver := GzipUngetcDriverA.
Module Public := GzipUngetcInvokeA.
Module Cases := GzipUngetcInitializedA.

Definition reached_slot := GzipUngetcReached.slot.

Section DriverCall.
Context {rc:runConstT} (resv:list (Z*Z)).
 
Definition pending_call depth := forall p g ch, Cases.pending ch g -> -1<=ch<=256 ->
  Public.at_call resv depth p g ch (fun d=>GzReadSAW2.rd_f2sA g d /\ reached_slot d g) GzRdOpsKSA.rdo_hpreKA.

Lemma from_published depth : Public.published resv depth -> pending_call depth.
Proof.
  intros native p g ch _ range L R d s lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo bound args frame rep owned handle [file _] pin apart.
  eapply (native p g ch GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g));eassumption || lia.
Qed.

Definition remaining_call depth := forall p g ch, Cases.pending ch g -> GzipUngetcModel.remaining g -> -1<=ch<=256 ->
  Public.at_call resv depth p g ch (fun d=>GzReadSAW2.rd_f2sA g d /\ reached_slot d g) GzRdOpsKSA.rdo_hpreKA.

Local Definition eligible ch (d:DS) g := Cases.pending ch g /\ GzipUngetcModel.remaining g /\ reached_slot d g /\
  SysAbsentOk.sys_absent_ok (zt_sys (d_t d)).
Local Lemma invoke depth : remaining_call depth -> Public.machine resv depth eligible.
Proof.
  intros native p g ch range L R d s lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo bound args frame rep owned
    (read & stream & msg & copy & bounded) ((cap & wf & err) & pending & remaining & reached & absent) pin apart.
  pose proof pending as [mode _].
  destruct (GzipUngetcReached.read_conditions d g reached mode) as [retry cold].
  pose proof (proj1 (Public.published_at_dispatch d g cap absent (conj retry cold))) as file.
  eapply (native p g ch pending remaining range);try eassumption.
  - exact (conj read (conj stream (conj msg (conj copy (conj retry (conj cold bounded)))))).
  - exact (conj (conj file (conj wf err)) reached).
Qed.

Theorem at_remaining depth (fits:0<depth<=ARM_STACK_A-SA_DS_FRAME) :
  remaining_call depth -> DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 42%N.
Proof.
  intros library F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok stack block fp mem len frame fake inv [room table] bits reserved gp0 tp0 form cap gzip [kit _].
  assert (arm:Driver.on_input resv d).
  { apply (Driver.on_selected resv (fun _ _=>True) d).
    - apply GzipUngetc.Asan.verify.
      intros ctx fb range dx target same_table sx mx c saved idx e g p ch
        v0 v1 v2 y2 y3 y4 y5 y6 y7 r8 r9 r10 r11 v3 v4 v5 v6 frx fcx
        okx stackx blockx lenx fpx memx framex fakex invx cursor budget formx width src steps prior capped absent reservedx runtime _.
      destruct (Z.eq_dec (gz_mode g) GZ_READ) as [read|wrong].
      2: { eapply (GzipUngetcModeA.call resv);eassumption. }
      destruct (GzipUngetcPosition.decide g) as [positioned|outside].
      + eapply (Cases.positioned_call resv);eassumption.
      + destruct (GzipGetcCallerA.source ctx fb range dx sx mx c idx e g p memx invx src)
          as (la & lib & opened & represented).
        eapply (Public.selected resv depth eligible (invoke depth library));try eassumption.
        pose proof (proj1 ((proj1 (proj2 (proj1 represented))) read)) as rh.
        split;[apply (proj2 (Cases.pending_iff ch g rh));intros [positioned _];exact (outside positioned)|].
        split;[exact (proj2 (GzipUngetcModel.remaining_iff g rh) outside)|].
        split;[|exact absent]. split;[now rewrite same_table|].
        destruct src as (_ & slot & _ & _ & payload & entry & _). exists idx;split;[exact slot|now rewrite entry].
    - unfold Driver.accesses. destruct (Driver.K.hgetDA K_GZ d) as [w dx].
      destruct (Driver.K.boundedDA 257 dx) as [code dy]. destruct (GzRdArmsS.gz_of w) as [[[i n] g]|];exact I. }
  eapply arm;eassumption.
Qed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcServiceSiteA.
Definition service_entries :=
  GzipUngetcServiceSiteA.entry resv GzipUngetcServiceSiteA.Look /\
  GzipUngetcServiceSiteA.entry resv GzipUngetcServiceSiteA.Retry /\
  GzipUngetcServiceSiteA.entry resv GzipUngetcServiceSiteA.Seek.
Theorem at_service_entries : service_entries -> DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 42%N.
Proof.
  intros (look & retry & seek) F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok stack block fp mem len frame fake inv [room table] bits reserved gp0 tp0 form cap gzip [kit _].
  assert (arm:Driver.on_input resv d).
  { apply (Driver.on_selected resv (fun _ _=>True) d).
    - apply GzipUngetc.Asan.verify.
      intros ctx fb range dx target same_table sx mx c saved idx e g p ch
        v0 v1 v2 y2 y3 y4 y5 y6 y7 r8 r9 r10 r11 v3 v4 v5 v6 frx fcx
        okx stackx blockx lenx fpx memx framex fakex invx cursor budget formx width src steps prior capped absent reservedx runtime _.
      destruct (Z.eq_dec (gz_mode g) GZ_READ) as [read|wrong].
      2: { eapply (GzipUngetcModeA.call resv);eassumption. }
      destruct (GzipUngetcPosition.decide g) as [positioned|outside].
      + eapply (Cases.positioned_call resv);eassumption.
      + eapply (GzipUngetcServiceSiteA.reach resv look retry seek);try eassumption.
        split;[exact read|]. split;[|exact outside]. apply (GzipUngetcReached.read_conditions dx g);[|exact read].
        split;[now rewrite same_table|]. destruct src as (_ & slot & _ & _ & payload & entry & _).
        exists idx;split;[exact slot|now rewrite entry].
    - unfold Driver.accesses. destruct (Driver.K.hgetDA K_GZ d) as [w dx].
      destruct (Driver.K.boundedDA 257 dx) as [code dy]. destruct (GzRdArmsS.gz_of w) as [[[i n] g]|];exact I. }
  eapply arm;eassumption.
Qed.

Theorem at_reached depth (fits:0<depth<=ARM_STACK_A-SA_DS_FRAME) :
  pending_call depth -> DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots 42%N.
Proof. intros native. apply (at_remaining depth fits). intros p g ch pending _;exact (native p g ch pending). Qed.
End DriverCall.
