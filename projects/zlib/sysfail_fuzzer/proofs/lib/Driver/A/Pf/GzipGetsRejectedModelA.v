(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipGetsRejected ZHooksS GzqS SysState DslZlibDSA ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA ZArmsModelSA ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof GzipGetsOperandsA GzipGetsOneModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import ListNotations. Local Open Scope Z_scope.
Module Op := SA_A43_proof.
Module Input := GzipGetsOperandsA.
Module Select := GzipGetsOneModelA.
Module Calc := ArmKitM1SA.
Module ByteInput := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).

Lemma call_at {rc:runConstT} resv len g d s : GzipGetsRejected.early len g ->
  Op.mGG43 resv len g d s=retD (None,g) d s.
Proof.
  intro rejected. unfold Op.mGG43,ZHooksS.zliftS. cbn [bindD getD mbind mret ITree.ebind ITree.bind fst snd].
  rewrite GzipGetsRejected.null_at by assumption. cbn [ZIface.sret ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD
    bindD modifyD retD mbind mret ITree.ebind ITree.bind fst snd].
  change (mret ((@None (list Z),g),ZliftSKitP.zexit (ZHooksS.gs0 d) d) s=mret ((None,g),d) s).
  now rewrite ZliftSKitP.zexit_gs0.
Qed.

Lemma call {rc:runConstT} resv len g d s : GzipGetsRejected.rejected g ->
  Op.mGG43 resv len g d s=retD (None,g) d s.
Proof. intro rejected;apply call_at;now right. Qed.

Local Lemma handles (d:DS) : d_h (snd (Input.length_arg d))=d_h d.
Proof.
  assert (byte:forall x:DS,d_h (snd (ByteInput.u8DA x))=d_h x).
  { intro x;unfold ByteInput.u8DA;destruct (d_fe x<=?d_pc x);reflexivity. }
  unfold Input.length_arg,Calc.boundedDA,Calc.u16DA.
  pose proof (byte (Input.next d)) as one.
  destruct (ByteInput.u8DA (Input.next d)) as [a first];cbn [snd] in one.
  pose proof (byte first) as two. destruct (ByteInput.u8DA first) as [b second];cbn [snd] in two |- *.
  rewrite two,one;reflexivity.
Qed.

Definition status len g := bindD (Op.mNT43 len 1 (GzqS.gz_errnum g) (GzqS.gzeof_m g)) (fun _=>retD DSL_LIBERR).

Theorem operation_at {rc:runConstT} resv sc (d:DS) s i e g :
  ArmSpecSA.dinv d -> fst (Calc.hgetDA K_GZ d)=Some (i,e) -> h_p e=Some (ZO_gz g) -> GzipGetsRejected.early (Z.of_N (fst (Input.length_arg d))) g ->
  let '(b,dx):=Input.length_arg d in
  ZArmsModelSA.ZSTEPSA resv sc 43%N d s=status (Z.of_N b) g dx s.
Proof.
  intros inv chosen payload rejected. pose proof (Select.selector d) as [after slot].
  rewrite chosen in slot. destruct slot as [index selected].
  pose proof (Select.same_slot d i e g inv index selected payload (Select.selected_kind d i e chosen)) as same.
  assert (selection:Calc.hgetDA K_GZ d=(Some (i,e),Input.next d))
    by (destruct (Calc.hgetDA K_GZ d);cbn [fst snd] in chosen,after;congruence).
  pose proof (handles d) as kept. destruct (Input.length_arg d) as [b dx] eqn:bound;cbn [fst snd] in kept,rejected.
  assert (same':Op.hs43 dx i g (h_n e)=dx).
  { replace (Op.hs43 dx i g (h_n e)) with (sd_h dx (d_h (Op.hs43 d i g (h_n e))))
      by (unfold Op.hs43;cbn [sd_h d_h];rewrite kept;reflexivity).
    rewrite same,<-kept. destruct dx;reflexivity. }
  change (GzGetsArmS.op_gz_gets (amallocD resv) afreeD psa_so set_so_psa d s=status (Z.of_N b) g dx s).
  unfold GzGetsArmS.op_gz_gets,bindD,mbind. rewrite Calc.dsl_hget_runA,selection.
  cbn [mret ITree.ebind ITree.bind fst snd]. rewrite Calc.dsl_bounded_runA.
  fold (Input.length_arg d). rewrite bound. cbn [mret ITree.ebind ITree.bind fst snd]. rewrite payload.
  fold (Op.mGG43 resv (Z.of_N b) g). rewrite call_at by assumption.
  cbn [retD mret ITree.ebind ITree.bind fst snd ZArmsGen.hstore modifyD mbind].
  change (status (Z.of_N b) g (Op.hs43 dx i g (h_n e)) s=status (Z.of_N b) g dx s);now rewrite same'.
Qed.

Theorem operation {rc:runConstT} resv sc (d:DS) s i e g :
  ArmSpecSA.dinv d -> fst (Calc.hgetDA K_GZ d)=Some (i,e) -> h_p e=Some (ZO_gz g) -> GzipGetsRejected.rejected g ->
  let '(b,dx):=Input.length_arg d in
  ZArmsModelSA.ZSTEPSA resv sc 43%N d s=status (Z.of_N b) g dx s.
Proof. intros inv chosen payload reject. apply (operation_at resv sc d s i e g);auto. now right. Qed.

Theorem missing {rc:runConstT} resv sc (d:DS) s : fst (Calc.hgetDA K_GZ d)=None ->
  ZArmsModelSA.ZSTEPSA resv sc 43%N d s=retD DSL_SKIP (snd (Input.length_arg d)) s.
Proof.
  intro none. pose proof (proj1 (Select.selector d)) as after.
  assert (pick:Calc.hgetDA K_GZ d=(None,Input.next d)) by
    (destruct (Calc.hgetDA K_GZ d);cbn [fst snd] in none,after;congruence).
  change (GzGetsArmS.op_gz_gets (amallocD resv) afreeD psa_so set_so_psa d s=retD DSL_SKIP (snd (Input.length_arg d)) s).
  unfold GzGetsArmS.op_gz_gets,bindD,mbind. rewrite Calc.dsl_hget_runA,pick.
  cbn [mret ITree.ebind ITree.bind fst snd]. rewrite Calc.dsl_bounded_runA.
  fold (Input.length_arg d). destruct (Input.length_arg d);reflexivity.
Qed.

Theorem dispatch {rc:runConstT} resv sc (d:DS) s i e g :
  SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX -> ArmSpecSA.dinv d ->
  fst (Calc.hgetDA K_GZ d)=Some (i,e) -> h_p e=Some (ZO_gz g) -> GzipGetsRejected.rejected g ->
  let '(b,dx):=Input.length_arg d in
  DslRunD.dtD_step (DslZlibDSA.zlib_targetSA resv (ZArmsModelSA.ZSTEPSA resv sc) (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS)
    43%N d s=status (Z.of_N b) g dx s.
Proof.
  intros cap inv chosen payload rejected. pose proof (operation resv sc d s i e g inv chosen payload rejected) as result.
  destruct (Input.length_arg d);rewrite GzipModel.capped_step by (first [exact cap|lia]);exact result.
Qed.
