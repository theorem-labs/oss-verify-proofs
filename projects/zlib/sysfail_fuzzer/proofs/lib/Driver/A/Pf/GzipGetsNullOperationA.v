(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipGetsRejectedDispatch.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA RTlsA ArmStmtSA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetsOperandsA GzipGetsNullReturnA GzipGetsStoppedA GzipGetsPublicEntryA.
Local Open Scope Z_scope.
Module Driver := GzipGetsRejectedDispatch.
Module Input := GzipGetsOperandsA.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.
Module Op := SA_A43_proof.
Module W := SA_A43_walk.
Module Calc := ArmKitM1SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Module Entry := GzipGetsPublicEntryA.
Theorem run {rc:runConstT} resv d item : Driver.early d item -> Driver.asan_for resv d (Driver.early_result d item).
Proof.
  intros selected F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s7 s8 s9 s10 t3 t4 t5 t6 fr fc m ok top block fp (c & mc) len frame fake inv room bits res -> -> form cap gzip kit.
  assert (ctx:Op.ctx43 resv F FB sv) by exact (conj ok (conj top (conj block (conj len res)))).
  assert (state:Op.st43 lr hp AI F FB R d s m sv) by (exists c;exact (conj fp (conj mc (conj (ex_intro _ lo (ex_intro _ mid frame)) fake)))).
  assert (room0:Op.room43 d 0 d) by exact (conj room (conj gzip (conj (ArmKitPA.mf_reflA 0 d ltac:(lia) (proj1 (proj1 room))) inv))).
  apply Op.implMDA_prefix43. eapply evtF_cut;[eapply Entry.enter;eassumption|].
  intros ms after. unfold Entry.exit,Driver.early_result,Driver.early in *.
  destruct (Input.length_arg d) as [b dx]. cbn [fst snd] in selected.
  destruct after as (cx & fx & mx & formx & roomx & statex & keep & width & branch).
  destruct item as [g|].
  - destruct selected as (idx & e & chosen & payload & guard). rewrite chosen in branch.
    destruct branch as (p & slot & (j0 & j1 & j2 & a3x & a4x & a5x & a6x & a7x & rs9 & rs10 & j3 & j4 & j5 & j6 & frx & ->)).
    destruct statex as (fpx & mcx & frames & fakex). unfold arm_regsSA. eapply evtF_cut.
    { eapply GzipGetsStoppedA.run_at with (d:=dx)(s:=s)(c:=cx)(idx:=idx)(e:=e)(g:=g)(sv:=sv);
        first [eassumption|exact (proj2 (proj2 (proj2 roomx)))]. }
    intros ms (w1 & w2 & w3 & w4 & mz & -> & mcz & framez & fakez & keepz & modes).
    apply evtF_done. eapply GzipGetsNullReturnA.returned with (mx:=mz)(c:=cx)(k:=0)(idx:=idx)(p:=p);
      try solve [eassumption|lia|apply Zone.fpk_refl|exact (conj fpx (conj mcz (conj framez fakez)))|eapply Op.presFA_trans43;eassumption].
    + destruct slot as (pos & index & table & _ & ptr). unfold Op.gzslot43. rewrite table. exact (conj pos (conj index (conj payload ptr))).
    + replace (ret_pc (wz W.SA43_RET_GETS)) with (wz W.SA43_RET_GETS) by (apply bv_eq;vm_compute;reflexivity).
      unfold Op.ret43,arm_regsSA;repeat eexists.
  - rewrite selected in branch.
    destruct branch as (a & s6x & s7x & s8x & s9x & s10x & s11x &
      rr & j0 & j1 & j2 & a1x & a2x & a3x & a4x & a5x & a6x & a7x & j3 & j4 & j5 & j6 & frx & ->).
    apply evtF_done,implMDA_ret,evtF_done. eapply (Op.post43 lr hp AI F FB R R d dx s m mx sv _ _ DSL_SKIP 0);
      first [eassumption|now exists cx|apply Zone.fpk_refl|unfold DSL_SKIP;lia|lia].
Qed.

Theorem operation {rc:runConstT} resv d g : Driver.selected d g -> Driver.asan_status resv d g.
Proof. intro pick;apply (run resv d (Some g));now apply Driver.selected_early. Qed.
Definition dispatch {rc:runConstT} resv := Driver.asan resv (operation resv).
Definition dispatch_early {rc:runConstT} resv := Driver.asan_early resv (run resv).
