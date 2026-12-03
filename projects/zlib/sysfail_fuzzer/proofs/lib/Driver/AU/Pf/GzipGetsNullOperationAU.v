(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2 ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof SA_A43_proof SA_A29_proof SA_A28_proof SA_A05_proof_2
  GzipGetsOperandsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GetGzipAU BoundedInputAU RealOutFrameAU BufferContractAU
  GzipGetsOneContextAU GzipGetsStoppedAU GzipGetsNullReturnAU GzipGetsPublicEntryAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_dsl_step+off)).
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Module Op := SA_A43_proof.
Module Input := GzipGetsOperandsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipGetsRejectedDispatch.
Module Driver := GzipGetsRejectedDispatch.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.

Module Entry := GzipGetsPublicEntryAU.
Definition for_library {rc:runConstT} :=
  ltac:(let T:=eval unfold Driver.combined_for in (@Driver.combined_for rc) in
    let abstracted:=eval pattern OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA in T in
    lazymatch abstracted with ?body _=>exact body end).

Theorem run_for {rc:runConstT} rep (get:@Entry.get_law rc rep) (length_arg:@Entry.length_law rc rep)
    (refile:@GzipGetsNullReturnAU.library_frame rc rep) resv d item :
  Driver.early d item -> for_library rep resv d (Driver.early_result d item).
Proof.
  intros selected F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ok top block fp (c & mc) len frame fake inv room bits res -> -> form cap gzip kit.
  assert (ctx:GzipGetsOneContextAU.ctx resv F FB sv) by exact (conj ok (conj top (conj block (conj len res)))).
  assert (state:Entry.state_for rep F FB R d s m c sv) by exact (conj fp (conj mc (conj (ex_intro _ lo (ex_intro _ mid frame)) fake))).
  assert (room0:Op.room43 d 0 d) by exact (conj room (conj gzip (conj (ArmKitPA.mf_reflA 0 d ltac:(lia) (proj1 (proj1 room))) inv))).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  eapply ExecF.evtF_cut;[eapply (Entry.enter_for rep get length_arg);eassumption|].
  intros ms after. unfold Entry.exit_for,Driver.early_result,Driver.early in *.
  destruct (Input.length_arg d) as [b dx]. cbn [fst snd] in selected.
  destruct after as (cx & fx & mx & formx & roomx & statex & keep & width & branch).
  destruct item as [g|].
  - destruct selected as (idx & e & chosen & payload & guard). rewrite chosen in branch.
    destruct branch as (p & slot & (j0 & j1 & j2 & a3x & a4x & a5x & a6x & a7x & rs9 & j3 & j4 & j5 & j6 & frx & ->)).
    destruct statex as (fpx & mcx & frames & fakex). destruct (refile _ _ _ _ _ _ mcx) as (old & restore).
    unfold arm_regsSAU. eapply ExecF.evtF_cut.
    { eapply GzipGetsStoppedAU.run_at_for with (result:=fun mz=>MemInvAc rep hp AI (arm_ctxA F FB) R dx s mz cx) (d:=dx)(s:=s)(c:=cx)(idx:=idx)(e:=e)(g:=g)(sv:=sv);
        try solve [eassumption|exact (proj2 (proj2 (proj2 roomx)))].
      intros mz after writes mono. apply restore;[exact after|eapply GzipGetsNullReturnAU.stack_frame;eassumption]. }
    intros ms (w1 & w2 & w3 & w4 & mz & -> & mcz & framez & fakez & keepz & modes).
    apply ExecF.evtF_done. eapply (GzipGetsNullReturnAU.returned_for rep refile) with (mx:=mz)(c:=cx)(k:=0)(idx:=idx)(p:=p);
      try solve [eassumption|lia|apply Zone.fpk_refl|exact (conj fpx (conj mcz (conj framez fakez)))|eapply ASpPresSAU.presFA_trans;eassumption].
    + destruct slot as (pos & index & table & _ & ptr). unfold Op.gzslot43. rewrite table. exact (conj pos (conj index (conj payload ptr))).
    + replace (ret_pc (pc 1140)) with (pc 1140) by (apply bv_eq;vm_compute;reflexivity).
      unfold BufferContractAU.ret37,arm_regsSAU;repeat eexists.
  - rewrite selected in branch. destruct statex as (fpx & mcx & (lx & mdx & framex) & fakex).
    destruct branch as (a & s6x & s7x & s8x & s9x & s10x & s11x &
      rr & j0 & j1 & j2 & a1x & a2x & a3x & a4x & a5x & a6x & a7x & j3 & j4 & j5 & j6 & frx & ->).
    apply ExecF.evtF_done,implMDA_ret,ExecF.evtF_done. split;[apply Zone.fpk_refl|].
    exists rr,j0,j1,j2,a,a1x,a2x,a3x,a4x,a5x,a6x,a7x,s6x,s7x,s8x,s9x,s10x,s11x,j3,j4,j5,j6,frx,fx,mx,lx,mdx.
    split;[reflexivity|]. split;[exact formx|]. split;[unfold DSL_SKIP;lia|]. split;[now exists cx|].
    split;[exact framex|]. split;[exact fakex|]. split;[exact keep|].
    eapply SA_A37_proof.mf_arm_frame37;[exact (proj1 (proj2 (proj2 roomx)))|lia].
Qed.

Theorem run {rc:runConstT} resv d item : Driver.early d item -> Driver.combined_for resv d (Driver.early_result d item).
Proof. exact (run_for _ GetGzipAU.get BoundedInputAU.read GzipGetsNullReturnAU.ordinary_frame resv d item). Qed.

Theorem operation {rc:runConstT} resv d g : Driver.selected d g -> Driver.combined_status resv d g.
Proof. intro pick;apply (run resv d (Some g));now apply Driver.selected_early. Qed.
Definition dispatch {rc:runConstT} resv := Driver.combined resv (operation resv).
Definition dispatch_early {rc:runConstT} resv := Driver.combined_early resv (run resv).
