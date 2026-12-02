(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A34_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg StackA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
Import ListNotations.
Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation ablk3 := (AsanCtrl.aptr * Z * Z)%type.

Section Op34.
   
  Lemma sa34_changed_slot i (c c' : vmc) k p n :
    nth i (mv_h c) hzero = (k,p,n) -> p <> 0 ->
    nth i (mv_h c') hzero = hzero -> mv_h c' <> mv_h c.
  Proof. intros OLD NONZERO NEW EQ. rewrite EQ, OLD in NEW. unfold hzero in NEW. congruence. Qed.

  Lemma sa34_first_fd_row hs i fd :
    (i < length hs)%nat ->
    (forall j, (j < i)%nat -> S_A34_proof.ff_match K_FD (same_fd fd) (nth j hs h_empty) = false) ->
    S_A34_proof.ff_match K_FD (same_fd fd) (nth i hs h_empty) = true ->
    forget_fd fd hs = forget_slot (N.of_nat i) hs.
  Proof.
    intros B PRE HIT. unfold forget_fd, forget_slot. rewrite KitFacts.set_nthN_set_nth, Nat2N.id.
    apply S_A34_proof.forget_first_at; assumption.
  Qed.
End Op34.
