(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Image Arr Mem Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS TrampSysStmtSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA StdioFilesA RTlsA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA MinvcSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ASpPresSAU ASpKitSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PlanMemoryAU SAU_A28_probe SAU_A54_cl SystemOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation tab := (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
Local Notation fin := (TrampSysStmt.SYS_END AddrAUS.d_fabsent).
Local Notation ptr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation DS := (dstate ptr zt zobj).
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SyscallPostAU InterceptedWritesAU Plan28CallEnvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require F_tramp_sysm_file_set F_tramp_sysm_file_digest.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileEffectsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation dep := TrampSysStmt2SAU.FSET_DEPTH_A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileTrampAU FileWindowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import FileWalkAU FileJoinAU FileSourceSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileFillAU FileArrayCellsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation buf := AddrAUS.d_sc_file.
Local Ltac num := first [reflexivity|apply Z.leb_le;vm_compute;reflexivity|apply Z.ltb_lt;vm_compute;reflexivity].
Section Fill.
 Context {rc:runConstT}.
 Theorem filled : FILLMINV29_stmt librep hp AI.
 Proof.
   intros F FB R d s m mx c n x bs OK ESP BK MC NL XR MU WM MI VAT' PREFIX.
   eapply (FileFillAU.restore F FB R d s m mx c n x);try eassumption.
   destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & er & MO).
   pose proof OK as (_ & LO & DEP & _). pose proof (@ATOP_lo rc) as AT. unfold SAU_DS_FRAME,ARM_STACK_A in ESP,DEP.
   assert (SB:sbufs_cellsA m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto).
   pose proof (actx_site_pushA F FB OK BK) as SITE. pose proof SITE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VI & _).
   change (AddrAUS.img_hi<=V_A F) in VI.
   destruct SB as ((io & IO) & (fb & BF) & (sa & ASR) & (sw & SW)).
   assert (KEEP:forall A k b, A+Z.of_nat k<=AddrAUS.img_hi -> (A+Z.of_nat k<=buf \/ buf+65536<=A) ->
      rw_cells psegsAUS m A [CB k b] -> rw_cells psegsAUS mx A [CB k b]).
   { intros A k b IN AP OLD. eapply rw_cells_transport;[exact OLD|exact MU|exact WM|].
     cbn [cells_size csize disjoint_from]. rewrite Nat.add_0_r. intuition lia. }
   split;[exists io;eapply KEEP;[num|first [left;num|right;num]|exact IO]|]. split.
   - set (k := Z.to_nat n). assert (K:Z.of_nat k=n) by (unfold k;lia).
     assert (KL:(k<=65536)%nat) by (change (Z.to_nat n<=Z.to_nat 65536)%nat;apply Z2Nat.inj_le;lia).
     destruct (FileArrayCellsAU.rw_cells_CB_split3_29 m buf 65536 0 k fb KL BF) as (ZERO & _ & TAIL).
     assert (ZI:rw_cells psegsAUS mx buf [CB 0 (firstn 0 fb)]).
     { eapply rw_cells_transport;[exact ZERO|exact MU|exact WM|]. cbn [cells_size csize disjoint_from].
       assert (buf+65536<=AddrAUS.img_hi) by num. intuition lia. }
     assert (KT:Z.of_nat (65536-0-k)=65536-n) by (rewrite Nat.sub_0_r,Nat2Z.inj_sub by exact KL;change (65536-Z.of_nat k=65536-n);lia).
     assert (TA:rw_cells psegsAUS mx (buf+Z.of_nat 0+Z.of_nat k) [CB (65536-0-k) (skipn (0+k) fb)]).
     { eapply rw_cells_transport;[exact TAIL|exact MU|exact WM|].
       cbn [cells_size csize disjoint_from]. rewrite Nat.add_0_r,KT. assert (buf+65536<=AddrAUS.img_hi) by num. intuition lia. }
     change (rw_cells psegsAUS mx (buf+Z.of_nat 0) [CB k bs]) in PREFIX.
     assert (KZ:cells_size [CB k bs]=k) by (cbn;lia).
     rewrite <-KZ in TA at 1.
     destruct (FileArrayCellsAU.rw_cells_CB_join3_29 mx buf 0 (65536-0-k)%nat (firstn 0 fb) (skipn (0+k) fb) [CB k bs] ZI PREFIX TA) as (v & NEW).
     exists v. replace 65536%nat with (0+cells_size [CB k bs]+(65536-0-k))%nat by (rewrite KZ;lia). exact NEW.
   - split;[exists sa;eapply KEEP;[num|first [left;num|right;num]|exact ASR]|exists sw;eapply KEEP;[num|first [left;num|right;num]|exact SW]].
 Qed.
End Fill.
