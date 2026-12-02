(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrSyscallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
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
Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation tab := (TrampSysStmt.PLAN_TAB OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fabsent).
Local Notation fin := (TrampSysStmt.SYS_END OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fabsent).
Local Notation ptr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation DS := (dstate ptr zt zobj).
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SyscallPostAU InterceptedWritesAU Plan28CallEnvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Definition writes l h:= [(l,h);(tab,fin)].
Section Files.
 Context {rc:runConstT}.
 Lemma state F FB R (d:DS) s m mx c sv k st :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc librep hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  0<=k -> ac_lo F+4096<=ac_s1 F-k -> munch (writes (ac_s1 F-k) (ac_s1 F)) m mx -> wmono psegsAUS m mx ->
  mem_inv psegsAUS mx -> stk psegsAUS mx (ac_lo F) (ac_s1 F) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells mx st ->
  MemInvAc librep hp AI (arm_ctxA F FB) R (sd_t d (zt_set_sys (d_t d) st)) s mx c /\
  (exists lo mid,dframeA F FB lo mid sv mx) /\ dfkA FB mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx.
 Proof.
  intros OK ESP BK LEN FP MC DF DK K SL MU WM MI ST SYS.
  destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & er & MO).
  pose proof MO as (_ & _ & _ & _ & _ & _ & LR & _ & _ & _ & _ & _ & _ & _ & ER & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EE & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SystemOperationsAU.syscall_errno m d (pws c) LA LBL (proj1 LR)) as VR. rewrite EE in ER.
  assert (NUM:RERRNO_A+4<=HIGHMEM_LO /\ fin<=RERRNO_A) by (split;vm_compute;discriminate).
  assert (SLO:HIGHMEM_LO<=ac_s1 F-k) by (destruct OK as (_ & AL & _);pose proof (@ATOP_lo rc);unfold HIGHMEM_LO;lia).
  assert (EX:rw_cells psegsAUS mx RERRNO_A [C4 (wz (zt_errno (d_t d)))]).
  { eapply rw_cells_transport;[exact ER|exact MU|exact WM|]. unfold writes;cbn [disjoint_from cells_size csize];intuition lia. }
  assert (M:munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SyscallPostAU.writes (ac_s1 F-k) (ac_s1 F)) m mx).
  { eapply munch_weaken;[|exact MU]. intros a O. unfold writes,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SyscallPostAU.writes in *;cbn [outside] in *;tauto. }
  destruct (DriverAstrSyscallAU.restore F FB R d s m mx c sv k st (zt_errno (d_t d)) OK ESP BK LEN FP MC DF DK K SL M WM MI ST SYS EX VR)
    as (MC' & DF' & DK' & PR).
  split;[|split;[exact DF'|split;[exact DK'|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact PR];intros a H;right;exact H]]].
  replace (zt_set_sys (d_t d) st) with (zt_set_errno (zt_set_sys (d_t d) st) (zt_errno (d_t d))) by (destruct (d_t d);reflexivity).
  exact MC'.
 Qed.
 Lemma stack_unchanged m mx sp k :
   0<=bv_unsigned sp-k -> 0<k -> bv_unsigned sp<=2^47 ->
   stk_shz0 psegsAUS m (bv_unsigned sp) k -> stk_shz0 psegsAUS mx (bv_unsigned sp) k ->
   munch [(bv_unsigned sp-k,bv_unsigned sp);(tab,fin);OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.stk_shadow_ivlA sp k] m mx ->
   munch (writes (bv_unsigned sp-k) (bv_unsigned sp)) m mx.
 Proof.
   intros SL D SH Z0 Z1 M. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InterceptedWritesAU.shadow_restored m mx sp k);try eassumption.
   eapply munch_weaken;[|exact M]. intros a H. unfold writes in *;destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.stk_shadow_ivlA sp k);cbn [outside] in *;tauto.
 Qed.
End Files.
