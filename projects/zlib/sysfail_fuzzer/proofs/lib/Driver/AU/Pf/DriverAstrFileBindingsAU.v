(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFileEffectsAU DriverAstrFileTrampAU DriverAstrFileWindowAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require F_tramp_sysm_file_set F_tramp_sysm_file_digest.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileEffectsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation dep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.FSET_DEPTH_A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileTrampAU FileWindowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import FileWalkAU FileJoinAU FileSourceSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Section FileBindings.
 Context {rc:runConstT}.
 Lemma count_word F m mx n k : actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
  cnt29 F m n -> munch (DriverAstrFileEffectsAU.writes (ac_s1 F-k) (ac_s1 F)) m mx ->
  wmono psegsAUS m mx -> cnt29 F mx n.
 Proof.
   intros (AL & LO & DEP & SP & HI & _) ESP OLD MU WM. pose proof (@ATOP_lo rc) as AT.
   assert (fin<=HIGHMEM_LO) by (vm_compute;discriminate).
   unfold cnt29 in *. eapply rw_cells_transport;[exact OLD|exact MU|exact WM|].
   cbn [DriverAstrFileEffectsAU.writes disjoint_from cells_size csize]. unfold ARM_STACK_A,SAU_DS_FRAME,HIGHMEM_LO in *. repeat split;first [left;lia|right;lia].
 Qed.
 Theorem set_call : FSET29_stmt librep hp AI.
 Proof.
   intros F FB R d s m c sv src p P t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
    (OK & ESP & BK & LEN) (FP & MC & DF & DK) FRM BY CAP PV CNT B (BUF & AP).
   set (n:=Z.of_nat (length p)) in *.
   destruct (SysState.sysm_file_set (zt_sys (d_t d)) p n false) as [r st] eqn:SET.
   unfold arm_regsSAU. eapply DriverAstrFileTrampAU.file_set with (d:=d) (s:=s) (c:=c) (sv:=sv) (FB:=FB) (p:=p);
     try eassumption.
   fold n. rewrite SET. intros mx MC1 DF1 DK1 PR MU WM u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6.
   apply evtF_done. exists fc,mx,c. split.
   { exists (wz SA29_RET_SET),u0,u1,u2,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,FR. replace (ret_pc (wz SA29_RET_SET)) with (wz SA29_RET_SET) by (apply bv_eq;vm_compute;reflexivity). reflexivity. }
   split;[exact FRM|]. split;[exact (conj FP (conj MC1 (conj DF1 DK1)))|].
   split;[eapply count_word;eassumption|exact PR].
 Qed.
 Theorem digest_call : DIG29_stmt librep hp AI.
 Proof.
   intros F FB R d s m c sv rcw n t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
    (OK & ESP & BK & LEN) (FP & MC & DF & DK) FRM.
   unfold arm_regsSAU. eapply DriverAstrFileTrampAU.digest with (d:=d) (s:=s) (c:=c) (sv:=sv) (FB:=FB);try eassumption.
   intros mx MC1 DF1 DK1 PR MU WM u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6.
   apply evtF_done. exists fc,mx,c. split.
   { exists (wz SA29_RET_DIG),u0,u1,u2,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,FR. replace (ret_pc (wz SA29_RET_DIG)) with (wz SA29_RET_DIG) by (apply bv_eq;vm_compute;reflexivity). reflexivity. }
   assert (ID:forall t,zt_set_sys t (zt_sys t)=t) by (intros [];reflexivity).
   rewrite ID in MC1. replace (sd_t d (d_t d)) with d in MC1 by (destruct d;reflexivity).
   split;[exact FRM|]. split;[exact (conj FP (conj MC1 (conj DF1 DK1)))|exact PR].
 Qed.
 Theorem static_source : SCFILE29_stmt librep hp AI.
 Proof.
   intros F FB R d s m c sv n (OK & ESP & BK & LEN) (FP & MC & DF & DK) NN.
   destruct (DriverAstrFileWindowAU.window F FB R d s m c n OK ESP FP MC NN) as (SZ & BUF & AP).
   split;[exact SZ|exact (conj BUF AP)].
 Qed.
End FileBindings.
