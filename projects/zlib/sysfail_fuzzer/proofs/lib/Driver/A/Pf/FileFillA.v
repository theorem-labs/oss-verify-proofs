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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS TrampSysStmtSA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA StdioFilesA RTlsA LayoutA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA MinvcSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ASpPresSA ASpKitSA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof SA_A28_probe SA_A54_cl SystemOperationsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Local Notation librep := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation tab := (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
Local Notation fin := (TrampSysStmt.SYS_END AddrAS.d_fabsent).
Local Notation ptr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation DS := (dstate ptr zt zobj).
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SyscallPostA InterceptedWritesA Plan28CallEnvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require F_tramp_sysm_file_set F_tramp_sysm_file_digest.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require FileEffectsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Local Notation dep := TrampSysStmt2SA.FSET_DEPTH_A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require FileArrayMemoryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Local Notation buf := AddrAS.d_sc_file.
Local Ltac num := first [reflexivity|apply Z.leb_le;vm_compute;reflexivity|apply Z.ltb_lt;vm_compute;reflexivity].
Definition W F n := [(V_A F+168,V_A F+176);(buf,buf+n)].
Local Ltac fixed :=
 match goal with |- disjoint_from (W ?F ?n) ?a ?k =>
   assert (C1:a+k<=AddrAS.img_hi) by num;
   assert (C2:a+k<=buf \/ buf+65536<=a) by (first [left;num|right;num]);
   unfold W;cbn [disjoint_from]; intuition lia
 end.
Section Fill.
 Context {rc:runConstT}.
 Lemma recovery : FileArrayMemoryA.file_array_stmt librep hp AI.
 Proof. assert (BI:A_DSLC_LO<=buf /\ buf+65536<=A_DSLC_HI) by (split;num). apply FileArrayMemoryA.restore;first [operation_frame|operation_cell|rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity]. Qed.
 Lemma restore F FB RNG (d:DS) s m m' c n x :
   actx_okA F -> ABase.ablk FB (FB+1024) -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
   0<n<65536 -> 0<=x<2^64 -> munch (W F n) m m' -> wmono psegsAS m m' ->
   mem_inv psegsAS m' -> VAT psegsAS m' (V_A F) (set_rng c x) -> sbufs_cellsA m' ->
   MemInvAc librep hp AI (arm_ctxA F FB) RNG (sd_rng d x) s m' (set_rng c x) /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
 Proof.
   intros OK BK MC NN XR MU WM MI VAT' SB'.
   pose proof (actx_site_pushA F FB OK BK) as SITE.
   destruct (proj1 (A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & er & MO).
   pose proof MO as (V & REL & WF & CH & SCR & HEAP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & ST & AUX & RTC & SH & SW & SHV & GLOB & VHU & PENA & EE & SYS & _).
   pose proof SITE as (AL & LOW & ROOM & SP & TOP & _ & _ & _ & _ & FKA & _ & _ & _ & RV & VI & _).
   change (AddrAS.img_hi<=V_A F) in VI. change (amem_rng (V_A F) SA_V_SIZE) in RV.
   pose proof (SA_A28_proof.v_belowA _ SITE) as VB. change (V_A F+SA_V_SIZE<=ac_lo F) in VB.
   change (ATOP+4096<=ac_lo F) in LOW. change (ac_lo F+ARM_STACK_A<=ac_sp F) in ROOM.
   change (ac_sp F<=ac_ab F) in SP. change (ac_ab F<=2^47) in TOP.
   pose proof (@ATOP_lo rc) as AT.
   assert (BI : 0<=buf /\ buf+65536<=AddrAS.img_hi /\ AddrAS.img_hi<=SHB /\ A_DSLC_LO<=buf /\ buf+65536<=A_DSLC_HI) by (repeat split;num).
   assert (BOUT : forall b, In b (ac_lb (arm_ctxA F FB)++LA++LBL) -> disjoint_from (W F n) (ab3_addr b) (ab3_size b)).
   { intros b I. pose proof (V_apart_blk AI (arm_ctxA F FB) 0 RNG s LA LBL m HEAP SITE b I) as AB.
     pose proof (proj1 (blkA_range AI _ _ _ (arm_ctxA F FB) LA LBL m b HEAP I)) as BB.
     pose proof (ABase.ablk_lin _ _ BB) as (IB & _). unfold ABase.AIMG_HI in IB.
     change (ab3_addr b+ab3_size b<=V_A F \/ V_A F+SA_V_SIZE<=ab3_addr b) in AB.
     unfold W,SA_V_SIZE in *; cbn [disjoint_from];intuition lia. }
   assert (WA : win_amem (W F n)).
   { unfold W. constructor;[|constructor;[|constructor]];cbn [fst snd];unfold amem_rng,SA_V_SIZE,SHB,HIGHMEM_LO in *;lia. }
   assert (SHOUT:forall a,0<=a<2^47 -> outside (W F n) (shadow_of a)).
   { intros a A. pose proof (ASpKitSA.shadow_band a A) as RB. unfold W;cbn [outside];unfold amem_rng,SA_V_SIZE in RV;intuition lia. }
   assert (OUT : forall b a, In b (ac_lb (arm_ctxA F FB)++LA++LBL) -> ab3_addr b<=a<ab3_addr b+ab3_size b -> outside (W F n) a).
   { intros b a I B. pose proof (BOUT _ I). unfold W in *;cbn [disjoint_from outside] in *;intuition lia. }
   assert (SCR' : scratch_okA m' (sd_rng d x) LA).
   { eapply scratch_okA_munchD;[exact SCR|reflexivity|exact MU|fixed|fixed|fixed|fixed|].
     intros b I. apply BOUT. apply in_or_app;right;apply in_or_app;left;exact I. }
   assert (SO':stdout_file m' (psa_so s)) by (eapply stdout_file_munchA;[exact SO|exact MU|fixed|fixed]).
   assert (SYS':TrampSysStmtSA.sys_cells m' (zt_sys (d_t d))) by (eapply sys_cells_munchSA;[exact SYS|exact MU|fixed]).
   assert (ERR':rw_cells psegsAS m' RERRNO_A [C4 (wz (zt_errno (d_t d)))]).
   { rewrite <-EE. eapply rw_cells_transport;[exact ERR|exact MU|exact WM|]. change (disjoint_from (W F n) RERRNO_A 4). fixed. }
   assert (ST' : stk psegsAS m' (ac_lo F) (ac_sp F)).
   { eapply A_dkitF.stk_wmonoA;[exact ST|lia|exact WM]. }
   assert (SH' : stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
   { unfold stk_shz0 in *. eapply shz0_munch_band;[exact SH|exact MU|exact WA| | |];unfold ARM_STACK_A,HIGHMEM_LO in *;lia. }
   assert (TI:forall t,zt_set_errno (zt_set_sys t (zt_sys t)) (zt_errno t)=t) by (intros [];reflexivity).
   assert (DTE: d_t (sd_rng d x)=zt_set_errno (zt_set_sys (d_t d) (zt_sys (d_t d))) (zt_errno (d_t d))) by (rewrite TI;reflexivity).
   assert (LR':librep m' (sd_rng d x) (pws (set_rng c x)) LA LBL).
   { change (librep m' (sd_rng d x) (pws c) LA LBL). eapply (SystemOperationsA.syscall_state m m' d _ (pws c) LA LBL (zt_sys (d_t d)) (zt_errno (d_t d)));
       [exact LR|reflexivity|reflexivity|reflexivity|exact DTE| |exact (SystemOperationsA.syscall_errno _ _ _ _ _ LR)].
     assert (KB:forall a, ((exists b, In b LBL /\ ab3_addr b<=a<ab3_addr b+ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b<=a<ab3_addr b+ab3_size b)) ->
                  outside (W F n) a /\ 0<=a<2^47).
     { intros a H. assert (I:exists b,In b (ac_lb (arm_ctxA F FB)++LA++LBL) /\ ab3_addr b<=a<ab3_addr b+ab3_size b).
       { destruct H as [(b & I & B)|(b & I & B)];exists b;split;try exact B;apply in_or_app;right;apply in_or_app;[right;exact I|left;apply In_lib_arenaA;exact I]. }
       destruct I as (b & I & B). split;[eapply OUT;eassumption|]. pose proof (ABase.ablk_lin _ _ (proj1 (blkA_range AI _ _ _ (arm_ctxA F FB) LA LBL m b HEAP I)));lia. }
     intros a B H. split;[apply MU;rewrite wa_unsigned by lia|exact (WM _)]. destruct H as [H|[H|[H|(q & I & ->)]]].
     - exact (proj1 (KB _ (or_introl H))).
     - exact (proj1 (KB _ (or_intror H))).
     - unfold LibRepA.statics_rngA,LibRepA.ihdr_rangeA in H. unfold W;cbn [outside];lia.
     - apply SHOUT. exact (proj2 (KB q I)). }
   split.
   - eapply (recovery false (arm_ctxA F FB) 0 RNG d (sd_rng d x) s m m' [(V_A F+168,V_A F+176)] [] c (set_rng c x) LA LBL er (zt_sys (d_t d)) (zt_errno (d_t d)));
      [exact MO|exact SITE|discriminate| |exact WM| |intros iv []|exact MI|exact ST'|exact SO'|exact SH'|exact SCR'|exact VAT'| | |reflexivity|reflexivity|reflexivity|reflexivity|exact DTE|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact SYS'|exact ERR'|exact SB'|exact LR'].
     + intros a H. apply MU. cbn [app FileArrayMemoryA.file_win outside] in H. unfold W;cbn [outside];intuition lia.
     + eapply warmA_cons_V;[change (V_A F<=V_A F+168);lia|change (V_A F+176<=V_A F+SA_V_SIZE);unfold SA_V_SIZE;lia|apply warmA_nil].
     + destruct d,c. unfold vm_rel in *;cbn in *;tauto.
     + destruct WF;constructor;cbn;assumption.
   - intros a H HC. split;[apply MU;rewrite wa_unsigned by lia|exact (WM _)].
     destruct HC as [[R NV]|[(b & I & R)|[(b & I & R & NV)|[((iv & I & R) & N)|(p & [R|(b & I & R)] & _ & ->)]]]].
     + change (ac_sp F<=a<2^47) in R. unfold ARM_STACK_A in ROOM. unfold W;cbn [outside];unfold SA_V_SIZE in VB;intuition lia.
     + eapply OUT;[apply in_or_app;left;exact I|exact R].
     + pose proof (ABase.ablk_lin _ _ (FKA _ I)) as (IB & _). unfold ABase.AIMG_HI in IB.
       assert (VD:~(V_A F<=a<V_A F+SA_V_SIZE)) by (intro U;apply NV;right;exact U). unfold W;cbn [outside];unfold SA_V_SIZE in VD;intuition lia.
     + pose proof (AMalloc_iface.AI_aci_img AI iv I) as IB. unfold ABase.AIMG_HI in IB. unfold W;cbn [outside];assert (~(buf<=a<buf+n)) by (intro R2;apply N;left;lia);intuition lia.
     + apply SHOUT. change (ac_sp F<=p<2^47) in R. unfold ARM_STACK_A in ROOM;unfold HIGHMEM_LO in *;lia.
     + apply SHOUT. pose proof (ABase.ablk_lin _ _ (FKA _ I));lia.
 Qed.
End Fill.
