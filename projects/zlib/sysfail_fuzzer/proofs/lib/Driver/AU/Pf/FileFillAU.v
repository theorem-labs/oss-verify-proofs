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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileArrayMemoryAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciCellsStatSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation buf := AddrAUS.d_sc_file.
Local Ltac num := first [reflexivity|apply Z.leb_le;vm_compute;reflexivity|apply Z.ltb_lt;vm_compute;reflexivity].
Definition W F n := [(V_A F+168,V_A F+176);(buf,buf+n);(ac_s1 F-16,ac_s1 F)].
Local Ltac fixed :=
 match goal with |- disjoint_from (W ?F ?n) ?a ?k =>
   assert (C1:a+k<=AddrAUS.img_hi) by num;
   assert (C2:a+k<=buf \/ buf+65536<=a) by (first [left;num|right;num]);
   unfold W;cbn [disjoint_from]; intuition lia
 end.
Section Fill.
 Context {rc:runConstT}.
 Lemma recovery : FileArrayMemoryAU.file_array_stmt librep hp AI.
 Proof. assert (BI:A_DSLC_LO<=buf /\ buf+65536<=A_DSLC_HI) by (split;num). apply FileArrayMemoryAU.restore;first [operation_frame|operation_cell|destruct AciCellsStatSAU.cell_dslcSAU as (iv & I & L & H);cell_end iv I]. Qed.
 Lemma restore F FB RNG (d:DS) s m m' c n x :
   actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
   0<n<65536 -> 0<=x<2^64 -> munch (W F n) m m' -> wmono psegsAUS m m' ->
   mem_inv psegsAUS m' -> VAT psegsAUS m' (V_A F) (set_rng c x) -> sbufs_cellsA m' ->
   MemInvAc librep hp AI (arm_ctxA F FB) RNG (sd_rng d x) s m' (set_rng c x) /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
 Proof.
   intros OK ESP BK MC NN XR MU WM MI VAT' SB'.
   pose proof (actx_site_pushA F FB OK BK) as SITE.
   destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & er & MO).
   pose proof MO as (V & REL & WF & CH & SCR & HEAP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & ST & AUX & RTC & SH & SW & SHV & GLOB & VHU & PENA & EE & SYS & _).
   pose proof SITE as (AL & LOW & ROOM & SP & TOP & _ & _ & _ & _ & FKA & _ & _ & _ & RV & VI & _).
   change (AddrAUS.img_hi<=V_A F) in VI. change (amem_rng (V_A F) SAU_V_SIZE) in RV.
   pose proof (PlanMemoryAU.v_belowA _ SITE) as VB. change (V_A F+SAU_V_SIZE<=ac_lo F) in VB.
   change (ATOP+4096<=ac_lo F) in LOW. change (ac_lo F+ARM_STACK_A<=ac_sp F) in ROOM.
   change (ac_sp F<=ac_ab F) in SP. change (ac_ab F<=2^47) in TOP.
   pose proof (@ATOP_lo rc) as AT. unfold SAU_DS_FRAME,ARM_STACK_A in ESP,ROOM.
   assert (BI : 0<=buf /\ buf+65536<=AddrAUS.img_hi /\ AddrAUS.img_hi<=SHB /\ A_DSLC_LO<=buf /\ buf+65536<=A_DSLC_HI) by (repeat split;num).
   assert (BOUT : forall b, In b (ac_lb (arm_ctxA F FB)++LA++LBL) -> disjoint_from (W F n) (ab3_addr b) (ab3_size b)).
   { intros b I. pose proof (V_apart_blk AI (arm_ctxA F FB) 0 RNG s LA LBL m HEAP SITE b I) as AB.
     destruct (blkA_range AI _ _ _ (arm_ctxA F FB) LA LBL m b HEAP I) as (BB & BSZ & BT).
     pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ BB) as (IB & _). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in IB.
     change (ab3_addr b+ab3_size b<=V_A F \/ V_A F+SAU_V_SIZE<=ab3_addr b) in AB.
     unfold W,SAU_V_SIZE in *; cbn [disjoint_from];intuition lia. }
   assert (WA : win_amem (W F n)).
   { unfold W. constructor;[|constructor;[|constructor;[|constructor]]];cbn [fst snd];unfold amem_rng,SAU_V_SIZE,SHB,HIGHMEM_LO in *;lia. }
   assert (SHOUT:forall a,0<=a<2^47 -> outside (W F n) (shadow_of a)).
   { intros a A. pose proof (ASpKitSAU.shadow_band a A) as RB. unfold W;cbn [outside];unfold amem_rng,SAU_V_SIZE,HIGHMEM_LO,ATOP_MIN in *;intuition lia. }
   assert (OUT : forall b a, In b (ac_lb (arm_ctxA F FB)++LA++LBL) -> ab3_addr b<=a<ab3_addr b+ab3_size b -> outside (W F n) a).
   { intros b a I B. pose proof (BOUT _ I). unfold W in *;cbn [disjoint_from outside] in *;intuition lia. }
   assert (SCR' : scratch_okA m' (sd_rng d x) LA).
   { eapply scratch_okA_munchD;[exact SCR|reflexivity|exact MU|fixed|fixed|fixed|fixed|].
     intros b I. apply BOUT. apply in_or_app;right;apply in_or_app;left;exact I. }
   assert (SO':stdout_file m' (psa_so s)) by (eapply stdout_file_munchA;[exact SO|exact MU|fixed|fixed]).
   assert (SYS':TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d))) by (eapply sys_cells_munchSAU;[exact SYS|exact MU|fixed]).
   assert (ERR':rw_cells psegsAUS m' RERRNO_A [C4 (wz (zt_errno (d_t d)))]).
   { rewrite <-EE. eapply rw_cells_transport;[exact ERR|exact MU|exact WM|]. change (disjoint_from (W F n) RERRNO_A 4). fixed. }
   assert (ST' : stk psegsAUS m' (ac_lo F) (ac_sp F)).
   { eapply A_dkitF.stk_wmonoA;[exact ST|lia|exact WM]. }
   assert (SH' : stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A).
   { unfold stk_shz0 in *. eapply shz0_munch_band;[exact SH|exact MU|exact WA| | |];unfold ARM_STACK_A,HIGHMEM_LO in *;lia. }
   assert (TI:forall t,zt_set_errno (zt_set_sys t (zt_sys t)) (zt_errno t)=t) by (intros [];reflexivity).
   assert (DTE: d_t (sd_rng d x)=zt_set_errno (zt_set_sys (d_t d) (zt_sys (d_t d))) (zt_errno (d_t d))) by (rewrite TI;reflexivity).
   assert (LR':librep m' (sd_rng d x) (pws (set_rng c x)) LA LBL).
   { change (librep m' (sd_rng d x) (pws c) LA LBL). eapply (SystemOperationsAU.syscall_state m m' d _ (pws c) LA LBL (zt_sys (d_t d)) (zt_errno (d_t d)));
       [exact LR|reflexivity|reflexivity|reflexivity|exact DTE| |exact (SystemOperationsAU.syscall_errno _ _ _ _ _ LR)].
     assert (KB:forall a, ((exists b, In b LBL /\ ab3_addr b<=a<ab3_addr b+ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b<=a<ab3_addr b+ab3_size b)) ->
                  outside (W F n) a /\ 0<=a<2^47).
     { intros a H. assert (I:exists b,In b (ac_lb (arm_ctxA F FB)++LA++LBL) /\ ab3_addr b<=a<ab3_addr b+ab3_size b).
       { destruct H as [(b & I & B)|(b & I & B)];exists b;split;try exact B;apply in_or_app;right;apply in_or_app;[right;exact I|left;apply In_lib_arenaA;exact I]. }
       destruct I as (b & I & B). split;[eapply OUT;eassumption|]. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ (proj1 (blkA_range AI _ _ _ (arm_ctxA F FB) LA LBL m b HEAP I)));lia. }
     intros a B H. split;[apply MU;rewrite wa_unsigned by lia|exact (WM _)]. destruct H as [H|[H|[H|(q & I & ->)]]].
     - exact (proj1 (KB _ (or_introl H))).
     - exact (proj1 (KB _ (or_intror H))).
     - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.statics_rngA,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ihdr_rangeA in H. unfold W;cbn [outside];lia.
     - apply SHOUT. exact (proj2 (KB q I)). }
   split.
   - eapply (recovery false (arm_ctxA F FB) 0 RNG d (sd_rng d x) s m m' [(V_A F+168,V_A F+176);(ac_s1 F-16,ac_s1 F)] [] c (set_rng c x) LA LBL er (zt_sys (d_t d)) (zt_errno (d_t d)));
      [exact MO|exact SITE|discriminate| |exact WM| |intros iv []|exact MI|exact ST'|exact SO'|exact SH'|exact SCR'|exact VAT'| | |reflexivity|reflexivity|reflexivity|reflexivity|exact DTE|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact SYS'|exact ERR'|exact SB'|exact LR'].
     + intros a H. apply MU. cbn [app FileArrayMemoryAU.file_win outside] in H. unfold W;cbn [outside];intuition lia.
     + eapply warmA_cons_V;[change (V_A F<=V_A F+168);lia|change (V_A F+176<=V_A F+SAU_V_SIZE);unfold SAU_V_SIZE;lia|apply warmA_cons_stk;[change (ac_lo F+4096<=ac_s1 F-16);lia|change (ac_s1 F<=ac_sp F);lia|apply warmA_nil]].
     + destruct d,c. unfold vm_rel in *;cbn in *;tauto.
     + destruct WF;constructor;cbn;assumption.
   - intros a H HC. split;[apply MU;rewrite wa_unsigned by lia|exact (WM _)].
     destruct HC as [[R NV]|[(b & I & R)|[(b & I & R & NV)|[((iv & I & R) & N)|(p & [R|(b & I & R)] & _ & ->)]]]].
     + change (ac_sp F<=a<2^47) in R. unfold ARM_STACK_A in ROOM. unfold W;cbn [outside];unfold SAU_V_SIZE in VB;intuition lia.
     + eapply OUT;[apply in_or_app;left;exact I|exact R].
     + pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ (FKA _ I)) as (IB & _ & FBT & _). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in IB.
       assert (VD:~(V_A F<=a<V_A F+SAU_V_SIZE)) by (intro U;apply NV;right;exact U). unfold W;cbn [outside];unfold SAU_V_SIZE in VD;intuition lia.
     + pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv I) as IB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in IB. unfold W;cbn [outside];assert (~(buf<=a<buf+n)) by (intro R2;apply N;left;lia);intuition lia.
     + apply SHOUT. change (ac_sp F<=p<2^47) in R. unfold ARM_STACK_A in ROOM;unfold HIGHMEM_LO in *;lia.
     + apply SHOUT. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ (FKA _ I));lia.
 Qed.
End Fill.
