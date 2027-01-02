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
Definition writes (l h : Z) := [(l,h);(tab,fin);(RERRNO_A,RERRNO_A+4)].
Local Ltac const := vm_compute; first [reflexivity|discriminate].
Local Lemma image_numbers : 0<=tab /\ fin<=AddrAS.img_hi /\ 0<=RERRNO_A /\ RERRNO_A+4<=AddrAS.img_hi /\ AddrAS.img_hi<=SHB.
Proof. repeat split;const. Qed.
Local Lemma shadow_numbers a : 0<=a<2^47 -> SHB<=shadow_of a<HIGHMEM_LO.
Proof. intros H. exact (ASpKitSA.shadow_band a H). Qed.
Local Ltac fixed :=
  match goal with |- disjoint_from (writes ?l ?h) ?a ?k =>
    assert (C1:a+k<=SHB) by const;
    assert (C2:a+k<=tab \/ fin<=a) by first [left;const|right;const];
    assert (C3:a+k<=RERRNO_A \/ RERRNO_A+4<=a) by first [left;const|right;const];
    unfold writes;cbn [disjoint_from]; unfold HIGHMEM_LO,SHB in *;intuition lia
  end.
Section Syscall.
  Context {rc : runConstT}.
  Lemma restore F FB RNG (d : DS) (s : PStateA) m m' c (sv : list word) k st en :
    actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> ABase.ablk FB (FB+1024) ->
    length sv=13%nat -> fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
    0<=k -> ac_lo F+4096<=ac_s1 F-k ->
    munch (writes (ac_s1 F-k) (ac_s1 F)) m m' -> wmono psegsAS m m' ->
    mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_s1 F) ->
    TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent m' st -> rw_cells psegsAS m' RERRNO_A [C4 (wz en)] ->
    -2^31<=en<2^31 ->
    let d' := sd_t d (zt_set_errno (zt_set_sys (d_t d) st) en) in
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d' s m' c /\ (exists lo mid,dframeA F FB lo mid sv m') /\ dfkA FB m'
    /\ presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m'.
  Proof.
    cbv zeta. intros OK ESP BK LEN FP MC REAL FAKE K LO MU WM MI STK SYS ERR ER.
    pose proof (actx_site_pushA F FB OK BK) as SITE.
    pose proof SITE as (AL & LOW & ROOM & SP & TOP & _ & _ & _ & _ & FKA & _ & _ & _ & RV & VI & _).
    pose proof (proj1 (A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & _ & SCR & HEAP & LR & _ & SO & _ & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & SH & _ & _ & _ & _ & _ & _ & _ & SB & _).
    pose proof (@ATOP_lo rc) as ALW. pose proof (@ATOP_hi rc) as AHI.
    change (ATOP+4096<=ac_lo F) in LOW. change (ac_lo F+ARM_STACK_A<=ac_sp F) in ROOM.
    change (ac_sp F<=ac_ab F) in SP. change (ac_ab F<=2^47) in TOP.
    set (l:=ac_s1 F-k) in *. set (h:=ac_s1 F) in *. fold h in l.
    pose proof image_numbers as (TN & FT & EN & ET & IT).
    assert (BASE : HIGHMEM_LO <= ac_sp F-ARM_STACK_A) by (unfold HIGHMEM_LO;lia).
    assert (GEO : HIGHMEM_LO<=l /\ l<=h /\ h<ac_sp F /\ h<=2^47 /\ ATOP<l /\ AddrAS.img_hi<l)
      by (unfold l,h,SA_DS_FRAME,HIGHMEM_LO in *;lia).
    assert (BOUT : forall a n, ABase.ablk a (a+n) -> disjoint_from (writes l h) a n).
    { intros a n AB. pose proof (ABase.ablk_lin _ _ AB) as (H1 & H2 & H3 & H4).
      unfold ABase.AIMG_HI in H1. unfold writes;cbn [disjoint_from]. intuition lia. }
    assert (BLA : forall b, In b (ac_lb (arm_ctxA F FB) ++ LA ++ LBL) -> ABase.ablk (ab3_addr b) (ab3_addr b+ab3_size b)).
    { intros b I. exact (proj1 (blkA_range AI _ _ _ (arm_ctxA F FB) LA LBL m b HEAP I)). }
    assert (OUT : forall a n x, disjoint_from (writes l h) a n -> a<=x<a+n -> outside (writes l h) x).
    { intros a n x H X. unfold writes in *. cbn [disjoint_from outside] in *. intuition lia. }
    assert (IMOUT : forall a, a<AddrAS.img_hi -> ~(tab<=a<fin) -> ~(RERRNO_A<=a<RERRNO_A+4) -> outside (writes l h) a).
    { intros a A T E. unfold writes. cbn [outside]. intuition lia. }
    assert (SHOUT : forall a, 0<=a<2^47 -> outside (writes l h) (shadow_of a)).
    { intros a A. pose proof (shadow_numbers a A). unfold writes. cbn [outside]. intuition lia. }
    assert (PR : presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m').
    { intros a Ha HC. split; [apply MU;rewrite wa_unsigned by lia|exact (WM _)].
      destruct HC as [[R _]|[(b & I & R)|[(b & I & R & _)|[((iv & I & R) & N)|(p & [R|(b & I & R)] & _ & ->)]]]].
      - change (ac_sp F<=a<2^47) in R. unfold writes. cbn [outside]. intuition lia.
      - eapply OUT;[apply BOUT;apply BLA;apply in_or_app;left;exact I|exact R].
      - eapply OUT; [apply BOUT;exact (FKA _ I)|exact R].
      - apply IMOUT; [pose proof (AMalloc_iface.AI_aci_img AI iv I);unfold ABase.AIMG_HI in *;lia| |].
        + intros RT. apply N;left. unfold A_DSLC_LO,A_DSLC_HI,TrampSysStmt.PLAN_TAB,TrampSysStmt.SYS_END in *;lia.
        + intro RE. apply N;right;right;right;exact RE.
      - apply SHOUT. change (ac_sp F<=p<2^47) in R. unfold HIGHMEM_LO in GEO;lia.
      - apply SHOUT. pose proof (ABase.ablk_lin _ _ (FKA _ I));lia. }
    assert (LBK : forall b, In b LA -> disjoint_from (writes l h) (ab3_addr b) (ab3_size b)).
    { intros b I. apply BOUT,BLA. apply in_or_app;right;apply in_or_app;left;exact I. }
    assert (SCR' : scratch_okA m' d LA).
    { eapply scratch_okA_munchD; [exact SCR|reflexivity|exact MU|fixed|fixed|fixed|fixed|exact LBK]. }
    assert (SO' : stdout_file m' (psa_so s)) by (eapply stdout_file_munchA;[exact SO|exact MU|fixed|fixed]).
    assert (SB' : sbufs_cellsA m') by (eapply sbufs_cellsA_munch;[exact SB|exact MU|fixed|fixed|fixed|fixed]).
    assert (WAM : win_amem (writes l h)).
    { unfold writes; repeat constructor; cbn [fst snd]; unfold amem_rng,HIGHMEM_LO,SHB in *;lia. }
    assert (SH' : stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. eapply shz0_munch_band;[exact SH|exact MU|exact WAM| | |];unfold ARM_STACK_A,HIGHMEM_LO in *;lia. }
    assert (VB := SA_A54_cl.v_below_s1_54 F OK ESP).
    pose proof (ArmFrameKitSA.arm_site_ofSA F FB OK BK) as (SITE' & _).
    pose proof (SA_A28_proof.v_belowA _ SITE') as VB0.
    assert (V' : VAT psegsAS m' (V_A (arm_ctxA F FB)) c).
    { eapply rw_cells_munchD; [exact V|exact MU|]. rewrite vcells_size.
      change (V_A (arm_ctxA F FB)+SA_V_SIZE<=ac_lo F) in VB0.
      change (AddrAS.img_hi<=V_A (arm_ctxA F FB)) in VI. unfold writes;cbn [disjoint_from]. change VSIZE with SA_V_SIZE. split;[left;lia|]. split;[right;lia|]. split;[right;lia|exact I]. }
    assert (ST' : stk psegsAS m' (ac_lo F) (ac_sp F)).
    { eapply stk_merge;[exact STK| |lia]. eapply stk_transport_disjoint;[|exact MU|exact WM|].
      - exact (proj2 (stk_split psegsAS m (ac_lo F) h (ac_sp F) ST ltac:(lia))).
      - unfold writes;cbn [disjoint_from];intuition lia. }
    set (d':=sd_t d (zt_set_errno (zt_set_sys (d_t d) st) en)).
    assert (LR' : librep m' d' (pws c) LA LBL).
    { eapply (SystemOperationsA.syscall_state m m' d d' (pws c) LA LBL st en);
        [exact LR|reflexivity|reflexivity|reflexivity|reflexivity| |exact ER].
      assert (B : forall a, ((exists b, In b LBL /\ ab3_addr b<=a<ab3_addr b+ab3_size b) \/
                        (exists b, In b (lib_arenaA LA) /\ ab3_addr b<=a<ab3_addr b+ab3_size b)) ->
                        outside (writes l h) a /\ outside (writes l h) (shadow_of a)).
      { intros a H. assert (I : exists b, In b (ac_lb (arm_ctxA F FB)++LA++LBL) /\ ab3_addr b<=a<ab3_addr b+ab3_size b).
        { destruct H as [(b & I & R)|(b & I & R)];exists b;split;try exact R;apply in_or_app;right;apply in_or_app;[right;exact I|left;apply In_lib_arenaA;exact I]. }
        destruct I as (b & I & R). pose proof (BLA b I) as AB. split;[eapply OUT;[apply BOUT;exact AB|exact R]|apply SHOUT;pose proof (ABase.ablk_lin _ _ AB);lia]. }
      intros a Ha H. split;[apply MU;rewrite wa_unsigned by lia|exact (WM _)].
      destruct H as [H|[H|[S|(p & PH & ->)]]];[exact (proj1 (B _ (or_introl H)))|exact (proj1 (B _ (or_intror H)))| |exact (proj2 (B p PH))].
      pose proof (SA_A28_probe.sysw_apart_statics28A a S) as (T & E). apply IMOUT;[|exact T|exact E].
      unfold LibRepA.statics_rngA,LibRepA.ihdr_rangeA in S;lia. }
    split.
    - eapply (SystemOperationsA.syscall_memory false (arm_ctxA F FB) 0 RNG d d' s m m' [(l,h)] [] c c LA LBL errv st en);
        [exact MO|exact SITE|discriminate|exact MU|exact WM| | |exact MI|exact ST'|exact SO'|exact SH'|exact SCR'|exact V'
        |apply SA_A28_proof.vm_rel_sd_t28A;exact REL|apply SA_A28_proof.vm_wf_sd_t28A;exact WF|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact SYS|exact ERR|exact SB'|exact LR'].
      + apply warmA_cons_stk;[exact LO|change (h<=ac_sp F);lia|apply warmA_nil].
      + intros iv I;contradiction.
    - destruct REAL as (ll & mid & DF). split.
      + exists ll,mid. eapply ArmFrameKitSA.dframeA_keepSA;[exact LEN|exact DF|exact MU|exact WM|].
        unfold writes;cbn [disjoint_from]. change (ac_s1 F) with h. intuition lia.
      + split;[exact (SA_A54_cl.dfk_client54 librep hp AI F FB RNG d s m m' c OK BK MC FAKE PR)|exact PR].
  Qed.
End Syscall.
