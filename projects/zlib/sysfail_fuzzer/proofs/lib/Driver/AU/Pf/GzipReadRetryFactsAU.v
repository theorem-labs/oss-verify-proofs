(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzErrorRun GzErrorS GzRunS GzRunFacts ZHooksS GzReadRunPf GzReadFacts
  GzReadM GzStateBlkA LibBlkMapKeepA SysState GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzCallAU GzCallInstSAU GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcReadTraceAU GzipGetcInvokeAU FwPf6U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (bmapA (DState.d_blocks d) lib).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Section Facts.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Definition fresh (d dx:DState.dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) := forall x e,ZHooksD.blk_lookup x (DState.d_blocks dx)=Some e ->
  ZHooksD.blk_lookup x (DState.d_blocks d)=Some e \/ DState.d_alloc_n d<=Z.of_N x.
Lemma outcome_budget R g d m lib p s ms Q err msg :
  handle m d lib p g -> gz_mode g=GZ_READ -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  0<=DState.d_alloc_n d -> DState.d_alloc_n d+1<2^31 -> NoDup (map fst (DState.d_blocks d)) ->
  (forall txt,msg=Some txt -> (length txt<=40)%nat) ->
  impl R (GzOpenSAU.gz_error_zA resv g err msg d) s Q ms ->
  impl R (GzOpenSAU.gz_error_zA resv g err msg d) s
    (fun r sx Rx mx=>Q r sx Rx mx /\ fresh d (snd r) /\ DState.d_sched32 (snd r)=DState.d_sched32 d /\ DState.d_cfg (snd r)=DState.d_cfg d /\
       DState.d_alloc_n d<=DState.d_alloc_n (snd r)<=DState.d_alloc_n d+1 /\ exists b,fst r=gz_error_m g err msg b) ms.
Proof.
  intros hand mode wf low fit unique short native.
  set (act:=fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzErrorS.gz_error_h hk g err msg).
  pose proof (GzReadM.gz_rhinv_path g (proj1 ((proj1 (proj2 (proj1 hand))) mode))) as path.
  destruct (GzErrorRun.gz_error_runL ZHooksD.G0 g err msg (gz_blks g) (GzipGetcInvokeAU.msgok m d lib p g hand)
    (Permutation_refl _) ltac:(intros txt eq b;eapply GzReadRunPf.req_ok_msg;[exact path|exact (short txt eq)]) (ZHooksS.gs0 d) wf)
    as (val & gh & es & run & log & schedule & config & counted & ticks & bound & ok & peak & wf' & owned & witness).
  rewrite app_nil_r in log. fold act in run.
  set (lift:=ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 act).
  eapply ImplAKit.implMDA_mono.
  - apply (GzipGetcReadTraceAU.observe R lift d s ms (fun r sx Rx mx=>Q r sx Rx mx /\ fresh d (snd r)) (fun a dx=>a=val /\
        DState.d_sched32 dx=DState.d_sched32 d /\ DState.d_cfg dx=DState.d_cfg d /\
        DState.d_alloc_n dx=ZHooksS.gs_tick gh /\ DslZlibS.zt_sys (DState.d_t dx)=ZHooksS.gs_sys gh /\
        DslZlibS.zt_errno (DState.d_t dx)=ZHooksS.gs_errno gh)).
    + exact (GzLiftSeqP.gzl_lift_leaves (amallocD resv) afreeD _ ZHooksD.G0 act d val gh run).
    + eapply (GzipGetcReadTraceAU.observe R lift d s ms Q (fun a dx=>fresh d dx));[|exact native].
      eapply (GzLiftSeqP.gzl_fresh (amallocD resv) afreeD _ ZHooksD.G0 act d val gh (gz_blks g));try eassumption.
      * now rewrite log,rev_involutive.
      * rewrite log,rev_involutive;lia.
  - intros [h dx] sx Rx mx [[done fresh'] (same & sch & cfg & counter & _)]. cbn [fst snd] in *. subst h.
    assert (total:ZHooksS.gs_tick gh=DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)).
    { rewrite ticks. unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq;cbn [ZHooksS.gs0 ZHooksS.gs_tick];lia. }
    split;[exact done|]. split;[exact fresh'|]. split;[exact sch|]. split;[exact cfg|].
    split;[rewrite counter,total;lia|exact witness].
Qed.

Lemma outcome R g d m lib p s ms Q err msg :
  handle m d lib p g -> gz_mode g=GZ_READ -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  0<=DState.d_alloc_n d -> DState.d_alloc_n d+1<2^31 -> NoDup (map fst (DState.d_blocks d)) ->
  (forall txt,msg=Some txt -> (length txt<=40)%nat) ->
  impl R (GzOpenSAU.gz_error_zA resv g err msg d) s Q ms ->
  impl R (GzOpenSAU.gz_error_zA resv g err msg d) s
    (fun r sx Rx mx=>Q r sx Rx mx /\ fresh d (snd r) /\ exists b,fst r=gz_error_m g err msg b) ms.
Proof.
  intros hand mode wf low fit unique short native.
  eapply ImplAKit.implMDA_mono;[exact (outcome_budget R g d m lib p s ms Q err msg hand mode wf low fit unique short native)|].
  intros r sx Rx mx (out & new & _ & _ & _ & model). exact (conj out (conj new model)).
Qed.

Lemma map L R s m d dx lb lib lib' fk g h :
  AMalloc_iface.AHEAP AI L R (psa_m s) (GzCallAU.gz_blocksA lb lib' fk) m ->
  lbl_relA (DState.d_blocks d) lib -> lbl_relA (DState.d_blocks dx) lib' ->
  GzCallAU.gz_ids_okA (DState.d_blocks d) (DState.d_alloc_n d) ->
  GzStateBlkA.gz_in_heapA (table d lib) g lib -> GzStateBlkA.gz_in_heapA (table dx lib') h lib' ->
  GzCallAU.gz_lkeepA d dx lib lib' -> fresh d dx -> GzReadSAUW2.blk_mkeepA g h (table d lib) (table dx lib').
Proof.
  intros heap relation relation' [ids _] [_ [members _]] [_ [members' _]] keep fresh' b old new.
  destruct (members b old) as (k & mapped & member). destruct (members' b new) as (k' & mapped' & member').
  pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ relation mapped) as before.
  pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ relation' mapped') as after.
  destruct (fresh' _ _ after) as [same|high].
  2:{ apply GzLiftSeqP.gzl_lookup_in in before. rewrite Forall_forall in ids. specialize (ids _ before);cbn [fst] in ids;lia. }
  assert (lk:ZHooksD.blk_lookup b (DState.d_blocks dx)=ZHooksD.blk_lookup b (DState.d_blocks d)) by congruence.
  rewrite mapped. eapply FwPf6U.gzf6_bmap_keepA;first [apply C.gzc_aheap_id_eqA|exact heap|exact relation|exact relation'|
    exact mapped|exact lk|eapply keep;[exact before|rewrite lk;exact before|exact mapped]|eexists;exact mapped'].
Qed.
End Facts.
