(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzStateBlkA LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA GzStateA GzCallInstSA GzRepsCA GzCallA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require PendingFrameA LibRepA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipOpenInsertA GzipOpenSlotA GzipOpenWordsA GzipOpenCallerA
  GzipOpenEffectsA GzipRestoreA GzipDescriptorSurviveA.
Import ListNotations.
Local Open Scope Z_scope.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module Full := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.
Module LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.
Module StateLaws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.
Module Pending := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.PendingFrameA.
Module C := GzCallInstSA.
#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Definition branch (r:option GzStateS.gzst) d ps LA LBL m n p := match r with
  | None => p=0 /\ Full.librepFullA m d ps LA LBL
  | Some g => 0<p<2^64 /\ exists nb, GzipOpenInsertA.view g n p nb m d ps LA LBL
  end.
Section Transfer.
Context {rc:runConstT}.
#[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
#[local] Abbreviation post := (@GzOpenSA.cpostA rc (H.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
 C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Lemma transfer L R Rx D sp lb LA lbl lblx fk lo B m mx s sx ps fc n p (d dx:DS) r ticks :
  H.AHEAP AI L R (psa_m s) (GzCallA.gz_blocksA (lb++LA) lbl fk) m -> Full.librepFullA m d ps LA lbl ->
  List.NoDup (map fst (DState.d_blocks d)) -> Forall (fun x=>Z.of_N (fst x)<DState.d_alloc_n d) (DState.d_blocks d) ->
  post D sp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP) L R (lb++LA) lbl fk (fun _=>False) lo m sx dx mx lblx fc B Rx ->
  GzCallA.gz_lkeepA d dx lbl lblx -> GzipOpenEffectsA.result d dx r ticks n s sx ->
  (match r with None=>p=0|Some g=>GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA mx (LibBlkMapA.bmapA (DState.d_blocks dx) lblx) p g /\
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks dx) lblx) g lblx end) ->
  branch r dx ps LA lblx mx n p.
Proof.
  intros heap lib unique age after listed ((nb & tab & sameh & perm & ndnb & fresh & shape) & model & output & clock & errno & mode) object.
  pose proof (StateLaws.LR_ZTINV_lawA_ok _ _ _ _ _ _ _ _ _ _ _ _ lib) as zt.
  pose proof (GzipRestoreA.target_exit _ _ model zt errno) as ztx.
  pose proof (StateLaws.LR_BLKS_lawA_ok _ _ _ _ _ _ _ _ _ _ _ _ lib) as [_ rel].
  pose proof after as [(_ & _ & _ & _ & heap' & rel' & _) (_ & nd & _)].
  pose proof (GzipDescriptorSurviveA.ptrs _ _ _ _ _ _ _ heap') as ptrs.
  destruct (ZliftSRefileA.refile_lbl d dx [] nb lbl lblx tab rel rel' unique nd ptrs listed) as (NL & labels & nrel).
  change (lblx=NL++lbl) in labels;subst lblx. destruct lib as [HA lib].
  pose proof (GzipOpenCallerA.frame L R Rx D sp lb LA lbl (NL++lbl) fk lo B m mx s sx d dx ps HA fc heap after
    ltac:(intros k member;apply in_or_app;now right) lib model ztx) as old.
  assert (disjoint : forall b x, In b (map fst nb) -> In x (DState.d_blocks d) -> fst x<>b).
  { intros b x atb atx eq. pose proof (fresh b atb) as new. rewrite Forall_forall in age. specialize (age x atx).
    cbv beta in age;rewrite eq in age;lia. }
  destruct r as [g|].
  - destruct shape as [(self & id & path & gm & fd & start & eq) ok]. destruct object as [rep owned].
    assert (full : GzipOpenInsertA.slot g n p mx (LR.bmapA (DState.d_blocks dx) (NL++lbl)) HA LA).
    { rewrite eq in rep,owned,ok |-*. eapply GzipOpenSlotA.slot;eassumption. }
    pose proof (proj1 (proj2 full)) as pos. split;[exact pos|]. exists nb. exists NL,lbl,(DState.d_blocks d),HA.
    split;[reflexivity|]. split;[exact nrel|]. split;[exact tab|]. split;[exact old|]. split;[exact perm|]. split;[exact disjoint|].
    assert (prefix : GzipOpenInsertA.slot g n p mx (LR.bmapA nb NL) HA LA).
    { eapply GzipOpenInsertA.remap;[exact full|]. intros b member. rewrite tab;symmetry;apply Pending.bmapA_app_inA;
        [exact nrel|eapply Permutation_in;[symmetry;exact perm|exact member]]. }
    split;[exact prefix|]. split;[|exact mode]. destruct prefix as (_ & _ & ((physical & _) & _)).
    destruct physical as (pa & ma & ia & oa & nx & stz & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & (k & lookup & ptr & cap) & _).
    change (ab3_addr k=p) in ptr. rewrite <-ptr. eapply (GzipOpenWordsA.distinct L Rx (psa_m sx) mx lb LA NL lbl fk
      (DState.sd_blocks dx (DState.d_blocks d)) ps HA k heap' old). apply LibBlkMapA.bmapA_In in lookup;exact lookup.
  - split;[exact object|]. change (Permutation (map fst nb) []) in perm. apply Permutation_sym,Permutation_nil in perm.
    destruct nb as [|b nb];[|discriminate]. apply LibBlkMapA.lbl_relA_nil_inv in nrel as ->. cbn [app] in tab |-*. exists HA.
    replace dx with (DState.sd_blocks dx (DState.d_blocks d)) by (destruct dx;cbn in tab;rewrite <-tab;reflexivity);exact old.
Qed.
End Transfer.
