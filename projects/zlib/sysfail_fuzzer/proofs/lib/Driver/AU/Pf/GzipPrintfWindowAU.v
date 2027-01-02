(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_defs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRefileMachSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzFpKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftTblF.
Import ListNotations.
Local Open Scope Z_scope.
Module Table := LibBlkMapA.



Theorem kept (d d' : ds44) slot g g' p lib lib' :
  Table.lbl_relA (d_blocks d) lib -> List.NoDup (map (fun k : blk44 => fst (fst k)) lib) ->
  GzCallAU.gz_ids_okA (d_blocks d) (d_alloc_n d) -> GzCallAU.gz_lkeepA d d' lib lib' ->
  ZliftSRefileA.gz_refile_facts d d' slot g g' 16 -> GzStateS.gz_self g' = GzStateS.gz_self g ->
  GzStateBlkA.blk_isA (Table.bmapA (d_blocks d') lib') (GzStateS.gz_self g') p 248 ->
  GzCallAU.gz_bkeepA d d' lib (GzStateBlkA.gzfpA (Table.bmapA (d_blocks d) lib) p g) /\
  (forall k, In k lib -> In k lib' \/ (forall a, Table.ab3_addr k <= a < Table.ab3_addr k+Table.ab3_size k ->
    GzStateBlkA.gzfpA (Table.bmapA (d_blocks d) lib) p g a)).
Proof.
  intros ledger unique [age ids] lkeep (freed & new & owned & layout & _ & _ & _ & fresh) self (bself & live & _).
  assert (old : forall x e, ZHooksD.blk_lookup x (d_blocks d) = Some e -> Z.of_N x < d_alloc_n d).
  { intros x e looked. rewrite Forall_forall in age. exact (age _ (ZliftTblF.blk_lookup_In _ _ _ looked)). }
  assert (change : forall x e, ZHooksD.blk_lookup x (d_blocks d) = Some e ->
    ZHooksD.blk_lookup x (d_blocks d') = Some e \/ (In x (GzStateS.gz_blks g) /\ x <> GzStateS.gz_self g)).
  { intros x e looked. pose proof (old x e looked) as before.
    assert (prior : ~ In x (map fst new)) by (intros h; pose proof (fresh x h); lia).
    destruct (in_dec N.eq_dec x freed) as [removed|retained].
    - right. split; [exact (owned x removed)|]. intros same.
      assert (mapped : In (GzStateS.gz_self g') (map fst (d_blocks d'))) by exact (GzFpKeepSAU.bmapA_key _ _ _ _ live).
      rewrite self, <-same, layout, map_app in mapped. apply in_app_or in mapped as [innew|kept]; [exact (prior innew)|].
      exact (GzRefileMachSAU.brems_goneA freed (d_blocks d) x ids kept removed).
    - left. rewrite layout, ZliftSRefileA.rf_lookup_app_notin by exact prior.
      rewrite GzRefileMachSAU.lookup_bremsA by exact retained. exact looked. }
  split.
  - intros x e looked. destruct (change _ _ looked) as [yes|[owned_x nonself]]; [now left|right].
    destruct (LibBlkMapKeepA.lookup_bmapA _ _ _ _ ledger looked) as (k0 & mapped & ptr & _).
    intros k listed pointer a range. assert (same : k = k0).
    { eapply (LibBlkMapKeepA.NoDup_map_eq_inA _ (fun k : blk44 => fst (fst k)) lib); [exact unique|exact listed| |congruence].
      exact (Table.bmapA_In _ _ _ _ mapped). }
    subst k0. right. exists x,k. auto.
  - intros k listed. destruct (GzFpKeepSAU.bmapA_named _ _ _ ledger ids listed) as (x & mapped).
    pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ ledger mapped) as looked.
    destruct (change _ _ looked) as [retained|[owned_x nonself]].
    + left. exact (lkeep _ _ _ looked retained mapped).
    + right. intros a range. right. exists x,k. auto.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzPostFoldAU GzCallInstFkSAU GzRclientInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A44_write_pre.

Section Fold.
  Context {rc : runConstT}.
  Local Notation AI := (@AInstanceFSAU.AI_SA rc).
  Local Notation fp d lib p g := (GzStateBlkA.gzfpA (Table.bmapA (d_blocks d) lib) p g).
  Theorem fold resv D ticks L R st d LB lib FK m ra sp tp fc lo B p g slot st' d' lib' m' fc' R' g' :
    ATOP <= bv_unsigned sp -> SAU_A44_write_pre.write_prekit44 AI resv D ticks L R m st d LB lib FK ra sp tp fc lo B ->
    write_postkit44 AI D sp tp L R LB lib FK (fun a => fp d lib p g a \/ fp d' lib' p g' a) lo m st' d' m' lib' fc' B R' ->
    GzCallAU.gz_lkeepA d d' lib lib' -> ZliftSRefileA.gz_refile_facts d d' slot g g' 16 ->
    GzStateS.gz_self g' = GzStateS.gz_self g ->
    (forall id, In id (GzStateS.gz_blks g') -> In id (GzStateS.gz_blks g) \/ d_alloc_n d <= Z.of_N id) ->
    GzStateBlkA.blk_isA (Table.bmapA (d_blocks d') lib') (GzStateS.gz_self g') p 248 ->
    write_postkit44 AI D sp tp L R LB lib FK (fp d lib p g) lo m st' d' m' lib' fc' B R'.
  Proof.
    intros atop pre post lkeep refile self fresh block.
    pose proof pre as [(heap & ledger & nodup & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ids & _)].
    pose proof post as [(_ & _ & _ & _ & heap' & ledger' & _) (_ & nodup' & _)].
    pose proof (GzCallInstFkSAU.gzc_aheap_ptr_nodupA AI L R (psa_m st) LB lib FK m heap) as unique.
    rewrite map_app in unique.
    destruct (kept _ _ _ _ _ _ _ _ ledger (NoDup_app_remove_l _ _ unique) ids lkeep refile self block) as (bkeep & listed).
    eapply GzPostFoldAU.gz_call_post_foldA with (Y:=fp d' lib' p g') (aclientS:=GzCallInstSAU.gzc_aclientA AI);
      [apply GzRclientInstSAU.gzc_apres_nonclientA|apply GzCallInstSAU.gzc_aclient_heapA|exact post|].
    eapply (GzPostFoldAU.gz_win_premiseA (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_aclientA AI)
      (GzFpKeepSAU.fpk_a_of _ (GzCallInstSAU.gzc_aheap_blk_eqA AI) (GzCallInstFkSAU.gzc_aheap_ptr_nodupA AI))
      (GzRclientInstSAU.gzc_aclient_freshA AI) (GzCallInstFkSAU.gzc_aheap_fk_apartA AI) (GzCallInstSAU.gzc_aheap_below_lawA AI)
      L L R R' _ _ d d' LB lib lib' FK m m' p g g' (fp d lib p g) (fp d lib p g) (bv_unsigned sp)
      heap heap' ledger nodup ledger' nodup' listed bkeep ids self fresh (fun _ h => h) (fun _ h => h) atop).
  Qed.
End Fold.
