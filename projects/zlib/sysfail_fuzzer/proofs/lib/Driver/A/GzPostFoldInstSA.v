(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzPostFoldA GzFpKeepSA GzMemsetLawA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_uwhookA.
Import ListNotations.
Open Scope Z_scope.

 
Local Lemma gzc_nodup_app_bothA {T : Type} (l1 l2 : list T) (x : T) :
  List.NoDup (l1 ++ l2) -> List.In x l1 -> List.In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; simpl; intros ND I1 I2; [exact I1|].
  apply List.NoDup_cons_iff in ND. destruct ND as [NI ND].
  destruct I1 as [E|I1].
  - subst y. apply NI. apply List.in_or_app. right. exact I2.
  - exact (IH ND I1 I2).
Qed.

Section GzPostFoldInstSA.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.

  Lemma gzc_aheap_fk_apartA : GzPostFoldA.GZA_AHEAP_FK_APART (GzCallInstSA.gzc_AHEAPA AI).
  Proof.
    intros L RNG s LB LBL FK m k a H Hk Ha HIN.
    unfold ABase.in_block in HIN. destruct HIN as (b & Hb & Hba).
    pose proof (AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ H) as ND.
    unfold GzCallA.gz_blocksA in ND.
    assert (I1 : List.In (GzCallA.to_ablockS k) (List.map GzCallA.to_ablockS (LB ++ LBL)))
      by (apply List.in_map; exact Hk).
    assert (NE : GzCallA.to_ablockS k <> b).
    { intros E. subst b. exact (gzc_nodup_app_bothA _ _ _ ND I1 Hb). }
    assert (I1' : List.In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK)).
    { unfold GzCallA.gz_blocksA. apply List.in_or_app. left. exact I1. }
    assert (I2 : List.In b (GzCallA.gz_blocksA LB LBL FK)).
    { unfold GzCallA.gz_blocksA. apply List.in_or_app. right. exact Hb. }
    pose proof (AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ H I1' I2 NE) as D.
    unfold GzCallA.to_ablockS in D. cbn [ABase.ab_addr ABase.ab_size] in D.
    unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Ha.
    destruct D as [D|D]; lia.
  Qed.

  Lemma gzc_aheap_blk_shA : GzCallA.GZA_AHEAP_BLK_SH GzCallInstSA.gzc_psegsA (GzCallInstSA.gzc_AHEAPA AI).
  Proof.
    intros L RNG s LBs m k P n H Hk H1 H2 H3.
    unfold GzCallA.to_ablockS in Hk. unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in H1, H2.
    exact (A_uwhookA.shz_blkU AI L RNG s LBs m _ _ _ P n H Hk H1 H2 H3).
  Qed.

  Lemma gzc_aheap_ptr_nodupA : GzFpKeepSA.GZA_AHEAP_PTR_NODUP (GzCallInstSA.gzc_AHEAPA AI).
  Proof.
    intros L RNG s LB LBL FK m H.
    pose proof (AMalloc_iface.AI_hb_ids AI _ _ _ _ _ H) as ND.
    unfold GzCallA.gz_blocksA, ABase.hb_ids in ND.
    rewrite List.flat_map_app in ND.
    apply List.NoDup_app_remove_r in ND.
    assert (E : forall l, ABase.hb_ids (List.map GzCallA.to_ablockS l) = List.map (fun k => fst (fst k)) l).
    { induction l as [|x l IH]; [reflexivity|].
      unfold ABase.hb_ids in *. unfold GzCallA.to_ablockS at 1. simpl. f_equal. exact IH. }
    rewrite <- E. unfold ABase.hb_ids. exact ND.
  Qed.
End GzPostFoldInstSA.

Lemma gzc_rt_memset_instA : GzMemsetLawA.GZA_RT_MEMSET GzCallInstSA.gzc_rt_cellsA.
Proof.
  first [ exact GzMemsetLawA.gzc_rt_memset_lawA
        | (intros m H; exact (GzMemsetLawA.gzc_rt_memset_lawA m (proj1 H))) ].
Qed.
