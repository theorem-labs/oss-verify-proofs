(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzFpKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
Import ListNotations.
Open Scope Z_scope.

 
Local Lemma gzc_hb_ids_mapA : forall K : list (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids (map GzCallAU.to_ablockS K) = map (fun k => fst (fst k)) K.
Proof. induction K as [|k K IH]; [reflexivity|]. cbn. f_equal. exact IH. Qed.

 
Local Lemma gzc_nodup_app_disjA : forall {T : Type} (X Y : list T) (x : T), List.NoDup (X ++ Y) -> In x X -> In x Y -> False.
Proof.
  intros T X Y x. induction X as [|y X IH]; intros H HX HY; [destruct HX|].
  cbn in H. apply NoDup_cons_iff in H as [NI ND]. destruct HX as [E|HX].
  - subst y. apply NI. apply in_or_app. right. exact HY.
  - exact (IH ND HX HY).
Qed.

 
Local Lemma gzc_nodup_app_lAU : forall (T : Type) (l l' : list T), List.NoDup (l ++ l') -> List.NoDup l.
Proof.
  intros T l l' H. induction l as [|x l IH]; [constructor|].
  cbn in H. apply NoDup_cons_iff in H as [NI ND]. constructor.
  - intro Hx. apply NI. apply in_or_app. left. exact Hx.
  - exact (IH ND).
Qed.

Section GzCallInstFkSAU.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  

  Lemma gzc_fk_disjA :
    forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LBs : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (m : word -> option byte)
      (c F N : Z) (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F N :: LBs) m -> In b LBs ->
      (F + N <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b <= F)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b).
  Proof.
    intros L RNG s LBs m c F N b H Hb. split.
    - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI L RNG s _ m H) as ND.
      apply NoDup_cons_iff in ND as [NI _].
      assert (NE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F N <> b) by (intro E; subst b; exact (NI Hb)).
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI L RNG s _ m _ _ H (or_introl eq_refl) (or_intror Hb) NE).
    - destruct b as [k A n]. destruct k as [p | c'].
      + destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI L RNG s _ m p A n H (or_intror Hb)) as (_ & AR & _).
        exact (proj1 AR).
      + destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI L RNG s _ m H) as (_ & _ & _ & _ & _ & _ & LF1 & LF2).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_zone AI L RNG s _ m H) as [_ ZN].
        destruct (ZN c' A n (or_intror Hb)) as (Z1 & Z2 & _).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_fakez AI L RNG s _ m H) as FZ.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.sclr in FZ. lia.
  Qed.

   
  Lemma gzc_aheap_ptr_nodupA : GzFpKeepSAU.GZA_AHEAP_PTR_NODUP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Proof.
    unfold GzFpKeepSAU.GZA_AHEAP_PTR_NODUP. intros L RNG s LB LBL FK m H.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI L RNG s _ m H) as ND.
    unfold GzCallAU.gz_blocksA in ND. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids in ND. rewrite List.flat_map_app in ND.
    apply gzc_nodup_app_lAU in ND.
    change (List.NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.hb_ids (map GzCallAU.to_ablockS (LB ++ LBL)))) in ND.
    rewrite gzc_hb_ids_mapA in ND. exact ND.
  Qed.

   
  Lemma gzc_aheap_fk_apartA :
    forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB LBL : list (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z))
      (FK : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (m : word -> option byte) (k : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z) (a : Z),
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG s (GzCallAU.gz_blocksA LB LBL FK) m -> In k (LB ++ LBL) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_addr k <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_addr k + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.ab3_size k ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block FK a.
  Proof.
    intros L RNG s LB LBL FK m k a H Hk Ha [b [Hb Hab]].
    assert (H1 : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hk. }
    assert (H2 : In b (GzCallAU.gz_blocksA LB LBL FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. right. exact Hb. }
    assert (NE : GzCallAU.to_ablockS k <> b).
    { intro E. subst b. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI L RNG s _ m H) as ND.
      unfold GzCallAU.gz_blocksA in ND. exact (gzc_nodup_app_disjA _ _ _ ND (in_map _ _ _ Hk) Hb). }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI L RNG s _ m _ _ H H1 H2 NE) as [D|D];
      destruct k as [[p a0] n0]; cbn in D, Ha; lia.
  Qed.
End GzCallInstFkSAU.
