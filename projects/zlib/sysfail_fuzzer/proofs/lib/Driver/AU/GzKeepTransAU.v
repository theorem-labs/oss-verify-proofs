(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMapA LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftTblF.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
Lemma gz_bkeep_transA : forall (d d1 d2 : DSA) (LBL LBL1 : list ablk3) (X1 X2 X : Z -> Prop),
    GzCallAU.gz_bkeepA d d1 LBL X1 -> GzCallAU.gz_bkeepA d1 d2 LBL1 X2 ->
    (forall k, In k LBL ->
       In k LBL1 \/ (forall a, LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> X1 a)) ->
    (forall a, X1 a -> X a) -> (forall a, X2 a -> X a) ->
    GzCallAU.gz_bkeepA d d2 LBL X.
Proof.
  intros d d1 d2 LBL LBL1 X1 X2 X BK1 BK2 LK I1 I2.
  unfold GzCallAU.gz_bkeepA in *. intros x e Hx.
  destruct (BK1 x e Hx) as [H1 | H1].
  - destruct (BK2 x e H1) as [H2 | H2]; [left; exact H2 |].
    right. intros k Hk He a Ha.
    destruct (LK k Hk) as [Hin | Hout].
    + exact (I2 a (H2 k Hin He a Ha)).
    + exact (I1 a (Hout a Ha)).
  - right. intros k Hk He a Ha. exact (I1 a (H1 k Hk He a Ha)).
Qed.

 
Lemma gz_mid_lookupA : forall (d d1 d2 : DSA) (log : list ZHooksD.zev) (n t0 t1 : Z),
    GzCallAU.gz_ids_okA (DState.d_blocks d) n -> n <= t0 ->
    List.NoDup (map fst (DState.d_blocks d1)) ->
    (forall x e, In (x, e) (DState.d_blocks d2) ->
       In (x, e) (DState.d_blocks d1) \/ exists req, In (ZHooksD.ZA x req) log) ->
    (forall x req, In (ZHooksD.ZA x req) log -> t0 <= Z.of_N x < t1) ->
    forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
      ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e ->
      ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e.
Proof.
  intros d d1 d2 log n t0 t1 IDS LE ND TBL RG x e Hd Hd2.
  destruct (ZliftTblF.zexit_tbl_lookupF (DState.d_blocks d1) (DState.d_blocks d2) log t0 t1 ND TBL RG x e Hd2)
    as [K | K]; [exact K |].
  exfalso.
  pose proof (ZliftTblF.blk_lookup_In x (DState.d_blocks d) e Hd) as Hin.
  destruct IDS as [IDS _]. rewrite Forall_forall in IDS.
  pose proof (IDS (x, e) Hin) as LT. cbn [fst] in LT. lia.
Qed.

Section KeepTransA.
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
   
  Hypothesis IDEQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.

   
  Lemma gz_lkeep_transA : forall (d d1 d2 : DSA) (LBL LBL1 LBL2 LB : list ablk3) (FK : list ablock)
      (L : alayout) (RNG1 : footprint) (s1 : astateA) (m1 : mem),
    GzCallAU.gz_lkeepA d d1 LBL LBL1 -> GzCallAU.gz_lkeepA d1 d2 LBL1 LBL2 ->
    LibBlkMapA.lbl_relA (DState.d_blocks d) LBL -> LibBlkMapA.lbl_relA (DState.d_blocks d1) LBL1 ->
    AHEAPS L RNG1 s1 (GzCallAU.gz_blocksA LB LBL1 FK) m1 ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e) ->
    GzCallAU.gz_lkeepA d d2 LBL LBL2.
  Proof.
    intros d d1 d2 LBL LBL1 LBL2 LB FK L RNG1 s1 m1 LK1 LK2 R R1 HH MID.
    unfold GzCallAU.gz_lkeepA in *. intros x e k Hd Hd2 Hm.
    pose proof (MID x e Hd Hd2) as Hd1.
    pose proof (LK1 x e k Hd Hd1 Hm) as Hin.
    destruct (LibBlkMapKeepA.lookup_bmapA (DState.d_blocks d1) LBL1 x e R1 Hd1) as (k1 & Hm1 & E1 & _).
    pose proof (LibBlkMapKeepA.bmapA_lookup (DState.d_blocks d) LBL x k R Hm) as Hl.
    rewrite Hd in Hl. injection Hl as Ee.
    assert (EF : fst (fst k1) = fst (fst k)) by (rewrite E1, Ee; reflexivity).
    assert (IN1 : In (GzCallAU.to_ablockS k1) (GzCallAU.gz_blocksA LB LBL1 FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right.
      exact (LibBlkMapA.bmapA_In _ _ _ _ Hm1). }
    assert (IN2 : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL1 FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact Hin. }
    pose proof (IDEQ L RNG1 s1 (GzCallAU.gz_blocksA LB LBL1 FK) m1 k1 k HH IN1 IN2 EF) as EK.
    rewrite EK in Hm1.
    exact (LK2 x e k Hd1 Hd2 Hm1).
  Qed.
End KeepTransA.
