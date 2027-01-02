(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzRclientLawsAU GzFpKeepSAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
Definition GZA_AHEAP_FK_APART (AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop) : Prop :=
  forall (L : alayout) (RNG : footprint) (s : astateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem) (k : ablk3)
         (a : Z),
    AHEAPS L RNG s (GzCallAU.gz_blocksA LB LBL FK) m -> In k (LB ++ LBL) ->
    LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block FK a.

Section GzPostFoldAU.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.

  #[local] Abbreviation cpostA :=
    (@GzCallAU.gz_call_postA rc psegsS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).

   
  Lemma gz_call_post_foldA :
    GzRclientLawsAU.GZA_APRES_NONCLIENT apresS aclientS -> GzCallAU.GZA_ACLIENT_HEAP aclientS ->
    forall (D : Z) (sp tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3) (FK : list ablock)
           (X Y : Z -> Prop) (lo : Z) (m : mem) (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3)
           (fc' : bv 32) (B : Z) (RNG' : footprint),
      cpostA D sp tp L RNG LB LBL FK (fun a => X a \/ Y a) lo m st' d' m' LBL' fc' B RNG' ->
      (forall a, Y a -> X a \/ ~ aclientS (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp) a) ->
      cpostA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'.
  Proof.
    intros A_NONCL A_CH D sp tp L RNG LB LBL FK X Y lo m st' d' m' LBL' fc' B RNG' Hpost HY.
    destruct Hpost as ((FPK & MI & STK & RX & AH & LR & AP & SC & EC & SR & KP & RT & GL & SZ & SW) & XP & ND & IDS).
    split; [| exact (conj XP (conj ND IDS))].
    refine (conj FPK (conj MI (conj STK (conj RX (conj AH (conj LR (conj _ (conj SC (conj EC (conj SR
             (conj _ (conj RT (conj GL (conj SZ SW)))))))))))))).
    - eapply A_NONCL; [exact AP |]. intros a [[HX | HYa] | HXS].
      + left. left. exact HX.
      + destruct (HY a HYa) as [HX | HN]; [left; left; exact HX | right; exact HN].
      + left. right. exact HXS.
    - intros k Hk. destruct (KP k Hk) as [I | W]; [left; exact I | right].
      intros a Ha. destruct (W a Ha) as [HX | HYa]; [exact HX |].
      destruct (HY a HYa) as [HX | HN]; [exact HX | exfalso; apply HN].
      apply (A_CH (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp) a k); [| exact Ha].
      unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact Hk.
  Qed.

   
  Lemma gz_bkeep_foldA : GzCallAU.GZA_ACLIENT_HEAP aclientS ->
    forall (d d' : DSA) (LB LBL : list ablk3) (FK : list ablock) (X Y : Z -> Prop) (sp : Z),
      GzCallAU.gz_bkeepA d d' LBL (fun a => X a \/ Y a) ->
      (forall a, Y a -> X a \/ ~ aclientS (GzCallAU.gz_blocksA LB LBL FK) sp a) ->
      GzCallAU.gz_bkeepA d d' LBL X.
  Proof.
    intros A_CH d d' LB LBL FK X Y sp BK HY x e Hx.
    destruct (BK x e Hx) as [E | W]; [left; exact E | right].
    intros k Hk He a Ha. destruct (W k Hk He a Ha) as [HX | HYa]; [exact HX |].
    destruct (HY a HYa) as [HX | HN]; [exact HX | exfalso; apply HN].
    apply (A_CH (GzCallAU.gz_blocksA LB LBL FK) sp a k); [| exact Ha].
    unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact Hk.
  Qed.

  

  Lemma gz_win_premiseA :
    GzFpKeepSAU.FPK_A AHEAPS -> GzRclientLawsAU.GZA_ACLIENT_FRESH AHEAPS aclientS -> GZA_AHEAP_FK_APART AHEAPS ->
    @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS ->
    forall (L0 L : alayout) (RNG0 RNG1 : footprint) (s0 s1 : astateA) (d d1 : DSA) (LB LBL LBL1 : list ablk3)
           (FK : list ablock) (m0 m1 : mem) (p : Z) (g g1 : gzst) (X1 X : Z -> Prop) (sp : Z),
      AHEAPS L0 RNG0 s0 (GzCallAU.gz_blocksA LB LBL FK) m0 ->
      AHEAPS L RNG1 s1 (GzCallAU.gz_blocksA LB LBL1 FK) m1 ->
      LibBlkMapA.lbl_relA (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
      LibBlkMapA.lbl_relA (DState.d_blocks d1) LBL1 -> List.NoDup (map fst (DState.d_blocks d1)) ->
      (forall k, In k LBL -> In k LBL1
         \/ (forall a, LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> X1 a)) ->
      GzCallAU.gz_bkeepA d d1 LBL X1 -> GzCallAU.gz_ids_okA (DState.d_blocks d) (DState.d_alloc_n d) ->
      gz_self g1 = gz_self g ->
      (forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
      (forall a, GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g a -> X a) ->
      (forall a, X1 a -> X a) -> ATOP <= sp ->
      forall a, GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d1) LBL1) p g1 a ->
        X a \/ ~ aclientS (GzCallAU.gz_blocksA LB LBL FK) sp a.
  Proof.
    intros FPK A_FRESH A_FK A_BEL L0 L RNG0 RNG1 s0 s1 d d1 LB LBL LBL1 FK m0 m1 p g g1 X1 X sp HA0 HA R0 N0 R1 N1 LV BK
      IDS SELF NEW HX0 HX1 HSP a Ha.
    destruct (FPK L RNG1 s1 d d1 LB LBL LBL1 FK m1 p g g1 X1 HA R0 N0 R1 N1 LV BK IDS SELF NEW a Ha)
      as [H | [H | H]].
    - left. exact (HX0 a H).
    - left. exact (HX1 a H).
    - destruct Ha as [Hst | (b & k & Hb & Hns & Hk & Hr)].
      + left. apply HX0. left. exact Hst.
      + right.
        assert (Ik : In k LBL1) by exact (LibBlkMapA.bmapA_In _ _ _ _ Hk).
        assert (IkL : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL1 FK)).
        { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact Ik. }
        pose proof (A_BEL _ _ _ _ _ _ HA IkL) as (_ & _ & HT).
        change (LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) in HT.
        apply (A_FRESH L0 L RNG0 RNG1 s0 s1 (GzCallAU.gz_blocksA LB LBL FK) (GzCallAU.gz_blocksA LB LBL1 FK) m0 m1 k sp a
                 HA0 HA IkL Hr).
        * intros (bb & Hbb & Hra). unfold GzCallAU.gz_blocksA in Hbb. apply in_app_or in Hbb.
          destruct Hbb as [Hbb | Hbb].
          -- apply in_map_iff in Hbb. destruct Hbb as (k0 & <- & Hk0).
             apply H. exists k0. split; [exact Hk0 | exact Hra].
          -- apply (A_FK L RNG1 s1 LB LBL1 FK m1 k a HA (in_or_app _ _ _ (or_intror Ik)) Hr).
             exists bb. split; [exact Hbb | exact Hra].
        * lia.
  Qed.
End GzPostFoldAU.
