(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP GzDpostSeqP GzBmapLawsP GzLkeepSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRclientLaws GzDpostNarrowP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma in_blks_dec : forall (LB : list block) (a : Z), GzCallP.gz_in_blks LB a \/ ~ GzCallP.gz_in_blks LB a.
Proof.
  induction LB as [|k LB IH]; intros a.
  - right. intros (k & [] & _).
  - destruct (IH a) as [(k' & Ik' & Hk')|N].
    + left. exists k'. split; [right; exact Ik'| exact Hk'].
    + destruct (Z_le_dec (blk_addr k) a) as [L1|L1]; [destruct (Z_lt_dec a (blk_addr k + blk_size k)) as [L2|L2]|].
      * left. exists k. split; [left; reflexivity| split; assumption].
      * right. intros (k' & [E|Ik'] & Hk'); [subst k'; lia| apply N; exists k'; split; assumption].
      * right. intros (k' & [E|Ik'] & Hk'); [subst k'; lia| apply N; exists k'; split; assumption].
Qed.

 
Lemma nodup_map_eq_or_neq : forall {A B : Type} (f : A -> B) (l : list A) (x y : A),
  List.NoDup (map f l) -> In x l -> In y l -> x = y \/ f x <> f y.
Proof.
  intros A B f l. induction l as [|z l IH]; intros x y ND Ix Iy; [destruct Ix|].
  cbn [map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND].
  destruct Ix as [Ex|Ix]; destruct Iy as [Ey|Iy].
  - left. rewrite <- Ex, <- Ey. reflexivity.
  - right. subst z. intro E. apply NI. rewrite E. apply in_map. exact Iy.
  - right. subst z. intro E. apply NI. rewrite <- E. apply in_map. exact Ix.
  - exact (IH x y ND Ix Iy).
Qed.

Section GzLoopAcc.
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.

  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_NONCLIENT : GzRclientLaws.GZ_RPRES_NONCLIENT rpresS rclientS.
  Hypothesis GZ_RCLIENT_HEAP : GzRclientLaws.GZ_RCLIENT_HEAP RHEAP rclientS.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.

  

  Definition acc (sp tp : word) (LB LBL : list block) (lo B p : Z) (W : Z -> Prop) (m0 : mem) (d : DS) (g : gzst)
      (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst) : Prop :=
    cpost sp tp LB LBL (fun a => GzStateP.gzfp (Lof d LBL) p g a \/ W a) lo m0 st1 d1 m1 LBL1 fc1 B
    /\ GzCallP.gz_lkeep bmapS d d1 LBL LBL1
    /\ (forall b0, In b0 (gz_blks g) -> In b0 (gz_blks g1) -> Lof d1 LBL1 b0 = Lof d LBL b0)
    /\ (forall a, GzStateP.gzfp (Lof d1 LBL1) p g1 a ->
                  GzStateP.gzfp (Lof d LBL) p g a \/ ~ GzCallP.gz_in_blks (LB ++ LBL) a)
    /\ lbl_relS (DState.d_blocks d) LBL
    /\ DState.d_sched32 d1 = DState.d_sched32 d /\ DState.d_cfg d1 = DState.d_cfg d
    /\ DState.d_alloc_n d <= DState.d_alloc_n d1.

   
  Lemma acc_init : forall (sp tp : word) (LB LBL : list block) (lo B p : Z) (W : Z -> Prop) (m0 : mem) (d : DS)
      (g : gzst) (st : PState) (fc : bv 32),
    cpost sp tp LB LBL (fun a => GzStateP.gzfp (Lof d LBL) p g a \/ W a) lo m0 st d m0 LBL fc B ->
    lbl_relS (DState.d_blocks d) LBL ->
    acc sp tp LB LBL lo B p W m0 d g st d m0 LBL fc g.
  Proof using BMAP_IN.
    intros sp tp LB LBL lo B p W m0 d g st fc CP R0.
    split; [exact CP|]. split; [intros x e k _ _ HK; exact (BMAP_IN _ _ _ _ HK)|].
    split; [intros b0 _ _; reflexivity|]. split; [intros a Ha; left; exact Ha|].
    split; [exact R0|]. split; [reflexivity|]. split; [reflexivity| lia].
  Qed.

   
  Lemma acc_step : forall (sp tp : word) (LB LBL : list block) (lo B p : Z) (W : Z -> Prop) (m0 : mem) (d : DS)
      (g : gzst) (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst) (Xc : Z -> Prop)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (g2 : gzst),
    acc sp tp LB LBL lo B p W m0 d g st1 d1 m1 LBL1 fc1 g1 ->
    cpost sp tp LB LBL1 Xc lo m1 st2 d2 m2 LBL2 fc2 B ->
    (forall a, Xc a -> GzStateP.gzfp (Lof d1 LBL1) p g1 a \/ W a) ->
    GzCallP.gz_lkeep bmapS d1 d2 LBL1 LBL2 ->
     
    (forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e -> ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e) ->
     
    (forall b0, In b0 (gz_blks g1) -> In b0 (gz_blks g2) -> Lof d2 LBL2 b0 = Lof d1 LBL1 b0) ->
     
    (forall b0, In b0 (gz_blks g) -> In b0 (gz_blks g2) -> In b0 (gz_blks g1)) ->
     
    (forall a, GzStateP.gzfp (Lof d2 LBL2) p g2 a ->
               GzStateP.gzfp (Lof d1 LBL1) p g1 a \/ ~ GzCallP.gz_in_blks (LB ++ LBL1) a) ->
     
    (forall a, GzStateP.gzfp (Lof d1 LBL1) p g1 a -> GzCallP.gz_in_blks (LB ++ LBL1) a /\ a < bv_unsigned sp) ->
     
    (forall a, W a -> ~ GzStateP.gzfp (Lof d2 LBL2) p g2 a) ->
    DState.d_sched32 d2 = DState.d_sched32 d1 -> DState.d_cfg d2 = DState.d_cfg d1 ->
    DState.d_alloc_n d1 <= DState.d_alloc_n d2 ->
    acc sp tp LB LBL lo B p W m0 d g st2 d2 m2 LBL2 fc2 g2.
  Proof using BKEEP GZ_RCLIENT_HEAP GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RPRES_TRANS GZ_RPRES_WEAKEN NODUP.
    intros sp tp LB LBL lo B p W m0 d g st1 d1 m1 LBL1 fc1 g1 Xc st2 d2 m2 LBL2 fc2 g2
      (CP1 & LK1 & MK1 & FP1 & R0 & S1 & C1 & A1) CP2 HXc LK2 MIDL MK2 MIDB FPM FPB NOW S2 C2 A2.
    destruct CP1 as (DP1 & XP1). destruct CP2 as (DP2 & XP2).
    pose proof DP1 as DP1'.
    destruct DP1' as (_ & _ & _ & RH1 & R1 & _ & _ & _ & _ & DROP1).
    pose proof (GzDpostSeqP.gz_dpost_trans psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST sp tp LB LBL LBL1 LBL2 _ Xc lo B m0 m1 m2 st1 st2 d1 d2
                  DP1 DP2 DROP1) as DT.
    assert (HX : forall a, Xc a -> (GzStateP.gzfp (Lof d LBL) p g a \/ W a)
                 \/ (~ rclientS (LB ++ LBL) (bv_unsigned sp) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a)).
    { intros a Ha. destruct (HXc a Ha) as [F1|HW]; [| left; right; exact HW].
      destruct (FP1 a F1) as [F0|NI]; [left; left; exact F0| right].
      destruct (FPB a F1) as [IB LT].
      exact (GzDpostNarrowP.narrow_fresh RHEAP rclientS GZ_RCLIENT_HEAP st1 (LB ++ LBL) (LB ++ LBL1) m1 (bv_unsigned sp) a
               RH1 IB LT NI). }
    pose proof (GzDpostNarrowP.dpost_narrow psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
                  GZ_RPRES_NONCLIENT sp tp LB LBL _ Xc lo m0 st2 d2 m2 LBL2 B DT HX) as DN.
    split; [exact (conj DN XP2)|].
    split.
    { exact (GzLkeepSeqP.gz_lkeep_trans RHEAP lbl_relS bmapS BKEEP NODUP d d1 d2 LB LBL LBL1 LBL2 st1 m1 R0 R1 RH1 LK1 LK2
               MIDL). }
    split.
    { intros b0 I0 I2. pose proof (MIDB b0 I0 I2) as I1. rewrite (MK2 b0 I1 I2). exact (MK1 b0 I0 I1). }
    split.
    { intros a F2. destruct (FPM a F2) as [F1|NI1]; [exact (FP1 a F1)|].
      destruct (in_blks_dec (LB ++ LBL) a) as [(k & Ik & Hk)|NI]; [| right; exact NI].
      apply in_app_or in Ik. destruct Ik as [Ik|Ik].
      - exfalso. apply NI1. exists k. split; [apply in_or_app; left; exact Ik| exact Hk].
      - destruct (DROP1 k Ik) as [I1|HA].
        + exfalso. apply NI1. exists k. split; [apply in_or_app; right; exact I1| exact Hk].
        + destruct (HA a Hk) as [F0|HW]; [left; exact F0|].
           
          exfalso. exact (NOW a HW F2). }
    split; [exact R0|]. split; [rewrite S2; exact S1|]. split; [rewrite C2; exact C1| lia].
  Qed.

  Hypothesis GZ_RHEAP_DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.

  

  Lemma acc_fpm : forall (LB LBL1 LBL2 : list block) (p : Z) (W Xc : Z -> Prop) (d1 d2 : DS) (g1 g2 : gzst)
      (st2 : PState) (m2 : mem),
    RHEAP st2 (LB ++ LBL2) m2 ->
    gz_self g2 = gz_self g1 ->
    (forall b0, In b0 (gz_blks g1) -> In b0 (gz_blks g2) -> Lof d2 LBL2 b0 = Lof d1 LBL1 b0) ->
    (forall b, In b (gz_blks g2) -> exists k, Lof d2 LBL2 b = Some k /\ In k (LB ++ LBL2)) ->
    (forall k, In k LBL1 -> In k LBL2 \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> Xc a)) ->
    (forall a, Xc a -> GzStateP.gzfp (Lof d1 LBL1) p g1 a \/ W a) ->
    (forall a, W a -> ~ GzStateP.gzfp (Lof d2 LBL2) p g2 a) ->
    (forall b k, In b (gz_blks g2) -> ~ In b (gz_blks g1) -> Lof d2 LBL2 b = Some k -> In k (LB ++ LBL1) ->
       exists x, In x (gz_blks g1) /\ x <> gz_self g1 /\ Lof d1 LBL1 x = Some k) ->
    forall a, GzStateP.gzfp (Lof d2 LBL2) p g2 a ->
              GzStateP.gzfp (Lof d1 LBL1) p g1 a \/ ~ GzCallP.gz_in_blks (LB ++ LBL1) a.
  Proof using GZ_RHEAP_DISJ NODUP.
    intros LB LBL1 LBL2 p W Xc d1 d2 g1 g2 st2 m2 RH2 SELF MK2 HP2 DROP HXc NOW NEW a F2.
    pose proof F2 as F2'.
    destruct F2' as [HS|(b & k' & Ib & Ns & Lb & Hk')]; [left; left; exact HS|].
    destruct (in_dec N.eq_dec b (gz_blks g1)) as [I1|N1].
    { left. right. exists b, k'. split; [exact I1|]. split; [rewrite <- SELF; exact Ns|].
      split; [rewrite <- (MK2 b I1 Ib); exact Lb| exact Hk']. }
    destruct (in_blks_dec (LB ++ LBL1) a) as [(k & Ik & Hk)|NI]; [| right; exact NI].
    left.
    assert (OLD : In k' (LB ++ LBL1) -> GzStateP.gzfp (Lof d1 LBL1) p g1 a).
    { intros Ik'. destruct (NEW b k' Ib N1 Lb Ik') as (x & Ix & Nx & Lx).
      right. exists x, k'. split; [exact Ix|]. split; [exact Nx|]. split; [exact Lx| exact Hk']. }
    destruct (HP2 b Ib) as (k2 & Lk2 & Ik2). rewrite Lb in Lk2. injection Lk2 as <-.
    assert (CASE : In k (LB ++ LBL2) -> GzStateP.gzfp (Lof d1 LBL1) p g1 a).
    { intros Ik2'.
      destruct (nodup_map_eq_or_neq blk_id (LB ++ LBL2) k k' (NODUP st2 (LB ++ LBL2) m2 RH2) Ik2' Ik2) as [E|NE].
      - subst k'. exact (OLD Ik).
      - exfalso. destruct (GZ_RHEAP_DISJ st2 (LB ++ LBL2) m2 k k' RH2 Ik2' Ik2 NE) as [D|D]; lia. }
    apply in_app_or in Ik. destruct Ik as [Ik|Ik]; [apply CASE; apply in_or_app; left; exact Ik|].
    destruct (DROP k Ik) as [I2|HA]; [apply CASE; apply in_or_app; right; exact I2|].
    destruct (HXc a (HA a Hk)) as [F1|HW]; [exact F1| exfalso; exact (NOW a HW F2)].
  Qed.
End GzLoopAcc.
