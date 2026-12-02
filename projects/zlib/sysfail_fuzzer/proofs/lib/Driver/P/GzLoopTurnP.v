(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP GzDpostSeqP GzBmapLawsP GzRclientLaws GzGrantLaws.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLoopAccP GzLoopNewP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzLoopTurn.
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
  #[local] Abbreviation acc := (GzLoopAccP.acc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS).
  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_NONCLIENT : GzRclientLaws.GZ_RPRES_NONCLIENT rpresS rclientS.
  Hypothesis GZ_RCLIENT_HEAP : GzRclientLaws.GZ_RCLIENT_HEAP RHEAP rclientS.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis GZ_RHEAP_DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis UNKEPT : GzGrantLaws.GZ_GRANT_UNKEPT RHEAP lbl_relS bmapS.
  Hypothesis NAMED : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.

  Lemma acc_turn : forall (sp tp : word) (LB LBL : list block) (lo B p : Z) (W : Z -> Prop) (m0 : mem) (d : DS)
      (g : gzst) (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst) (Xc : Z -> Prop)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (g2 : gzst) (kept : list N),
    acc sp tp LB LBL lo B p W m0 d g st1 d1 m1 LBL1 fc1 g1 ->
    GzStateP.gz_in_heap (Lof d LBL) g (LB ++ LBL) ->
    GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d) ->
    cpost sp tp LB LBL1 Xc lo m1 st2 d2 m2 LBL2 fc2 B ->
    (forall a, Xc a -> GzStateP.gzfp (Lof d1 LBL1) p g1 a \/ W a) ->
    (forall a, W a -> ~ GzStateP.gzfp (Lof d2 LBL2) p g2 a) ->
    GzCallP.gz_lkeep bmapS d1 d2 LBL1 LBL2 ->
    GzStateP.gz_in_heap (Lof d2 LBL2) g2 (LB ++ LBL2) ->
    (forall b0, In b0 (gz_blks g1) -> In b0 (gz_blks g2) -> Lof d2 LBL2 b0 = Lof d1 LBL1 b0) ->
    (forall a, GzStateP.gzfp (Lof d1 LBL1) p g1 a -> GzCallP.gz_in_blks (LB ++ LBL1) a /\ a < bv_unsigned sp) ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e \/ DState.d_alloc_n d1 <= Z.of_N x) ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e \/ In x (gz_blks g1)) ->
    Permutation (gz_blks g2) kept ->
    (forall b, In b kept -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b) ->
    gz_self g2 = gz_self g1 ->
    DState.d_sched32 d2 = DState.d_sched32 d1 -> DState.d_cfg d2 = DState.d_cfg d1 ->
    DState.d_alloc_n d1 <= DState.d_alloc_n d2 ->
    acc sp tp LB LBL lo B p W m0 d g st2 d2 m2 LBL2 fc2 g2.
  Proof using BKEEP GZ_RCLIENT_HEAP GZ_RHEAP_DISJ GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RPRES_TRANS GZ_RPRES_WEAKEN LOOKUP
              NAMED NODUP UNKEPT.
    intros sp tp LB LBL lo B p W m0 d g st1 d1 m1 LBL1 fc1 g1 Xc st2 d2 m2 LBL2 fc2 g2 kept
      ACC HEAP0 IDS0 CP2 HXc NOW LK2 HEAP2 MK2 FPB FR DR PK GR SELF S2 C2 A2.
    pose proof ACC as (CP1 & LK1 & MK1 & FP1 & R0 & S1 & C1 & A1).
    destruct CP1 as (DP1 & XP1 & ND1 & IDS1).
    destruct DP1 as (_ & _ & _ & RH1 & R1 & _).
    pose proof CP2 as (DP2 & XP2 & ND2 & IDS2).
    destruct DP2 as (_ & _ & _ & RH2 & R2 & _ & _ & _ & _ & DROP2).
     
    assert (OLD0 : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> Z.of_N x < DState.d_alloc_n d1).
    { intros x e Lx. pose proof (GzLiftSeqP.gzl_lookup_in x _ e Lx) as Ix.
      pose proof (proj1 (Forall_forall _ _) (proj1 IDS0) (x, e) Ix) as Hx. cbn [fst] in Hx. clear - Hx A1. lia. }
    assert (OLD1 : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e -> Z.of_N x < DState.d_alloc_n d1).
    { intros x e Lx. pose proof (GzLiftSeqP.gzl_lookup_in x _ e Lx) as Ix.
      pose proof (proj1 (Forall_forall _ _) (proj1 IDS1) (x, e) Ix) as Hx. cbn [fst] in Hx. exact Hx. }
     
    assert (FRESH : forall b, In b (gz_blks g2) -> ~ In b (gz_blks g1) -> DState.d_alloc_n d1 <= Z.of_N b).
    { intros b Ib Nb. destruct (GR b (Permutation_in b PK Ib)) as [I1|GE]; [exact (False_ind _ (Nb I1))| exact GE]. }
     
    assert (ISELF2 : In (gz_self g2) (gz_blks g2)) by (unfold gz_blks; left; reflexivity).
    assert (DROPPED : forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
              ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e \/ (In x (gz_blks g1) /\ x <> gz_self g1)).
    { intros x e Lx. destruct (DR x e Lx) as [KP|Ix]; [left; exact KP|].
      destruct (N.eq_dec x (gz_self g1)) as [EX|NX]; [| right; exact (conj Ix NX)].
      left. subst x. rewrite <- SELF in Lx |- *.
      destruct (proj1 (proj2 HEAP2) _ ISELF2) as (k2 & Lk2 & _).
      pose proof (LOOKUP _ _ _ _ R2 Lk2) as E2.
      destruct (FR _ _ E2) as [E1|GE].
      - rewrite Lx in E1. rewrite E1. exact E2.
      - exfalso. pose proof (OLD1 _ _ Lx) as LT. clear - GE LT. lia. }
    apply (GzLoopAccP.acc_step psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS bmapS
             GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP
             sp tp LB LBL lo B p W m0 d g st1 d1 m1 LBL1 fc1 g1 Xc st2 d2 m2 LBL2 fc2 g2 ACC CP2 HXc LK2).
    - intros x e L0x L2x. destruct (FR x e L2x) as [L1x|GE]; [exact L1x|].
      exfalso. pose proof (OLD0 x e L0x) as LT. clear - GE LT. lia.
    - exact MK2.
    - intros b0 I0 I2. destruct (GR b0 (Permutation_in b0 PK I2)) as [I1|GE]; [exact I1|].
      exfalso. destruct (proj1 (proj2 HEAP0) b0 I0) as (k0 & Lk0 & _).
      pose proof (OLD0 _ _ (LOOKUP _ _ _ _ R0 Lk0)) as LT. clear - GE LT. lia.
    - apply (GzLoopAccP.acc_fpm RHEAP bmapS NODUP GZ_RHEAP_DISJ LB LBL1 LBL2 p W Xc d1 d2 g1 g2 st2 m2 RH2 SELF MK2
               (proj1 (proj2 HEAP2)) DROP2 HXc NOW).
      exact (GzLoopNewP.acc_new RHEAP lbl_relS bmapS UNKEPT NAMED LOOKUP st2 LB LBL1 LBL2 m2 d1 d2 g1 g2 RH2 R1 R2
               ND1 ND2 IDS1 FRESH DROPPED).
    - exact FPB.
    - exact NOW.
    - exact S2.
    - exact C2.
    - exact A2.
  Qed.
End GzLoopTurn.
