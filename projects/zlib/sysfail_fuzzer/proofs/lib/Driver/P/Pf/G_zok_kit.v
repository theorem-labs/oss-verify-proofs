(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzBmapLawsP GzRpresFreshP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_fresh_drop.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma err_null_blks : forall (g : gzst) (alloc : option N) (b : N),
  In b (gz_blks (gz_error_m g Z_OK None alloc)) -> In b (gz_blks g).
Proof.
  intros g alloc b H. unfold gz_error_m in H.
  pose proof (GzErrorRun.blks_errmsg Z_OK GzNoMsg g) as P1.
  pose proof (GzErrorRun.gz_blks_msg g) as P2.
  apply (Permutation_in _ P1) in H. cbn [GzErrorRun.msgblk app] in H.
  apply (Permutation_in _ (Permutation_sym P2)). apply in_or_app. right. exact H.
Qed.

 
Lemma bkeep_trans : forall (d d1 d2 : DS) (LBL LBL1 : list block) (X1 X2 X : Z -> Prop),
  GzCallP.gz_bkeep d d1 LBL X1 -> GzCallP.gz_bkeep d1 d2 LBL1 X2 ->
  (forall k, In k LBL -> In k LBL1 \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X1 a)) ->
  (forall a, X1 a -> X a) -> (forall a, X2 a -> X a) -> GzCallP.gz_bkeep d d2 LBL X.
Proof.
  intros d d1 d2 LBL LBL1 X1 X2 X BK1 BK2 LK X1X X2X x e L0.
  destruct (BK1 x e L0) as [L1 | F1].
  - destruct (BK2 x e L1) as [L2 | F2]; [left; exact L2 |].
    right. intros k Hk Ek a Ha. destruct (LK k Hk) as [I | A].
    + exact (X2X a (F2 k I Ek a Ha)).
    + exact (X1X a (A a Ha)).
  - right. intros k Hk Ek a Ha. exact (X1X a (F1 k Hk Ek a Ha)).
Qed.

Section ZokKit.
  Context {rc : runConstT}.
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable rclientS : list block -> Z -> Z -> Prop.
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  #[local] Abbreviation dpost := (GzCallP.gz_dpost psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  Hypothesis HST : GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP.
  Hypothesis L2 : GzCallP.GZ_RHEAP_BELOW RHEAP.
  Hypothesis RPX : GzCallP.GZ_RPRES_X psegsS rpresS.
  Hypothesis AHS : GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS.
  Hypothesis L5 : GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis HAX : GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis WEAK : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis RRS : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis RCF : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
  Hypothesis DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.

   
  Lemma dpost_stores : forall (sp tp : word) (LB LBL0 LBL : list block) (X0 X1 Y : Z -> Prop) (lo B : Z) (m0 : mem)
      (st : PState) (d : DS) (m m' : mem),
    tp = Z_to_bv 64 RATPS -> ATOP <= bv_unsigned sp -> bv_unsigned sp <= B ->
    dpost sp tp LB LBL0 X0 lo m0 st d m LBL B ->
    (forall x : word, ~ (Y (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL) (bv_unsigned x)) -> m' x = m x) ->
    Frame.wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned sp) ->
    dpost sp tp LB LBL (fun a => X1 a \/ Y a) lo m st d m' LBL B.
  Proof using HST L2 RPX AHS L5 HAX.
    intros sp tp LB LBL0 LBL X0 X1 Y lo B m0 st d m m' TP ATK SPB DP MU WM MI' STK'.
    destruct DP as (_ & _ & RX & RH & LR & _ & SC & EC & SR & _).
    assert (NB : forall a, GzCallP.gz_in_blks (LB ++ LBL) a -> a < ATOP).
    { intros a (k & Hk & Ha). pose proof (L2 _ _ _ _ RH Hk). lia. }
    assert (AP : forall a, GzCallP.gz_in_blks (LB ++ LBL) a -> ~ GzCallP.gz_xsys SYS_B sched_fp tp a).
    { intros a Ha. rewrite TP. exact (HAX _ _ _ a RH Ha). }
    assert (MU' : forall x : word, ~ GzCallP.gz_in_blks (LB ++ LBL) (bv_unsigned x) -> m' x = m x).
    { intros x Hx. apply MU. intros [_ H]. exact (Hx H). }
    assert (MAG : DrvAgree.magree psegsS (fun a => ~ GzCallP.gz_in_blks (LB ++ LBL) a) m m').
    { intros a Ha P. split; [| apply WM]. apply MU'. rewrite wa_unsigned by lia. exact P. }
    split; [exact MI' |].
    split; [exact STK' |].
    split.
    { apply (AHS st (LB ++ LBL) m m' B RX RH WM). intros x [[Hx Hnb] | Hx].
      - apply MU'. exact Hnb.
      - apply MU'. intros H. pose proof (NB _ H). lia. }
    split.
    { apply (HST st (LB ++ LBL) m m' RH WM). intros x Hx Hnb. apply MU'. exact Hnb. }
    split; [exact LR |].
    split.
    { apply (RPX (LB ++ LBL) (bv_unsigned sp) (bv_unsigned sp) _ m m' ATK); [| exact WM |].
      - intros k Hk. exact (proj2 (proj2 (L2 _ _ _ _ RH Hk))).
      - intros x _ H2. apply MU. intros [Hy _]. apply H2. left. right. exact Hy. }
    split.
    { apply (SysCellsP.sys_cells_magree psegsS SYS_B _ m m' _ MAG); [| exact SC].
      intros a Ha HB. apply (AP a HB). unfold GzCallP.gz_xsys. left. exact Ha. }
    split.
    { apply (DrvAgree.rw_cells_magree psegsS _ m m' _ _ MAG EC).
      intros a Ha HB. cbn [cells_size csize] in Ha. apply (AP a HB). unfold GzCallP.gz_xsys. right. left. lia. }
    split.
    { apply (L5 m m' d SR WM). intros x Hx. apply MU'. intros HB.
      apply (AP _ HB). unfold GzCallP.gz_xsys. right. right. exact Hx. }
    intros k Hk. left. exact Hk.
  Qed.

  

  Lemma dpost_trans_fresh : forall (sp tp : word) (LB LBL LBL1 LBL2 : list block) (X0 X2 : Z -> Prop) (lo B : Z)
      (m m1 m2 : mem) (st1 st2 : PState) (d1 d2 : DS),
    ATOP <= bv_unsigned sp ->
    dpost sp tp LB LBL X0 lo m st1 d1 m1 LBL1 B ->
    dpost sp tp LB LBL1 (fun a => X0 a \/ X2 a) lo m1 st2 d2 m2 LBL2 B ->
    (forall a, X2 a -> GzCallP.gz_in_blks (LB ++ LBL1) a) ->
    (forall a, X2 a -> X0 a \/ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    dpost sp tp LB LBL X0 lo m st2 d2 m2 LBL2 B.
  Proof using L2 TRANS WEAK LIST RRS RCF DISJ NODUP.
    intros sp tp LB LBL LBL1 LBL2 X0 X2 lo B m m1 m2 st1 st2 d1 d2 ATK DP1 DP2 XB FR.
    destruct DP1 as (_ & _ & _ & RH1 & _ & RP1 & _ & _ & _ & LK1).
    destruct DP2 as (MI2 & STK2 & RX2 & RH2 & LR2 & RP2 & SC2 & EC2 & SR2 & LK2).
    assert (RPd : rpresS (LB ++ LBL) (bv_unsigned sp) (fun a => X0 a \/ GzCallP.gz_xsys SYS_B sched_fp tp a) m1 m2).
    { apply (G_fresh_drop.rpres_drop_fresh RHEAP rpresS rclientS LIST RRS RCF L2 DISJ NODUP st1 (LB ++ LBL) (LB ++ LBL1)
               (bv_unsigned sp) (fun a => X0 a \/ GzCallP.gz_xsys SYS_B sched_fp tp a) X2 m1 m2 m1 ATK RH1).
      - intros k Hk. apply in_app_or in Hk. destruct Hk as [Hk | Hk].
        + left. apply in_or_app. left. exact Hk.
        + destruct (LK1 k Hk) as [I | A].
          * left. apply in_or_app. right. exact I.
          * right. intros a Ha. left. exact (A a Ha).
      - intros a Ya. destruct (FR a Ya) as [Xa | Na]; [left; left; exact Xa |].
        right. destruct (XB a Ya) as (k & Ik & Rk). exists k. split; [exact Ik |].
        split; [| exact Rk]. intros Iko. apply Na. exists k. split; [exact Iko | exact Rk].
      - eapply WEAK; [exact RP2 | lia | intros b Hb; exact Hb |].
        intros a [[Xa | Ya] | Sa]; [left; left; exact Xa | right; exact Ya | left; right; exact Sa]. }
    split; [exact MI2 |]. split; [exact STK2 |]. split; [exact RX2 |]. split; [exact RH2 |]. split; [exact LR2 |].
    split; [exact (TRANS _ _ _ m m1 m2 RP1 RPd) |].
    split; [exact SC2 |]. split; [exact EC2 |]. split; [exact SR2 |].
    intros k Hk. destruct (LK1 k Hk) as [I | A]; [| right; exact A].
    destruct (LK2 k I) as [I2 | A2]; [left; exact I2 |].
    right. intros a Ha. destruct (A2 a Ha) as [Xa | Ya]; [exact Xa |].
    destruct (FR a Ya) as [Xa | Na]; [exact Xa |].
    exfalso. apply Na. exists k. split; [apply in_or_app; right; exact Hk | exact Ha].
  Qed.

  Lemma cpost_trans_fresh : forall (sp tp : word) (LB LBL LBL1 LBL2 : list block) (X0 X2 : Z -> Prop) (lo B : Z)
      (m m1 m2 : mem) (st1 st2 : PState) (d1 d2 : DS) (fc1 fc2 : bv 32),
    ATOP <= bv_unsigned sp ->
    cpost sp tp LB LBL X0 lo m st1 d1 m1 LBL1 fc1 B ->
    cpost sp tp LB LBL1 (fun a => X0 a \/ X2 a) lo m1 st2 d2 m2 LBL2 fc2 B ->
    (forall a, X2 a -> GzCallP.gz_in_blks (LB ++ LBL1) a) ->
    (forall a, X2 a -> X0 a \/ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    cpost sp tp LB LBL X0 lo m st2 d2 m2 LBL2 fc2 B.
  Proof using L2 TRANS WEAK LIST RRS RCF DISJ NODUP.
    intros sp tp LB LBL LBL1 LBL2 X0 X2 lo B m m1 m2 st1 st2 d1 d2 fc1 fc2 ATK (DP1 & _) (DP2 & XP2 & ND2 & ID2) XB FR.
    split; [| exact (conj XP2 (conj ND2 ID2))].
    exact (dpost_trans_fresh sp tp LB LBL LBL1 LBL2 X0 X2 lo B m m1 m2 st1 st2 d1 d2 ATK DP1 DP2 XB FR).
  Qed.
End ZokKit.
