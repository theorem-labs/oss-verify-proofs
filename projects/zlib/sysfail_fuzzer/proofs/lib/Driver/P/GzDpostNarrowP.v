(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzRclientLaws.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzDpostNarrow.
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.

  Hypothesis GZ_RPRES_NONCLIENT : GzRclientLaws.GZ_RPRES_NONCLIENT rpresS rclientS.
  Hypothesis GZ_RCLIENT_HEAP : GzRclientLaws.GZ_RCLIENT_HEAP RHEAP rclientS.

   
  Lemma dpost_narrow : forall (sp tp : word) (LB LBL : list block) (X1 X2 : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (B : Z),
    GzCallP.gz_dpost psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
      (fun a => X1 a \/ X2 a) lo m st' d' m' LBL' B ->
    (forall a, X2 a -> X1 a \/ (~ rclientS (LB ++ LBL) (bv_unsigned sp) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a)) ->
    GzCallP.gz_dpost psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X1 lo m st' d' m'
      LBL' B.
  Proof using GZ_RPRES_NONCLIENT.
    intros sp tp LB LBL X1 X2 lo m st' d' m' LBL' B (MI & ST & AUX & RH & LR & RP & SC & ER & SCH & DROP) HX.
    split; [exact MI|]. split; [exact ST|]. split; [exact AUX|]. split; [exact RH|]. split; [exact LR|]. split.
    { apply (GZ_RPRES_NONCLIENT (LB ++ LBL) (bv_unsigned sp) _ _ m m' RP).
      intros a [[H1|H2]|HS]; [left; left; exact H1| | left; right; exact HS].
      destruct (HX a H2) as [H1|[HN _]]; [left; left; exact H1| right; exact HN]. }
    split; [exact SC|]. split; [exact ER|]. split; [exact SCH|].
    intros k Hk. destruct (DROP k Hk) as [HI|HA]; [left; exact HI| right].
    intros a Ha. destruct (HA a Ha) as [H1|H2]; [exact H1|].
    destruct (HX a H2) as [H1|[_ HN]]; [exact H1|].
    exfalso. apply HN. exists k. split; [apply in_or_app; right; exact Hk| exact Ha].
  Qed.

   
  Lemma cpost_narrow : forall (sp tp : word) (LB LBL : list block) (X1 X2 : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z),
    GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
      (fun a => X1 a \/ X2 a) lo m st' d' m' LBL' fc' B ->
    (forall a, X2 a -> X1 a \/ (~ rclientS (LB ++ LBL) (bv_unsigned sp) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a)) ->
    GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X1 lo m st' d'
      m' LBL' fc' B.
  Proof using GZ_RPRES_NONCLIENT.
    intros sp tp LB LBL X1 X2 lo m st' d' m' LBL' fc' B (DP & XP) HX.
    exact (conj (dpost_narrow sp tp LB LBL X1 X2 lo m st' d' m' LBL' B DP HX) XP).
  Qed.

  

  Lemma narrow_fresh : forall (st1 : PState) (LB0 LB1 : list block) (m1 : mem) (sp a : Z),
    RHEAP st1 LB1 m1 -> GzCallP.gz_in_blks LB1 a -> a < sp -> ~ GzCallP.gz_in_blks LB0 a ->
    ~ rclientS LB0 sp a /\ ~ GzCallP.gz_in_blks LB0 a.
  Proof using GZ_RCLIENT_HEAP.
    intros st1 LB0 LB1 m1 sp a RH IN LT NI. split; [| exact NI].
    intro RC. destruct (GZ_RCLIENT_HEAP st1 LB0 LB1 m1 sp a RH IN RC) as [GE|IB]; [lia| exact (NI IB)].
  Qed.
End GzDpostNarrow.
