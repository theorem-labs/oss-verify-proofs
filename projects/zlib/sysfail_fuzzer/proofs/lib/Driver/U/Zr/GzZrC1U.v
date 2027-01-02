(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzZrC1U.
  Context {rc : runConstT}.

  Definition ZCPOSTC :=
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU.

  Lemma cpost_trans : forall (sp tp : word) (LB LBL LBL1 LBL2 : list block) (X1 X2 : Z -> Prop) (lo B : Z)
      (m m1 m2 : mem) (st1 st2 : PState) (d1 d2 : DS) (fc1 fc2 : bv 32),
    ZCPOSTC sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    ZCPOSTC sp tp LB LBL1 X2 lo m1 st2 d2 m2 LBL2 fc2 B ->
    ZCPOSTC sp tp LB LBL (fun a => X1 a \/ X2 a) lo m st2 d2 m2 LBL2 fc2 B.
  Proof.
    intros sp tp LB LBL LBL1 LBL2 X1 X2 lo B m m1 m2 st1 st2 d1 d2 fc1 fc2 [D1 _] [D2 [XP2 [ND2 ID2]]].
    split; [| split; [exact XP2| split; [exact ND2| exact ID2]]].
    pose proof D1 as D1'. unfold GzCallP.gz_dpost in D1'.
    destruct D1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LV1).
    exact (GzDpostSeqP.gz_dpost_trans GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
             GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
             GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
             GzCallConcU.gzc_rpres_listU sp tp LB LBL LBL1 LBL2 X1 X2 lo B m m1 m2 st1 st2 d1 d2 D1 D2 LV1).
  Qed.

  Lemma cpost_shrink : forall (sp tp : word) (LB LBL LBL' : list block) (X Y : Z -> Prop) (lo B : Z) (m m' : mem)
      (st' : PState) (d' : DS) (fc' : bv 32),
    ZCPOSTC sp tp LB LBL (fun a => X a \/ Y a) lo m st' d' m' LBL' fc' B ->
    (forall a, Y a -> X a \/ (~ U.RMalloc_iface.rclient_addr (LB ++ LBL) (bv_unsigned sp) a
                            /\ ~ GzCallP.gz_in_blks LBL a)) ->
    ZCPOSTC sp tp LB LBL X lo m st' d' m' LBL' fc' B.
  Proof.
    intros sp tp LB LBL LBL' X Y lo B m m' st' d' fc' [D XP] HY.
    split; [| exact XP].
    unfold GzCallP.gz_dpost in D |- *.
    destruct D as (MI & STK & AUX & RH & LR & RP & SC & ER & SCH & LV).
    refine (conj MI (conj STK (conj AUX (conj RH (conj LR (conj _ (conj SC (conj ER (conj SCH _))))))))).
    - intros a Ha HC HX. apply (RP a Ha HC).
      intros [[H1|H1]|H1].
      + exact (HX (or_introl H1)).
      + destruct (HY a H1) as [H2|[H2 _]]; [exact (HX (or_introl H2))| exact (H2 HC)].
      + exact (HX (or_intror H1)).
    - intros k Hk. destruct (LV k Hk) as [HL|HA]; [left; exact HL| right].
      intros a Ha. destruct (HA a Ha) as [H1|H1]; [exact H1|].
      destruct (HY a H1) as [H2|[_ H2]]; [exact H2|].
      exfalso. apply H2. exists k. split; [exact Hk| exact Ha].
  Qed.
End GzZrC1U.
