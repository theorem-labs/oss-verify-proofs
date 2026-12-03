(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

About GzDpostSeqP.gz_call_post_seq_w.
About GzDpostSeqP.gz_call_pre_next.
About GzDpostSeqP.gz_dpost_trans.

Section Fold2.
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
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  #[local] Abbreviation dpost := (GzCallP.gz_dpost psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  Hypothesis HST : GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP.
  Hypothesis L2 : GzCallP.GZ_RHEAP_BELOW RHEAP.
  Hypothesis RPX : GzCallP.GZ_RPRES_X psegsS rpresS.
  Hypothesis AHS : GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS.
  Hypothesis L5 : GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis L6 : GzCallP.GZ_SCHED_BELOW sched_fp.
  Hypothesis HAX : GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis WEAK : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis HPR : GzCallP.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis HRC : GzCallP.GZ_RPRES_CLIENT psegsS rpresS rclientS.
  Hypothesis HTLS : GzCallP.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.

  Lemma dpost_weakenX : forall (sp tp : word) (LB LBL : list block) (X Y : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (B : Z),
    dpost sp tp LB LBL X lo m st' d' m' LBL' B -> (forall a, X a -> Y a) -> dpost sp tp LB LBL Y lo m st' d' m' LBL' B.
  Proof using WEAK.
    intros sp tp LB LBL X Y lo m st' d' m' LBL' B H XY.
    destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
    assert (R6 : rpresS (LB ++ LBL) (bv_unsigned sp) (fun a => Y a \/ GzCallP.gz_xsys SYS_B sched_fp tp a) m m').
    { eapply WEAK; [exact H6 | lia | intros b Hb; exact Hb |].
      intros a [Ha | Ha]; [left; exact (XY a Ha) | right; exact Ha]. }
    assert (R10 : forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> Y a)).
    { intros k Hk. destruct (H10 k Hk) as [I | A]; [left; exact I | right; intros a Ha; exact (XY a (A a Ha))]. }
    exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj R6 (conj H7 (conj H8 (conj H9 R10))))))))).
  Qed.

  Lemma fold2_mid : forall (D TICKS D2 TICKS2 : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra2 SPw spk tp : word) (fc : bv 32) (lo B : Z) (m1 m2 m3 : mem) (X X1 : Z -> Prop) (st1 : PState) (d1 : DS)
      (LBL1 : list block) (fc1 : bv 32),
    cpre D TICKS m st d LB LBL ra SPw tp fc lo B ->
    bv_unsigned SPw - D <= bv_unsigned spk <= bv_unsigned SPw ->
    (forall x : word, ~ (bv_unsigned spk <= bv_unsigned x < bv_unsigned SPw) -> ~ X (bv_unsigned x) -> m1 x = m x) ->
    Frame.wmono psegsS m m1 ->
    cpost spk tp LB LBL X1 lo m1 st1 d1 m2 LBL1 fc1 B ->
    (forall x : word, ~ (bv_unsigned spk <= bv_unsigned x < bv_unsigned SPw) ->
       ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL1) (bv_unsigned x)) -> m3 x = m2 x) ->
    Frame.wmono psegsS m2 m3 -> mem_inv psegsS m3 -> stk psegsS m3 (bv_unsigned spk) (bv_unsigned SPw) ->
    (forall a, X1 a -> X a) ->
    (forall a, X a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall i, 0 <= i < 8 -> ~ X (bv_unsigned tp - 48 + i)) ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 -> DState.d_alloc_n d1 + TICKS2 < 2^31 ->
    cpost SPw tp LB LBL X lo m st1 d1 m3 LBL1 fc1 B /\ cpre D2 TICKS2 m3 st1 d1 LB LBL1 ra2 SPw tp fc1 lo B.
  Proof using HST L2 RPX AHS L5 L6 HAX TRANS WEAK HPR HRC HTLS.
    intros D TICKS D2 TICKS2 m st d LB LBL ra ra2 SPw spk tp fc lo B m1 m2 m3 X X1 st1 d1 LBL1 fc1
      HPRE HD M1 W1 HCP M3 W3 MI3 ST3 X1X XB XT D2D RA2 S1 C1 A1 A2.
    assert (CP : cpost SPw tp LB LBL X lo m st1 d1 m3 LBL1 fc1 B).
    { exact (GzDpostSeqP.gz_call_post_seq_w psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
               prelro0S HST L2 RPX AHS L5 L6 HAX TRANS WEAK D TICKS m st d LB LBL ra SPw spk tp fc fc1 lo B m1 m2 m3 X1 X
               st1 d1 LBL1 HPRE HD M1 W1 HCP M3 W3 MI3 ST3 X1X). }
    split; [exact CP |].
    exact (GzDpostSeqP.gz_call_pre_next psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
             rclientS HPR HRC HTLS D TICKS D2 TICKS2 m st d LB LBL ra ra2 SPw tp fc lo B X st1 d1 m3 LBL1 fc1
             HPRE CP XB XT D2D RA2 S1 C1 A1 A2).
  Qed.

  Lemma fold2_end : forall (D2 TICKS2 : Z) (m m3 : mem) (st1 : PState) (d1 : DS) (LB LBL LBL1 : list block)
      (ra2 SPw spk tp : word) (fc1 : bv 32) (lo B : Z) (X X2 : Z -> Prop) (m4 m5 : mem) (st2 : PState) (d2 : DS)
      (LBL2 : list block) (fc2 : bv 32),
    cpost SPw tp LB LBL X lo m st1 d1 m3 LBL1 fc1 B ->
    cpre D2 TICKS2 m3 st1 d1 LB LBL1 ra2 SPw tp fc1 lo B ->
    bv_unsigned SPw - D2 <= bv_unsigned spk <= bv_unsigned SPw ->
    cpost spk tp LB LBL1 X2 lo m3 st2 d2 m4 LBL2 fc2 B ->
    (forall x : word, ~ (bv_unsigned spk <= bv_unsigned x < bv_unsigned SPw) ->
       ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL2) (bv_unsigned x)) -> m5 x = m4 x) ->
    Frame.wmono psegsS m4 m5 -> mem_inv psegsS m5 -> stk psegsS m5 (bv_unsigned spk) (bv_unsigned SPw) ->
    (forall a, X2 a -> X a) ->
    cpost SPw tp LB LBL X lo m st2 d2 m5 LBL2 fc2 B.
  Proof using HST L2 RPX AHS L5 L6 HAX TRANS WEAK LIST.
    intros D2 TICKS2 m m3 st1 d1 LB LBL LBL1 ra2 SPw spk tp fc1 lo B X X2 m4 m5 st2 d2 LBL2 fc2
      CP1 HPRE2 HD HCP2 M5 W5 MI5 ST5 X2X.
    assert (CP2 : cpost SPw tp LB LBL1 X lo m3 st2 d2 m5 LBL2 fc2 B).
    { exact (GzDpostSeqP.gz_call_post_seq_w psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
               prelro0S HST L2 RPX AHS L5 L6 HAX TRANS WEAK D2 TICKS2 m3 st1 d1 LB LBL1 ra2 SPw spk tp fc1 fc2 lo B m3 m4
               m5 X2 X st2 d2 LBL2 HPRE2 HD (fun _ _ _ => eq_refl) (Frame.wmono_refl psegsS m3) HCP2 M5 W5 MI5 ST5
               X2X). }
    destruct CP1 as (DP1 & _). destruct CP2 as (DP2 & XP2 & ND2 & ID2).
    split; [| exact (conj XP2 (conj ND2 ID2))].
    pose proof DP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LK1).
    pose proof (GzDpostSeqP.gz_dpost_trans psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS TRANS WEAK
                  LIST SPw tp LB LBL LBL1 LBL2 X X lo B m m3 m5 st1 st2 d1 d2 DP1 DP2 LK1) as DT.
    exact (dpost_weakenX SPw tp LB LBL _ X lo m st2 d2 m5 LBL2 B DT (fun a H => match H with or_introl h => h | or_intror h => h end)).
  Qed.
End Fold2.
