(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzDpostSeq.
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

  

  Definition GZ_RPRES_TRANS : Prop :=
    forall (LB : list block) (SP : Z) (X : Z -> Prop) (m1 m2 m3 : mem),
      rpresS LB SP X m1 m2 -> rpresS LB SP X m2 m3 -> rpresS LB SP X m1 m3.
  Definition GZ_RPRES_WEAKEN : Prop :=
    forall (LB LB' : list block) (SP SP' : Z) (X X' : Z -> Prop) (m m' : mem),
      rpresS LB SP X m m' -> SP <= SP' -> (forall b, In b LB' -> In b LB) -> (forall a, X a -> X' a) -> rpresS LB' SP' X' m m'.
  Definition GZ_RPRES_LIST : Prop :=
    forall (LB LB' : list block) (SP : Z) (X : Z -> Prop) (m m' : mem),
      rpresS LB SP X m m' -> (forall b, In b LB' -> In b LB \/ (forall a, blk_addr b <= a < blk_addr b + blk_size b -> X a)) ->
      rpresS LB' SP X m m'.

  #[local] Abbreviation dpre := (GzCallP.gz_dpre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS).
  #[local] Abbreviation dpost := (GzCallP.gz_dpost psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).

   
  Definition gz_dpost_seq_stmt : Prop :=
    GzCallP.GZ_RHEAP_FRAME psegsS RHEAP -> GzCallP.GZ_RHEAP_BELOW RHEAP -> GzCallP.GZ_RPRES_STK psegsS rpresS ->
    GzCallP.GZ_RAUXV_FRAME psegsS rauxv_okS -> GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp ->
    GzCallP.GZ_SCHED_BELOW sched_fp -> GZ_RPRES_TRANS -> GZ_RPRES_WEAKEN ->
    forall (D : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (sp sp_k tp : word) (lo B : Z)
           (m1 m2 m' : mem) (Xk X : Z -> Prop) (st' : PState) (d' : DS) (LBL' : list block),
      dpre D m st d LB LBL sp tp lo B ->
      bv_unsigned sp - D <= bv_unsigned sp_k <= bv_unsigned sp ->
      Frame.munch [(bv_unsigned sp_k, bv_unsigned sp)] m m1 -> Frame.wmono psegsS m m1 ->
      dpost sp_k tp LB LBL Xk lo m1 st' d' m2 LBL' B ->
      Frame.munch [(bv_unsigned sp_k, bv_unsigned sp)] m2 m' -> Frame.wmono psegsS m2 m' ->
      mem_inv psegsS m' -> stk psegsS m' (bv_unsigned sp_k) (bv_unsigned sp) ->
      (forall a, Xk a -> X a) ->
      dpost sp tp LB LBL X lo m st' d' m' LBL' B.

   
  Definition gz_call_post_seq_stmt : Prop :=
    GzCallP.GZ_RHEAP_FRAME psegsS RHEAP -> GzCallP.GZ_RHEAP_BELOW RHEAP -> GzCallP.GZ_RPRES_STK psegsS rpresS ->
    GzCallP.GZ_RAUXV_FRAME psegsS rauxv_okS -> GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp ->
    GzCallP.GZ_SCHED_BELOW sched_fp -> GZ_RPRES_TRANS -> GZ_RPRES_WEAKEN ->
    forall (D : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (sp sp_k tp : word) (lo B : Z)
           (m1 m2 m' : mem) (Xk X : Z -> Prop) (st' : PState) (d' : DS) (LBL' : list block) (fc' : bv 32),
      dpre D m st d LB LBL sp tp lo B ->
      bv_unsigned sp - D <= bv_unsigned sp_k <= bv_unsigned sp ->
      Frame.munch [(bv_unsigned sp_k, bv_unsigned sp)] m m1 -> Frame.wmono psegsS m m1 ->
      cpost sp_k tp LB LBL Xk lo m1 st' d' m2 LBL' fc' B ->
      Frame.munch [(bv_unsigned sp_k, bv_unsigned sp)] m2 m' -> Frame.wmono psegsS m2 m' ->
      mem_inv psegsS m' -> stk psegsS m' (bv_unsigned sp_k) (bv_unsigned sp) ->
      (forall a, Xk a -> X a) ->
      cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B.

   
  Definition gz_dpost_trans_stmt : Prop :=
    GZ_RPRES_TRANS -> GZ_RPRES_WEAKEN -> GZ_RPRES_LIST ->
    forall (sp tp : word) (LB LBL LBL1 LBL2 : list block) (X1 X2 : Z -> Prop) (lo B : Z) (m m1 m2 : mem)
           (st1 st2 : PState) (d1 d2 : DS),
      dpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 B ->
      dpost sp tp LB LBL1 X2 lo m1 st2 d2 m2 LBL2 B ->
      (forall b, In b LBL -> In b LBL1 \/ (forall a, blk_addr b <= a < blk_addr b + blk_size b -> X1 a)) ->
      dpost sp tp LB LBL (fun a => X1 a \/ X2 a) lo m st2 d2 m2 LBL2 B.

  

  Definition gz_dpost_frame_stmt : Prop :=
    GzCallP.GZ_RHEAP_FRAME psegsS RHEAP -> GzCallP.GZ_RHEAP_BELOW RHEAP -> GzCallP.GZ_RPRES_STK psegsS rpresS ->
    GzCallP.GZ_RAUXV_FRAME psegsS rauxv_okS -> GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp ->
    GzCallP.GZ_SCHED_BELOW sched_fp ->
    forall (D : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (sp tp : word) (lo B q : Z) (m' : mem)
           (X : Z -> Prop),
      dpre D m st d LB LBL sp tp lo B ->
      bv_unsigned sp - D <= q <= bv_unsigned sp ->
      Frame.munch [(q, bv_unsigned sp)] m m' -> Frame.wmono psegsS m m' ->
      mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned sp) ->
      dpost sp tp LB LBL X lo m st d m' LBL B.

   
  Definition gz_call_post_frame_stmt : Prop :=
    GzCallP.GZ_RHEAP_FRAME psegsS RHEAP -> GzCallP.GZ_RHEAP_BELOW RHEAP -> GzCallP.GZ_RPRES_STK psegsS rpresS ->
    GzCallP.GZ_RAUXV_FRAME psegsS rauxv_okS -> GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp ->
    GzCallP.GZ_SCHED_BELOW sched_fp ->
    forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word) (fc : bv 32)
           (lo B q : Z) (m' : mem) (X : Z -> Prop),
      cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
      bv_unsigned sp - D <= q <= bv_unsigned sp ->
      Frame.munch [(q, bv_unsigned sp)] m m' -> Frame.wmono psegsS m m' ->
      mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned sp) ->
      cpost sp tp LB LBL X lo m st d m' LBL fc B.

  

  Definition gz_dpost_seq_w_stmt : Prop :=
    GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP -> GzCallP.GZ_RHEAP_BELOW RHEAP -> GzCallP.GZ_RPRES_X psegsS rpresS ->
    GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS -> GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp ->
    GzCallP.GZ_SCHED_BELOW sched_fp -> GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS ->
    GZ_RPRES_TRANS -> GZ_RPRES_WEAKEN ->
    forall (D : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (sp sp_k tp : word) (lo B : Z)
           (m1 m2 m' : mem) (Xk X : Z -> Prop) (st' : PState) (d' : DS) (LBL' : list block),
      dpre D m st d LB LBL sp tp lo B -> tp = Z_to_bv 64 RATPS ->
      bv_unsigned sp - D <= bv_unsigned sp_k <= bv_unsigned sp ->
      (forall x : word, ~ (bv_unsigned sp_k <= bv_unsigned x < bv_unsigned sp) -> ~ X (bv_unsigned x) -> m1 x = m x) ->
      Frame.wmono psegsS m m1 ->
      dpost sp_k tp LB LBL Xk lo m1 st' d' m2 LBL' B ->
      (forall x : word, ~ (bv_unsigned sp_k <= bv_unsigned x < bv_unsigned sp) ->
         ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL') (bv_unsigned x)) -> m' x = m2 x) ->
      Frame.wmono psegsS m2 m' ->
      mem_inv psegsS m' -> stk psegsS m' (bv_unsigned sp_k) (bv_unsigned sp) ->
      (forall a, Xk a -> X a) ->
      dpost sp tp LB LBL X lo m st' d' m' LBL' B.

   
  Definition gz_call_post_seq_w_stmt : Prop :=
    GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP -> GzCallP.GZ_RHEAP_BELOW RHEAP -> GzCallP.GZ_RPRES_X psegsS rpresS ->
    GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS -> GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp ->
    GzCallP.GZ_SCHED_BELOW sched_fp -> GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS ->
    GZ_RPRES_TRANS -> GZ_RPRES_WEAKEN ->
    forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp sp_k tp : word) (fc fc' : bv 32)
           (lo B : Z) (m1 m2 m' : mem) (Xk X : Z -> Prop) (st' : PState) (d' : DS) (LBL' : list block),
      cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
      bv_unsigned sp - D <= bv_unsigned sp_k <= bv_unsigned sp ->
      (forall x : word, ~ (bv_unsigned sp_k <= bv_unsigned x < bv_unsigned sp) -> ~ X (bv_unsigned x) -> m1 x = m x) ->
      Frame.wmono psegsS m m1 ->
      cpost sp_k tp LB LBL Xk lo m1 st' d' m2 LBL' fc' B ->
      (forall x : word, ~ (bv_unsigned sp_k <= bv_unsigned x < bv_unsigned sp) ->
         ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL') (bv_unsigned x)) -> m' x = m2 x) ->
      Frame.wmono psegsS m2 m' ->
      mem_inv psegsS m' -> stk psegsS m' (bv_unsigned sp_k) (bv_unsigned sp) ->
      (forall a, Xk a -> X a) ->
      cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B.
End GzDpostSeq.

Section GzDpostSeqProofs.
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

   
  Lemma munch1_word : forall (l h : Z) (m m' : mem), Frame.munch [(l, h)] m m' ->
    forall x : word, ~ (l <= bv_unsigned x < h) -> m' x = m x.
  Proof. intros l h m m' MU x Hx. apply MU. cbn [Lib.Frame.outside]. split; [exact Hx| exact I]. Qed.

  Lemma gz_dpost_seq : gz_dpost_seq_stmt psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS.
  Proof.
    intros RHF RHB RPS RXF SCF SCB RTR RWK D m st d LB LBL sp sp_k tp lo B m1 m2 m' Xk X st' d' LBL'
      PRE SPK MU1 WM1 POST MU2 WM2 MI' STK' XS.
    destruct PRE as (RH & _ & _ & _ & SPB & SYP & ERP & _ & ATL & _).
    destruct SYP as (_ & _ & LOD & _ & SYA & _).
    destruct ERP as (_ & ERA & _).
    destruct POST as (_ & STK2 & RX2 & RH2 & LR2 & RP2 & SC2 & EC2 & SR2 & KP2).    
    assert (ATK : ATOP <= bv_unsigned sp_k) by lia.
    pose proof (munch1_word _ _ _ _ MU1) as MW1. pose proof (munch1_word _ _ _ _ MU2) as MW2.
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (RHB _ _ _ _ RH Hk)))).
    pose proof (DrvAgree.magree_of_munch psegsS _ _ _ MU2 WM2) as MAG.
    split; [exact MI'|].
    split.
    { apply (Frame.stk_merge psegsS m' lo (bv_unsigned sp_k) (bv_unsigned sp)); [| exact STK'| ].
      - apply (Frame.stk_transport_disjoint psegsS [(bv_unsigned sp_k, bv_unsigned sp)] m2 m' lo (bv_unsigned sp_k) STK2 MU2 WM2).
        cbn [Lib.Frame.disjoint_from]. split; [lia| exact I].
      - destruct STK2 as (S0 & _). lia. }
    split.
    { apply (RXF m2 m' B RX2 WM2). intros x Hx. apply MW2. lia. }
    split.
    { apply (RHF st' (LB ++ LBL') m2 m' RH2 WM2). intros x Hx. apply MW2. lia. }
    split; [exact LR2|].
    split.
    { apply (RTR _ _ _ m m1 m').
      - apply (RPS (LB ++ LBL) (bv_unsigned sp_k) (bv_unsigned sp) _ m m1 ATK BLW WM1 MW1).
      - apply (RTR _ _ _ m1 m2 m').
        + apply (RWK _ _ _ _ _ _ m1 m2 RP2); [lia| intros b Hb; exact Hb|].
          intros a [Ha|Ha]; [left; apply XS; exact Ha| right; exact Ha].
        + apply (RPS (LB ++ LBL) (bv_unsigned sp_k) (bv_unsigned sp) _ m2 m' ATK BLW WM2 MW2). }
    split.
    { apply (SysCellsP.sys_cells_magree psegsS SYS_B _ m2 m' _ MAG); [| exact SC2].
      intros a Ha. cbn [Lib.Frame.outside]. split; [lia| exact I]. }
    split.
    { apply (DrvAgree.rw_cells_magree psegsS _ m2 m' _ _ MAG EC2).
      intros a Ha. cbn [Lib.Frame.outside]. cbn [cells_size csize] in Ha. split; [lia| exact I]. }
    split.
    { apply (SCF m2 m' d' SR2 WM2). intros x Hx. apply MW2. pose proof (SCB _ Hx). lia. }
     
    intros k Hk. destruct (KP2 k Hk) as [H|H]; [left; exact H| right; intros a Ha; apply XS; exact (H a Ha)].
  Qed.

  Lemma gz_call_post_seq : gz_call_post_seq_stmt psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS.
  Proof.
    intros RHF RHB RPS RXF SCF SCB RTR RWK D m st d LB LBL sp sp_k tp lo B m1 m2 m' Xk X st' d' LBL' fc'
      PRE SPK MU1 WM1 (POST & XP & ND & IDS) MU2 WM2 MI' STK' XS.    
    split; [| exact (conj XP (conj ND IDS))].
    exact (gz_dpost_seq RHF RHB RPS RXF SCF SCB RTR RWK D m st d LB LBL sp sp_k tp lo B m1 m2 m' Xk X st' d' LBL'
             PRE SPK MU1 WM1 POST MU2 WM2 MI' STK' XS).
  Qed.

  Lemma gz_dpost_trans : gz_dpost_trans_stmt psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS.
  Proof.
    intros RTR RWK RLS sp tp LB LBL LBL1 LBL2 X1 X2 lo B m m1 m2 st1 st2 d1 d2 P1 P2 COV.
    destruct P1 as (_ & _ & _ & _ & _ & RP1 & _ & _ & _ & KP1).    
    destruct P2 as (MI2 & STK2 & RX2 & RH2 & LR2 & RP2 & SC2 & EC2 & SR2 & KP2).
    repeat (split; [eassumption|]).
    split.
    2:{ split; [exact SC2|]. split; [exact EC2|]. split; [exact SR2|].
         
        intros k Hk. destruct (KP1 k Hk) as [H1|H1].
        - destruct (KP2 k H1) as [H2|H2]; [left; exact H2| right; intros a Ha; right; exact (H2 a Ha)].
        - right. intros a Ha. left. exact (H1 a Ha). }
    apply (RTR _ _ _ m m1 m2).
    - apply (RWK _ _ _ _ _ _ m m1 RP1); [lia| intros b Hb; exact Hb|].
      intros a [Ha|Ha]; [left; left; exact Ha| right; exact Ha].
    - apply (RLS (LB ++ LBL1) (LB ++ LBL) _ _ m1 m2).
      + apply (RWK _ _ _ _ _ _ m1 m2 RP2); [lia| intros b Hb; exact Hb|].
        intros a [Ha|Ha]; [left; right; exact Ha| right; exact Ha].
      + intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [left; apply in_or_app; left; exact Hb|].
        destruct (COV b Hb) as [H|H]; [left; apply in_or_app; right; exact H| right].
        intros a Ha. left. left. exact (H a Ha).
  Qed.

  Lemma gz_dpost_frame : gz_dpost_frame_stmt psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS.
  Proof.
    intros RHF RHB RPS RXF SCF SCB D m st d LB LBL sp tp lo B q m' X PRE SQ MU WM MI' STK'.
    destruct PRE as (RH & LR & _ & RX & SPB & SYP & ERP & SR & ATL & _).
    destruct SYP as (SC & STK0 & LOD & _ & SYA & _).
    destruct ERP as (EC & ERA & _).
    assert (ATQ : ATOP <= q) by lia.
    pose proof (munch1_word _ _ _ _ MU) as MW.
    pose proof (DrvAgree.magree_of_munch psegsS _ _ _ MU WM) as MAG.
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (RHB _ _ _ _ RH Hk)))).
    split; [exact MI'|]. split; [exact STK'|].
    split.
    { apply (RXF m m' B RX WM). intros x Hx. apply MW. lia. }
    split.
    { apply (RHF st (LB ++ LBL) m m' RH WM). intros x Hx. apply MW. lia. }
    split; [exact LR|].
    split.
    { exact (RPS (LB ++ LBL) q (bv_unsigned sp) _ m m' ATQ BLW WM MW). }
    split.
    { apply (SysCellsP.sys_cells_magree psegsS SYS_B _ m m' _ MAG); [| exact SC].
      intros a Ha. cbn [Lib.Frame.outside]. split; [lia| exact I]. }
    split.
    { apply (DrvAgree.rw_cells_magree psegsS _ m m' _ _ MAG EC).
      intros a Ha. cbn [Lib.Frame.outside]. cbn [cells_size csize] in Ha. split; [lia| exact I]. }
    split.
    { apply (SCF m m' d SR WM). intros x Hx. apply MW. pose proof (SCB _ Hx). lia. }
     
    intros k Hk. left. exact Hk.
  Qed.

  Lemma gz_call_post_frame :
    gz_call_post_frame_stmt psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S.
  Proof.
    intros RHF RHB RPS RXF SCF SCB D TICKS m st d LB LBL ra sp tp fc lo B q m' X [PRE XPRE] SQ MU WM MI' STK'.
    split.
    - exact (gz_dpost_frame RHF RHB RPS RXF SCF SCB D m st d LB LBL sp tp lo B q m' X PRE SQ MU WM MI' STK').
    -  
      destruct XPRE as (_ & _ & _ & FR & _ & _ & _ & _ & _ & _ & _ & IDS).
      destruct PRE as (_ & _ & ND & _ & _ & _ & _ & _ & _ & CB).
      split; [split; [exact FR| exact CB]|]. split; [exact ND| exact IDS].
  Qed.

  Lemma gz_dpost_seq_w :
    gz_dpost_seq_w_stmt psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS.
  Proof.
    intros RHH RHB RPX RXH SCF SCB APX RTR RWK D m st d LB LBL sp sp_k tp lo B m1 m2 m' Xk X st' d' LBL'
      PRE TP SPK MU1 WM1 POST MU2 WM2 MI' STK' XS.
    destruct PRE as (RH & _ & _ & _ & SPB & SYP & ERP & _ & ATL & _).
    destruct SYP as (_ & _ & LOD & _ & SYA & _).
    destruct ERP as (_ & ERA & _).
    destruct POST as (_ & STK2 & RX2 & RH2 & LR2 & RP2 & SC2 & EC2 & SR2 & KP2).    
    assert (ATK : ATOP <= bv_unsigned sp_k) by lia.
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (RHB _ _ _ _ RH Hk)))).
    assert (NB2 : forall a, GzCallP.gz_in_blks (LB ++ LBL') a -> a < ATOP).
    { intros a (k & Hk & Ha). pose proof (RHB _ _ _ _ RH2 Hk). lia. }
    assert (AP2 : forall a, GzCallP.gz_in_blks (LB ++ LBL') a -> ~ GzCallP.gz_xsys SYS_B sched_fp tp a).
    { intros a Ha. rewrite TP. exact (APX _ _ _ a RH2 Ha). }
    assert (MAG : DrvAgree.magree psegsS
                    (fun a => ~ (bv_unsigned sp_k <= a < bv_unsigned sp) /\ ~ GzCallP.gz_in_blks (LB ++ LBL') a) m2 m').
    { intros a Ha [P1 P2]. split; [| apply WM2].
      apply MU2; rewrite wa_unsigned by lia; [exact P1| intros [_ H]; exact (P2 H)]. }
    split; [exact MI'|].
    split.
    { apply (Frame.stk_merge psegsS m' lo (bv_unsigned sp_k) (bv_unsigned sp)); [| exact STK'| ].
      - destruct STK2 as (S0 & S1 & S2). split; [lia|]. split; [lia|]. intros a Ha.
        destruct (S2 a Ha) as [Hw (b & Hb)]. split; [apply WM2; exact Hw|]. exists b. unfold mrd in *.
        rewrite MU2; [exact Hb| rewrite wa_unsigned by lia; lia|].
        rewrite wa_unsigned by lia. intros [_ HB]. pose proof (NB2 _ HB). lia.
      - destruct STK2 as (S0 & _). lia. }
    split.
    { apply (RXH st' (LB ++ LBL') m2 m' B RX2 RH2 WM2). intros x [[Hx Hnb]|Hx].
      - apply MU2; [lia| intros [_ H]; exact (Hnb H)].
      - apply MU2; [lia| intros [_ H]; pose proof (NB2 _ H); lia]. }
    split.
    { apply (RHH st' (LB ++ LBL') m2 m' RH2 WM2). intros x Hx Hnb. apply MU2; [lia| intros [_ H]; exact (Hnb H)]. }
    split; [exact LR2|].
    split.
    { apply (RTR _ _ _ m m1 m').
      - apply (RPX (LB ++ LBL) (bv_unsigned sp_k) (bv_unsigned sp) _ m m1 ATK BLW WM1).
        intros x H1 H2. apply MU1; [exact H1| intros Hx; apply H2; left; exact Hx].
      - apply (RTR _ _ _ m1 m2 m').
        + apply (RWK _ _ _ _ _ _ m1 m2 RP2); [lia| intros b Hb; exact Hb|].
          intros a [Ha|Ha]; [left; apply XS; exact Ha| right; exact Ha].
        + apply (RPX (LB ++ LBL) (bv_unsigned sp_k) (bv_unsigned sp) _ m2 m' ATK BLW WM2).
          intros x H1 H2. apply MU2; [exact H1| intros [Hx _]; apply H2; left; exact Hx]. }
    split.
    { apply (SysCellsP.sys_cells_magree psegsS SYS_B _ m2 m' _ MAG); [| exact SC2].
      intros a Ha. split; [lia|]. intros HB. apply (AP2 a HB). unfold GzCallP.gz_xsys. left. exact Ha. }
    split.
    { apply (DrvAgree.rw_cells_magree psegsS _ m2 m' _ _ MAG EC2).
      intros a Ha. cbn [cells_size csize] in Ha. split; [lia|].
      intros HB. apply (AP2 a HB). unfold GzCallP.gz_xsys. right. left. lia. }
    split.
    { apply (SCF m2 m' d' SR2 WM2). intros x Hx. pose proof (SCB _ Hx).
      apply MU2; [lia| intros [_ HB]; apply (AP2 _ HB); unfold GzCallP.gz_xsys; right; right; exact Hx]. }
     
    intros k Hk. destruct (KP2 k Hk) as [H|H]; [left; exact H| right; intros a Ha; apply XS; exact (H a Ha)].
  Qed.

  Lemma gz_call_post_seq_w :
    gz_call_post_seq_w_stmt psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S.
  Proof.
    intros RHH RHB RPX RXH SCF SCB APX RTR RWK D TICKS m st d LB LBL ra sp sp_k tp fc fc' lo B m1 m2 m' Xk X st' d' LBL'
      [PRE XPRE] SPK MU1 WM1 (POST & XP & ND & IDS) MU2 WM2 MI' STK' XS.    
    split; [| exact (conj XP (conj ND IDS))].
    destruct XPRE as (TP & _).
    exact (gz_dpost_seq_w RHH RHB RPX RXH SCF SCB APX RTR RWK D m st d LB LBL sp sp_k tp lo B m1 m2 m' Xk X st' d' LBL'
             PRE TP SPK MU1 WM1 POST MU2 WM2 MI' STK' XS).
  Qed.
End GzDpostSeqProofs.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Bytes Cells Step.



Lemma gzpn_bytes_le_bound : forall bs : list byte, 0 <= bytes_le_to_Z bs < 2 ^ (8 * Z.of_nat (length bs)).
Proof.
  induction bs as [|b r IH]; cbn [bytes_le_to_Z length]; [cbn; lia|].
  pose proof (bv_unsigned_in_range 8 b) as Hb. change (bv_modulus 8) with 256 in Hb.
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Bytes.lor_shiftl8_add _ _ Hb (proj1 IH)).
  replace (8 * Z.of_nat (S (length r))) with (8 * Z.of_nat (length r) + 8) by lia.
  rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. lia.
Qed.

Lemma gzpn_le_bytes_inv : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b r IH]; [reflexivity|].
  cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. change (bv_modulus 8) with 256 in Hb.
  pose proof (proj1 (gzpn_bytes_le_bound r)) as Hr.
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Bytes.lor_shiftl8_add _ _ Hb Hr). f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 8 ?x) with (x mod 2 ^ 8). change (2 ^ 8) with 256.
    replace (bv_unsigned b + 256 * bytes_le_to_Z r) with (bv_unsigned b + bytes_le_to_Z r * 256) by ring.
    rewrite Z_mod_plus_full. apply Z.mod_small. lia.
  - replace (Z.shiftr (bv_unsigned b + 256 * bytes_le_to_Z r) 8) with (bytes_le_to_Z r); [exact IH|].
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace (bv_unsigned b + 256 * bytes_le_to_Z r) with (bv_unsigned b + bytes_le_to_Z r * 256) by ring.
    rewrite Z.div_add by lia. rewrite Z.div_small by lia. lia.
Qed.

Lemma gzpn_le8_inv : forall bs : list byte, length bs = 8%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs Hl. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (gzpn_bytes_le_bound bs) as Hbd. rewrite Hl in Hbd. change (8 * Z.of_nat 8) with 64 in Hbd.
  rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?x) with (x mod 2 ^ 64). rewrite Z.mod_small by lia.
  pose proof (gzpn_le_bytes_inv bs) as E. rewrite Hl in E. exact E.
Qed.

Lemma gzpn_ro_cells_agree : forall (segs : list Segment) (m m' : mem) (A : Z) (cs : list cell),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells segs m A cs ->
  (forall i : nat, (i < cells_size cs)%nat ->
     m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (A + Z.of_nat i))
     = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (A + Z.of_nat i))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells segs m' A cs.
Proof.
  intros segs m m' A cs [Hwf (Ha & Hl & Hb)] Hag. split; [exact Hwf|]. split; [exact Ha|]. split; [exact Hl|].
  intros i Hi. rewrite <- (Hb i Hi). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd. rewrite Hag; [reflexivity|].
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length cs Hwf). exact Hi.
Qed.

Lemma gzpn_ro_c8_rom : forall (segs : list Segment) (m : mem) (A : Z), 0 <= A -> A + 8 <= 2 ^ 64 ->
  (forall i, 0 <= i < 8 -> seg_rom segs (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (A + i)) <> None) ->
  exists c : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells segs m A [C8 c].
Proof.
  intros segs m A HA HA8 Hrom.
  set (f := fun i : nat => match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd segs m
                                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (A + Z.of_nat i)) with
                           | Some b => b | None => Z_to_bv 8 0 end).
  set (bs := map f (seq 0 8)).
  assert (Hlen : length bs = 8%nat) by (unfold bs; rewrite length_map, length_seq; reflexivity).
  exists (le_bytes_to_word bs).
  split; [cbn; tauto|].
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes].
  rewrite app_nil_r, (gzpn_le8_inv bs Hlen).
  split; [exact HA|]. split; [rewrite Hlen; cbn; lia|].
  intros i Hi. rewrite Hlen in Hi. unfold bs. rewrite nth_error_map, nth_error_seq.
  destruct (Nat.ltb_spec i 8) as [_|]; [|lia]. cbn [option_map]. unfold f. cbn [Nat.add].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd segs m
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (A + Z.of_nat i))) eqn:E; [reflexivity|].
  exfalso. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd in E.
  destruct (m _); [discriminate|]. exact (Hrom (Z.of_nat i) ltac:(lia) E).
Qed.

Section GzCallPreNext.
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

  

  Definition gz_call_pre_next_stmt : Prop :=
    GzCallP.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S ->
    GzCallP.GZ_RPRES_CLIENT psegsS rpresS rclientS ->
    GzCallP.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS ->
    forall (D TICKS D2 TICKS2 : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra ra2 sp tp : word)
      (fc : bv 32) (lo B : Z) (X : Z -> Prop) (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32),
      cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
      cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B ->
       
      (forall a, X a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
      (forall i, 0 <= i < 8 -> ~ X (bv_unsigned tp - 48 + i)) ->
       
      D2 <= D -> bv_unsigned ra2 mod 2 = 0 ->
      DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
      DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' + TICKS2 < 2^31 ->
      cpre D2 TICKS2 m' st' d' LB LBL' ra2 sp tp fc' lo B.

  Lemma gz_call_pre_next : gz_call_pre_next_stmt.
  Proof.
    unfold gz_call_pre_next_stmt, GzCallP.gz_call_pre, GzCallP.gz_call_post, GzCallP.gz_dpre, GzCallP.gz_xpre,
      GzCallP.gz_dpost, GzCallP.gz_xpost.
    intros HPR HRC HTLS D TICKS D2 TICKS2 m st d LB LBL ra ra2 sp tp fc lo B X st' d' m' LBL' fc'
      [(HRH & HLR & HND & HRA & HSPB & HSYS & HERR & HSCH & HATOP & HBRK)
       (HTP & HSP16 & HRA2 & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)]
      ((HMI' & HSTK' & HRA' & HRH' & HLR' & HRP & HSC' & HERR' & HSCH' & HKEEP) & (HFRM' & HBRK') & HND' & HIDS')
      HX HXT HD2 Hra2 HS32' HCFG' HAN HANT2.
    subst tp.
    unfold TrampSysStmt.sys_pre, TrampSysStmt.errno_pre in *.
    destruct HSYS as (HSC & HSTK & HLO & HMI & HWIN & HTP164).
    destruct HERR as (HEC & HEW1 & HEW2).
    assert (HPRE' : prelro0S m') by exact (HPR st (LB ++ LBL) (bv_unsigned sp) X m m' HPRE HRH HX HRP).
    assert (HLOC' : GzCallP.gz_locale_ok psegsS m' (Z_to_bv 64 RATPS)).
    { destruct HLOC as (H48 & L & c & HL & Hc & Hrom).
      split; [exact H48|].
      pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 RATPS)) as Htp. change (bv_modulus 64) with (2 ^ 64) in Htp.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_at_bound _ _ _ _ Hc) as [HcA HcB].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize]
        in HcB.
      destruct (gzpn_ro_c8_rom psegsS m' (bv_unsigned L + 40) ltac:(lia) ltac:(lia) Hrom) as [c' Hc'].
      exists L, c'. split; [|split; [exact Hc'|exact Hrom]].
      apply (gzpn_ro_cells_agree psegsS m m' _ _ HL).
      intros i Hi. cbn in Hi.
      destruct (HTLS (LB ++ LBL) (bv_unsigned sp) (Z.of_nat i) ltac:(lia)) as [Hcl Hxs].
      refine (proj1 (HRC (LB ++ LBL) (bv_unsigned sp) _ m m' _ HRP _ Hcl _)); [lia|].
      intros [HXa | HXs]; [exact (HXT (Z.of_nat i) ltac:(lia) HXa) | exact (Hxs HXs)]. }
    split.
    - refine (conj HRH' (conj HLR' (conj HND' (conj HRA' (conj HSPB (conj _ (conj _ (conj HSCH' (conj HATOP HBRK'))))))))).
      + refine (conj HSC' (conj HSTK' (conj _ (conj HMI' (conj _ HTP164))))); lia.
      + refine (conj HERR' (conj _ HEW2)). lia.
    - refine (conj eq_refl (conj HSP16 (conj Hra2 (conj HFRM' (conj HB47 (conj HPRE' (conj HLOC'
               (conj _ (conj _ (conj HANT2 (conj _ HIDS'))))))))))).
      + rewrite HS32'. exact HS32.
      + lia.
      + rewrite HCFG'. exact HCFG.
  Qed.
End GzCallPreNext.



Section GzDpostSeqWf.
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
  #[local] Abbreviation dpre := (GzCallP.gz_dpre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS).
  #[local] Abbreviation dpost := (GzCallP.gz_dpost psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).

   
  Definition GZ_RPRES_SHIFT : Prop :=
    forall (LB : list block) (lo spk sp : Z) (X X' : Z -> Prop) (m m' : mem), ATOP <= lo -> lo <= spk <= sp ->
      (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) -> rpresS LB spk X m m' ->
      (forall a, X a -> X' a \/ (spk <= a < sp)) -> rpresS LB sp X' m m'.
  Definition GZ_RHEAP_TLS : Prop :=
    forall st LB m a, RHEAP st LB m -> GzCallP.gz_in_blks LB a ->
      ~ (bv_unsigned (Z_to_bv 64 RATPS) - 48 <= a < bv_unsigned (Z_to_bv 64 RATPS) - 40).
  Definition GZ_TLS_BELOW : Prop := bv_unsigned (Z_to_bv 64 RATPS) - 40 <= ATOP.

   
  Definition gz_dpost_seq_wf_stmt : Prop :=
    GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP -> GzCallP.GZ_RHEAP_BELOW RHEAP -> GzCallP.GZ_RPRES_X psegsS rpresS ->
    GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS -> GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp ->
    GzCallP.GZ_SCHED_BELOW sched_fp -> GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS ->
    GZ_RPRES_TRANS rpresS -> GZ_RPRES_WEAKEN rpresS -> GZ_RPRES_SHIFT ->
    forall (D : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (sp sp_k tp : word) (lo B : Z)
           (m1 m2 m' : mem) (Xk X : Z -> Prop) (st' : PState) (d' : DS) (LBL' : list block),
      dpre D m st d LB LBL sp tp lo B -> tp = Z_to_bv 64 RATPS ->
      bv_unsigned sp - D <= bv_unsigned sp_k <= bv_unsigned sp ->
      (forall x : word, ~ (bv_unsigned sp_k <= bv_unsigned x < bv_unsigned sp) -> ~ X (bv_unsigned x) -> m1 x = m x) ->
      Frame.wmono psegsS m m1 ->
      dpost sp_k tp LB LBL Xk lo m1 st' d' m2 LBL' B ->
      (forall x : word, ~ (bv_unsigned sp_k <= bv_unsigned x < bv_unsigned sp) ->
         ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL') (bv_unsigned x)) -> m' x = m2 x) ->
      Frame.wmono psegsS m2 m' ->
      mem_inv psegsS m' -> stk psegsS m' (bv_unsigned sp_k) (bv_unsigned sp) ->
      (forall a, Xk a -> X a \/ (bv_unsigned sp_k <= a < bv_unsigned sp)) ->
      dpost sp tp LB LBL X lo m st' d' m' LBL' B.

  Definition gz_call_post_seq_wf_stmt : Prop :=
    GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP -> GzCallP.GZ_RHEAP_BELOW RHEAP -> GzCallP.GZ_RPRES_X psegsS rpresS ->
    GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS -> GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp ->
    GzCallP.GZ_SCHED_BELOW sched_fp -> GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS ->
    GZ_RPRES_TRANS rpresS -> GZ_RPRES_WEAKEN rpresS -> GZ_RPRES_SHIFT ->
    forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp sp_k tp : word) (fc fc' : bv 32)
           (lo B : Z) (m1 m2 m' : mem) (Xk X : Z -> Prop) (st' : PState) (d' : DS) (LBL' : list block),
      cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
      bv_unsigned sp - D <= bv_unsigned sp_k <= bv_unsigned sp ->
      (forall x : word, ~ (bv_unsigned sp_k <= bv_unsigned x < bv_unsigned sp) -> ~ X (bv_unsigned x) -> m1 x = m x) ->
      Frame.wmono psegsS m m1 ->
      cpost sp_k tp LB LBL Xk lo m1 st' d' m2 LBL' fc' B ->
      (forall x : word, ~ (bv_unsigned sp_k <= bv_unsigned x < bv_unsigned sp) ->
         ~ (X (bv_unsigned x) /\ GzCallP.gz_in_blks (LB ++ LBL') (bv_unsigned x)) -> m' x = m2 x) ->
      Frame.wmono psegsS m2 m' ->
      mem_inv psegsS m' -> stk psegsS m' (bv_unsigned sp_k) (bv_unsigned sp) ->
      (forall a, Xk a -> X a \/ (bv_unsigned sp_k <= a < bv_unsigned sp)) ->
      cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B.

   
  Definition gz_tls_off_X_stmt : Prop :=
    GZ_RHEAP_TLS -> forall (st : PState) (LB : list block) (m : mem) (X : Z -> Prop), RHEAP st LB m ->
      (forall a, X a -> GzCallP.gz_in_blks LB a) -> forall i, 0 <= i < 8 -> ~ X (bv_unsigned (Z_to_bv 64 RATPS) - 48 + i).

   
  Definition gz_call_pre_push_stmt : Prop :=
    GzCallP.GZ_RHEAP_FRAME psegsS RHEAP -> GzCallP.GZ_RAUXV_FRAME psegsS rauxv_okS ->
    GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp -> GzCallP.GZ_SCHED_BELOW sched_fp ->
    GzCallP.GZ_PRELRO_FRAME psegsS prelro0S -> GZ_TLS_BELOW ->
    forall (D TICKS D' TICKS' : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (ra ra' sp tp : word)
      (fc : bv 32) (q lo B : Z),
      cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
      0 <= D' -> bv_unsigned sp - D <= q - D' -> q <= bv_unsigned sp -> lo <= q -> (bv_unsigned sp - q) mod 16 = 0 ->
      TICKS' <= TICKS -> bv_unsigned ra' mod 2 = 0 ->
      Frame.munch [(q, bv_unsigned sp)] m m1 -> Frame.wmono psegsS m m1 -> mem_inv psegsS m1 -> stk psegsS m1 lo q ->
      cpre D' TICKS' m1 st d LB LBL ra' (Z_to_bv 64 q) tp fc lo B.

  Lemma gz_dpost_seq_wf : gz_dpost_seq_wf_stmt.
  Proof.
    intros RHH RHB RPX RXH SCF SCB APX RTR RWK SHF D m st d LB LBL sp sp_k tp lo B m1 m2 m' Xk X st' d' LBL'
      PRE TP SPK MU1 WM1 POST MU2 WM2 MI' STK' XS.
    destruct PRE as (RH & _ & _ & _ & SPB & SYP & ERP & _ & ATL & _).
    destruct SYP as (_ & _ & LOD & _ & SYA & _).
    destruct ERP as (_ & ERA & _).
    destruct POST as (_ & STK2 & RX2 & RH2 & LR2 & RP2 & SC2 & EC2 & SR2 & KP2).
    assert (ATK : ATOP <= bv_unsigned sp_k) by lia.
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (RHB _ _ _ _ RH Hk)))).
    assert (NB2 : forall a, GzCallP.gz_in_blks (LB ++ LBL') a -> a < ATOP).
    { intros a (k & Hk & Ha). pose proof (RHB _ _ _ _ RH2 Hk). lia. }
    assert (AP2 : forall a, GzCallP.gz_in_blks (LB ++ LBL') a -> ~ GzCallP.gz_xsys SYS_B sched_fp tp a).
    { intros a Ha. rewrite TP. exact (APX _ _ _ a RH2 Ha). }
    assert (MAG : DrvAgree.magree psegsS
                    (fun a => ~ (bv_unsigned sp_k <= a < bv_unsigned sp) /\ ~ GzCallP.gz_in_blks (LB ++ LBL') a) m2 m').
    { intros a Ha [P1 P2]. split; [| apply WM2].
      apply MU2; rewrite wa_unsigned by lia; [exact P1| intros [_ H]; exact (P2 H)]. }
    split; [exact MI'|].
    split.
    { apply (Frame.stk_merge psegsS m' lo (bv_unsigned sp_k) (bv_unsigned sp)); [| exact STK'| ].
      - destruct STK2 as (S0 & S1 & S2). split; [lia|]. split; [lia|]. intros a Ha.
        destruct (S2 a Ha) as [Hw (b & Hb)]. split; [apply WM2; exact Hw|]. exists b. unfold mrd in *.
        rewrite MU2; [exact Hb| rewrite wa_unsigned by lia; lia|].
        rewrite wa_unsigned by lia. intros [_ HB]. pose proof (NB2 _ HB). lia.
      - destruct STK2 as (S0 & _). lia. }
    split.
    { apply (RXH st' (LB ++ LBL') m2 m' B RX2 RH2 WM2). intros x [[Hx Hnb]|Hx].
      - apply MU2; [lia| intros [_ H]; exact (Hnb H)].
      - apply MU2; [lia| intros [_ H]; pose proof (NB2 _ H); lia]. }
    split.
    { apply (RHH st' (LB ++ LBL') m2 m' RH2 WM2). intros x Hx Hnb. apply MU2; [lia| intros [_ H]; exact (Hnb H)]. }
    split; [exact LR2|].
    split.
    { apply (RTR _ _ _ m m1 m').
      - apply (RPX (LB ++ LBL) (bv_unsigned sp_k) (bv_unsigned sp) _ m m1 ATK BLW WM1).
        intros x H1 H2. apply MU1; [exact H1| intros Hx; apply H2; left; exact Hx].
      - apply (RTR _ _ _ m1 m2 m').
        +  
          apply (SHF (LB ++ LBL) lo (bv_unsigned sp_k) (bv_unsigned sp) _ _ m1 m2 ATL ltac:(lia) BLW RP2).
          intros a [Ha|Ha].
          * destruct (XS a Ha) as [Hx|Hf]; [left; left; exact Hx| right; exact Hf].
          * left; right; exact Ha.
        + apply (RPX (LB ++ LBL) (bv_unsigned sp_k) (bv_unsigned sp) _ m2 m' ATK BLW WM2).
          intros x H1 H2. apply MU2; [exact H1| intros [Hx _]; apply H2; left; exact Hx]. }
    split.
    { apply (SysCellsP.sys_cells_magree psegsS SYS_B _ m2 m' _ MAG); [| exact SC2].
      intros a Ha. split; [lia|]. intros HB. apply (AP2 a HB). unfold GzCallP.gz_xsys. left. exact Ha. }
    split.
    { apply (DrvAgree.rw_cells_magree psegsS _ m2 m' _ _ MAG EC2).
      intros a Ha. cbn [cells_size csize] in Ha. split; [lia|].
      intros HB. apply (AP2 a HB). unfold GzCallP.gz_xsys. right. left. lia. }
    split.
    { apply (SCF m2 m' d' SR2 WM2). intros x Hx. pose proof (SCB _ Hx).
      apply MU2; [lia| intros [_ HB]; apply (AP2 _ HB); unfold GzCallP.gz_xsys; right; right; exact Hx]. }
     
    intros k Hk. destruct (KP2 k Hk) as [H|H]; [left; exact H|]. right. intros a Ha.
    destruct (XS a (H a Ha)) as [Hx|Hf]; [exact Hx|]. exfalso.
    pose proof (BLW k ltac:(apply in_or_app; right; exact Hk)). lia.
  Qed.

  Lemma gz_call_post_seq_wf : gz_call_post_seq_wf_stmt.
  Proof.
    intros RHH RHB RPX RXH SCF SCB APX RTR RWK SHF D TICKS m st d LB LBL ra sp sp_k tp fc fc' lo B m1 m2 m' Xk X st' d'
      LBL' [PRE XPRE] SPK MU1 WM1 (POST & XP & ND & IDS) MU2 WM2 MI' STK' XS.
    split; [| exact (conj XP (conj ND IDS))].
    destruct XPRE as (TP & _).
    exact (gz_dpost_seq_wf RHH RHB RPX RXH SCF SCB APX RTR RWK SHF D m st d LB LBL sp sp_k tp lo B m1 m2 m' Xk X st' d'
             LBL' PRE TP SPK MU1 WM1 POST MU2 WM2 MI' STK' XS).
  Qed.

  Lemma gz_tls_off_X : gz_tls_off_X_stmt.
  Proof. intros HT st LB m X HR HX i Hi HXa. apply (HT st LB m _ HR (HX _ HXa)). lia. Qed.

  

  Lemma gzpn_locale_below : GZ_TLS_BELOW -> forall m m1 : mem,
    GzCallP.gz_locale_ok psegsS m (Z_to_bv 64 RATPS) -> (forall x : word, bv_unsigned x < ATOP -> m1 x = m x) ->
    GzCallP.gz_locale_ok psegsS m1 (Z_to_bv 64 RATPS).
  Proof.
    intros TB m m1 (H48 & L & c & HL & Hc & Hrom) BEL. unfold GZ_TLS_BELOW in TB.
    split; [exact H48|].
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_at_bound _ _ _ _ Hc) as [HcA HcB].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize] in HcB.
    destruct (gzpn_ro_c8_rom psegsS m1 (bv_unsigned L + 40) ltac:(lia) ltac:(lia) Hrom) as [c' Hc'].
    exists L, c'. split; [|split; [exact Hc'|exact Hrom]].
    apply (gzpn_ro_cells_agree psegsS m m1 _ _ HL). intros i Hi. cbn in Hi.
    pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 RATPS)) as Htp. change (bv_modulus 64) with (2 ^ 64) in Htp.
    apply BEL. rewrite wa_unsigned by lia. lia.
  Qed.

  Lemma gz_call_pre_push : gz_call_pre_push_stmt.
  Proof.
    intros L1 L4 L5 L6 PRF TB D TICKS D' TICKS' m m1 st d LB LBL ra ra' sp tp fc q lo B Hpre D0 DQ QS LOQ AL TK RA MU WM MI ST.
    destruct Hpre as (Hd & Hx).
    destruct Hd as (HR & HL & HND & HAUX & HSB & (HSC & HSTK & HLO & HMI & HSYS & HTP) & (HE & HEW & HES) & HSCH & HATOP
                    & HBRK).
    destruct Hx as (HTPR & HSPA & HRA & HFRM & HB47 & HPR & HLOC & HS32 & HAL0 & HALT & HCFG & HIDS).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2 ^ 64) in SPR.
    pose proof (@ATOP_lo rc) as A0.
    assert (UQ : bv_unsigned (Z_to_bv 64 q) = q).
    { rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?x) with (x mod 2 ^ 64). apply Z.mod_small. lia. }
    assert (BELOW : forall x : word, bv_unsigned x < ATOP -> m1 x = m x).
    { intros x Hx. apply MU. cbn [Lib.Frame.outside]. split; [lia | exact I]. }
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre, TrampSysStmt.sys_pre, TrampSysStmt.errno_pre.
    rewrite !UQ.
    split; [split |].
    - exact (L1 st (LB ++ LBL) m m1 HR WM BELOW).
    - split; [exact HL |]. split; [exact HND |].
      split.
      { apply (L4 m m1 B HAUX WM). intros x [Hx | Hx]; [apply BELOW; exact Hx |].
        apply MU. cbn [Lib.Frame.outside]. split; [lia | exact I]. }
      split; [lia |].
      split.
      { split.
        { eapply SysCellsP.sys_cells_magree; [eapply DrvAgree.magree_of_munch; [exact MU | exact WM] | | exact HSC].
          intros a Ha. cbn [Lib.Frame.outside]. split; [lia | exact I]. }
        split; [exact ST |]. split; [lia |]. split; [exact MI |]. split; [lia | exact HTP]. }
      split.
      { split; [| split; [lia | exact HES]].
        eapply Lib.Frame.rw_cells_transport; [exact HE | exact MU | exact WM |].
        cbn [Lib.Frame.disjoint_from cells_size csize]. split; [lia | exact I]. }
      split.
      { apply (L5 m m1 d HSCH WM). intros x Hx. apply BELOW. destruct (L6 _ Hx). lia. }
      split; [exact HATOP | exact HBRK].
    - split; [exact HTPR |].
      split.
      { replace q with (bv_unsigned sp - (bv_unsigned sp - q)) by lia. rewrite Zminus_mod, HSPA, AL. reflexivity. }
      split; [exact RA |]. split; [exact HFRM |]. split; [exact HB47 |].
      split; [exact (PRF m m1 HPR WM BELOW) |].
      split; [subst tp; exact (gzpn_locale_below TB m m1 HLOC BELOW) |].
      split; [exact HS32 |]. split; [exact HAL0 |]. split; [lia |]. split; [exact HCFG | exact HIDS].
  Qed.
End GzDpostSeqWf.
