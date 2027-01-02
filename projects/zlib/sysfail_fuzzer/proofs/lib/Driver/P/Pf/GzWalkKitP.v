(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzCallP.
Import ListNotations.
Open Scope Z_scope.

Module TS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.
Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzWalkKit.
  Context {rc : runConstT}.
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.

   
  Lemma gzk_write_pre : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z),
    GC.gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL ra sp tp fc lo B ->
    TS.WRITE_DEPTH <= D ->
    TS.sys_cells psegsS SYS_B m (DslZlibS.zt_sys (DState.d_t d))
    /\ rw_cells psegsS m (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))]
    /\ stk psegsS m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp - TS.WRITE_DEPTH /\ mem_inv psegsS m
    /\ (errno_addr tp + 4 <= bv_unsigned sp - TS.WRITE_DEPTH \/ bv_unsigned sp <= errno_addr tp)
    /\ (TS.SYS_END SYS_B <= bv_unsigned sp - TS.WRITE_DEPTH \/ bv_unsigned sp <= TS.PLAN_TAB SYS_B)
    /\ (TS.SYS_END SYS_B <= errno_addr tp \/ errno_addr tp + 4 <= TS.PLAN_TAB SYS_B)
    /\ 164 <= bv_unsigned tp.
  Proof.
    intros D TICKS m st d LB LBL ra sp tp fc lo B PRE HD.
    destruct PRE as [DP _]. unfold GC.gz_dpre in DP.
    destruct DP as (_ & _ & _ & _ & _ & SYP & ERP & _).
    unfold TS.sys_pre in SYP. unfold TS.errno_pre in ERP.
    destruct SYP as (SC & STK & LOD & MI & SYA & TP).
    destruct ERP as (EC & EA & ES).
    split; [exact SC|]. split; [exact EC|]. split; [exact STK|]. split; [lia|]. split; [exact MI|].
    split; [lia|]. split; [lia|]. split; [exact ES| exact TP].
  Qed.
End GzWalkKit.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.
Module ZK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZliftSKitP.

Section GzWalkKitLift.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.

   
  Lemma gzk_zlift_nolog : forall (segs : list Segment) (A : Type) (garb : Z -> Z -> Z)
      (m : ZH.gzhooks ZH.zgS -> ZIface.SM ZH.zgS A) (d : DState.dstate ptr DslZlibS.zt DslZlibS.zobj) (a : A) (g : ZH.zgS)
      (s : St) (Q : A * DState.dstate ptr DslZlibS.zt DslZlibS.zobj -> St -> machine_state -> Prop) (ms : machine_state),
    m (ZH.hooksS garb) (ZH.gs0 d) = Prog.MRet (a, g) -> ZH.gs_log g = [] ->
    evt segs (Q (a, ZK.zexit g d) s) ms ->
    implM segs (ZH.zliftS dmalloc dfree garb m d) s Q ms.
  Proof.
    intros segs A garb m d a g s Q ms RUN LOG E.
    apply (proj2 (@ZK.zliftS_unfold St ptr dmalloc dfree segs A garb m d a g s Q ms RUN)).
    rewrite LOG. cbn [rev].
    eapply (implMD_bind segs _ _ _ _ (fun p s2 ms2 => p = (tt, d) /\ s2 = s /\ ms2 = ms));
      [apply implMD_ret; apply evt_done; auto|].
    intros [] d' s' ms' (E1 & E1s & E1m). injection E1 as E1d. subst d' s' ms'.
    eapply (implMD_bind segs _ _ _ _ (fun p s2 ms2 => p = (tt, ZK.zexit g d) /\ s2 = s /\ ms2 = ms)).
    - apply implMD_modify. apply evt_done. auto.
    - intros [] d2 s2 ms2 (E2 & E2s & E2m). injection E2 as E2d. subst d2 s2 ms2. apply implMD_ret. exact E.
  Qed.
End GzWalkKitLift.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP GzDpostSeqP.
Module GDS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzDpostSeqP.
Module SCP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SysCellsP.
Module DRA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.
Module FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.
Module LM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.
Module LC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.

Section GzWalkKitGlue.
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

  #[local] Abbreviation cpre := (@GC.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GC.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

  Hypothesis GZ_RHEAP_FRAME : @GC.GZ_RHEAP_FRAME rc psegsS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GC.GZ_RAUXV_FRAME rc psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GC.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GC.GZ_PRELRO_FRAME rc psegsS prelro0S.
  Hypothesis TLSB0 : @GC.GZ_TLS_BELOW rc RATPS.

  Lemma gzk_TLSB : forall i, 0 <= i < 8 -> bv_unsigned (Z_to_bv 64 RATPS) - 48 + i < ATOP.
  Proof using TLSB0. intros i Hi. unfold GC.GZ_TLS_BELOW in TLSB0. lia. Qed.

   
  Lemma gzk_cpre_lower : forall (D TICKS k D' TICKS' : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra2 sp tp : word) (fc : bv 32) (lo B : Z),
    0 <= k -> 0 <= D' -> D' + k <= D -> TICKS' <= TICKS ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    (forall x : word, (bv_unsigned x < bv_unsigned sp - k \/ bv_unsigned sp <= bv_unsigned x) -> m1 x = m x) ->
    DRA.magree psegsS (fun a => a < bv_unsigned sp - k \/ bv_unsigned sp <= a) m m1 ->
    FR.wmono psegsS m m1 -> mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp - k) ->
    (bv_unsigned sp - k) mod 16 = 0 -> bv_unsigned ra2 mod 2 = 0 ->
    cpre D' TICKS' m1 st d LB LBL ra2 (Z_to_bv 64 (bv_unsigned sp - k)) tp fc lo B.
  Proof using GZ_PRELRO_FRAME GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_SCHED_BELOW GZ_SCHED_FRAME TLSB0.
    intros D TICKS k D' TICKS' m m1 st d LB LBL ra ra2 sp tp fc lo B Hk HD' HDk HT Hpre Uq MA WM MI1 ST1 S16 RA2.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct HERRP as (HERR & HEAP1 & HEAP2).
    destruct Hxpre as (HTPe & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (HA0 : 0 <= ATOP) by (pose proof (@ATOP_lo rc); lia).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - k)) = bv_unsigned sp - k) by (rewrite unsigned_lit by lia; reflexivity).
    unfold GC.gz_call_pre, GC.gz_dpre, GC.gz_xpre. rewrite USP.
    split; [split|].
    - apply (GZ_RHEAP_FRAME st (LB ++ LBL) m m1 HR WM). intros x Hx. apply Uq. lia.
    - split; [exact HL|]. split; [exact HND|].
      split; [apply (GZ_RAUXV_FRAME m m1 B HAUX WM); intros x Hx; apply Uq; lia|].
      split; [lia|].
      split.
      { unfold TS.sys_pre. rewrite USP.
        split; [apply (SCP.sys_cells_magree psegsS SYS_B _ m m1 _ MA); [| exact HSYS];
                intros a Ha; unfold TS.PLAN_TAB, TS.SYS_END in *; lia|].
        split; [exact ST1|]. split; [lia|]. split; [exact MI1|]. split; [lia| exact HTP]. }
      split.
      { unfold TS.errno_pre. rewrite USP.
        split; [apply (DRA.rw_cells_magree psegsS _ m m1 _ _ MA HERR); cbn [cells_size csize]; intros a Ha; lia|].
        split; lia. }
      split; [apply (GZ_SCHED_FRAME m m1 d HSCH WM); intros x Hx; apply Uq; pose proof (GZ_SCHED_BELOW _ Hx); lia|].
      split; [exact HATOP| exact HBRK].
    - split; [exact HTPe|]. split; [exact S16|]. split; [exact RA2|]. split; [exact HFRM|]. split; [exact HB47|].
      split; [apply (GZ_PRELRO_FRAME m m1 HPRL WM); intros x Hx; apply Uq; lia|].
      split.
      { destruct HLOC as (H48 & L & c & RL & RC & ROM). split; [exact H48|].
        destruct RC as (RCw & RC0 & RC8 & _).
        rewrite (LC.cells_bytes_length [C8 c] RCw) in RC8.
        cbn [cells_size csize] in RC8.
        destruct (GDS.gzpn_ro_c8_rom psegsS m1 (bv_unsigned L + 40) ltac:(lia) ltac:(lia) ROM) as [c' RC'].
        exists L, c'. split; [| split; [exact RC'| exact ROM]].
        apply (GDS.gzpn_ro_cells_agree psegsS m m1 (bv_unsigned tp - 48) [C8 L] RL).
        intros i Hi. cbn [cells_size csize] in Hi. apply Uq.
        pose proof (gzk_TLSB (Z.of_nat i) ltac:(lia)) as TB. rewrite <- HTPe in TB.
        rewrite LM.wa_unsigned by lia. lia. }
      split; [exact HS32|]. split; [exact HAN|]. split; [lia|]. split; [exact HCFG| exact HIDS].
  Qed.

  Hypothesis GZ_RPRES_STK : @GC.GZ_RPRES_STK rc psegsS rpresS.
  Hypothesis GZ_RPRES_TRANS : GDS.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GDS.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GDS.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT psegsS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GC.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.

   
  Lemma gzk_magree_of_rpres : forall LB sp X m m', rpresS LB sp X m m' ->
    DRA.magree psegsS (fun a => rclientS LB sp a /\ ~ X a) m m'.
  Proof using GZ_RPRES_CLIENT. intros LB sp X m m' RP a Ha [Hc Hx]. exact (GZ_RPRES_CLIENT LB sp X m m' a RP Ha Hc Hx). Qed.

  Hypothesis GZ_RPRES_BLK : GC.GZ_RPRES_BLK psegsS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GC.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.

   
  Lemma gzk_keep_frame : forall (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem) (st2 : PState)
      (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B S : Z) (cs : list cell),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> bv_unsigned sp' = S ->
    (forall a, S <= a < S + Z.of_nat (cells_size cs) -> ~ X a /\ ~ GC.gz_xsys SYS_B sched_fp tp a) ->
    rw_cells psegsS m1 S cs -> rw_cells psegsS m2 S cs.
  Proof using GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT.
    intros LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B S cs ((_ & _ & _ & _ & _ & RP & _) & _) HS HX C.
    apply (DRA.rw_cells_magree psegsS _ m1 m2 S cs (gzk_magree_of_rpres _ _ _ _ _ RP) C).
    intros a Ha. rewrite HS. split; [apply GZ_RCLIENT_ABOVE; lia|].
    intros [H|H]; [exact (proj1 (HX a Ha) H)| exact (proj2 (HX a Ha) H)].
  Qed.

   
  Lemma gzk_keep_blk : forall (st : PState) (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B A : Z) (cs : list cell),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> RHEAP st (LB ++ LBL) m1 -> tp = Z_to_bv 64 RATPS ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GC.gz_in_blks (LB ++ LBL) a /\ ~ X a) ->
    rw_cells psegsS m1 A cs -> rw_cells psegsS m2 A cs.
  Proof using GZ_HEAP_APART_XSYS GZ_RPRES_BLK.
    intros st LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B A cs ((_ & _ & _ & _ & _ & RP & _) & _) RH HTP HX C.
    apply (DRA.rw_cells_magree psegsS (fun a => GC.gz_in_blks (LB ++ LBL) a /\ ~ X a) m1 m2 A cs); [| exact C| exact HX].
    intros a Ha [Hb Hx]. apply (GZ_RPRES_BLK _ _ _ m1 m2 a RP Ha Hb).
    intros [H|H]; [exact (Hx H)|]. subst tp. exact (GZ_HEAP_APART_XSYS st _ m1 a RH Hb H).
  Qed.

  Hypothesis GZ_RHEAP_DISJ : @GC.GZ_RHEAP_DISJ RHEAP.
   
  Lemma gzk_blk_disj : forall st LB m k1 k2, RHEAP st LB m -> In k1 LB -> In k2 LB -> blk_id k1 <> blk_id k2 ->
    forall a, blk_addr k1 <= a < blk_addr k1 + blk_size k1 -> ~ (blk_addr k2 <= a < blk_addr k2 + blk_size k2).
  Proof using GZ_RHEAP_DISJ. intros st LB m k1 k2 HR I1 I2 NE a H1 H2. destruct (GZ_RHEAP_DISJ st LB m k1 k2 HR I1 I2 NE); lia. Qed.

   
  Lemma gzk_frame_not_xsys : forall (D TICKS k : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp tp : word) (fc : bv 32) (lo B : Z), 0 <= k <= D ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    forall a, bv_unsigned sp - k <= a < bv_unsigned sp -> ~ GC.gz_xsys SYS_B sched_fp tp a.
  Proof using GZ_SCHED_BELOW.
    intros D TICKS k m st d LB LBL ra sp tp fc lo B HD
      ((_ & _ & _ & _ & _ & (_ & _ & LOD & _ & SAP & _) & (_ & EAP & _) & _ & HATOP & _) & _) a Ha.
    pose proof (@ATOP_lo rc) as HA0. unfold GC.gz_xsys, TS.PLAN_TAB, TS.SYS_END in *.
    intros [H|[H|H]]; [lia| lia|]. pose proof (GZ_SCHED_BELOW _ H). lia.
  Qed.

  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.
  Lemma gzk_RHEAP_TLS : forall st LB m i, RHEAP st LB m -> 0 <= i < 8 ->
    ~ GC.gz_in_blks LB (bv_unsigned (Z_to_bv 64 RATPS) - 48 + i).
  Proof using GZ_RHEAP_TLS0. intros st LB m i HR Hi HB. exact (GZ_RHEAP_TLS0 st LB m _ HR HB ltac:(lia)). Qed.

   
  Lemma gzk_tls_ok : forall (st : PState) (LB : list block) (m : mem) (tp : word) (X : Z -> Prop),
    RHEAP st LB m -> tp = Z_to_bv 64 RATPS -> (forall a, X a -> GC.gz_in_blks LB a) ->
    forall i, 0 <= i < 8 -> ~ X (bv_unsigned tp - 48 + i).
  Proof using GZ_RHEAP_TLS0. intros st LB m tp X HR HTP XB i Hi HX. subst tp. exact (gzk_RHEAP_TLS st LB m i HR Hi (XB _ HX)). Qed.

  

  Lemma gzk_pre_k : forall (STACK TICKS D' TICKS' k : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra RA2 sp tp : word) (fc : bv 32) (lo B : Z) (X1 : Z -> Prop) (st1 : PState) (d1 : DS) (m1 : mem)
      (LBL1 : list block) (fc1 : bv 32),
    0 <= k -> k mod 16 = 0 -> 0 <= D' -> D' + k <= STACK -> TICKS' <= TICKS ->
    cpre STACK TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    (forall a, X1 a -> GC.gz_in_blks (LB ++ LBL) a) ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d1 = DState.d_alloc_n d ->
    stk psegsS m1 lo (bv_unsigned sp - k) -> bv_unsigned RA2 mod 2 = 0 ->
    cpre D' TICKS' m1 st1 d1 LB LBL1 RA2 (Z_to_bv 64 (bv_unsigned sp - k)) tp fc1 lo B.
  Proof using GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_RHEAP_TLS0 GZ_RPRES_CLIENT GZ_SCHED_BELOW GZ_SCHED_FRAME GZ_TLS_CLIENT TLSB0.
    intros STACK TICKS D' TICKS' k m st d LB LBL ra RA2 sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 Hk Hk16 HD0 HD1 HT PRE P1 X1B
      S1 C1 A1 STK RA2E.
    pose proof PRE as PRE'. destruct PRE' as ((HR & _) & (HTP & HSP16 & HRA & _ & _ & _ & _ & _ & _ & HAT & _)).
    assert (X1T : forall i, 0 <= i < 8 -> ~ X1 (bv_unsigned tp - 48 + i)).
    { intros i Hi HX. pose proof (X1B _ HX) as HB. subst tp. exact (gzk_RHEAP_TLS st _ m i HR Hi HB). }
    pose proof (GDS.gz_call_pre_next psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                  STACK TICKS STACK TICKS m st d LB LBL ra ra sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 PRE P1 X1B X1T
                  ltac:(lia) HRA S1 C1 ltac:(lia) ltac:(lia)) as PRE1.
    destruct P1 as ((MI1 & _) & _).
    assert (S16 : (bv_unsigned sp - k) mod 16 = 0) by (rewrite Zminus_mod, HSP16, Hk16; reflexivity).
    apply (gzk_cpre_lower STACK TICKS k D' TICKS' m1 m1 st1 d1 LB LBL1 ra RA2 sp tp fc1 lo B);
      [exact Hk| exact HD0| lia| exact HT| exact PRE1| intros x _; reflexivity|
       intros a Ha _; split; [reflexivity| exact (fun H => H)]| apply FR.wmono_refl| exact MI1| exact STK| exact S16| exact RA2E].
  Qed.

  Hypothesis GZ_RHEAP_TSYS : GC.GZ_RHEAP_TSYS psegsS SYS_B RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GC.GZ_RAUXV_TSYS psegsS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : @GC.GZ_RPRES_X rc psegsS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GC.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GC.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GC.GZ_TSYS_BELOW rc SYS_B RATPS.

  

  Lemma gzk_tsys_cpost : forall (Dw TICKS : Z) (m m' : mem) (st : PState) (d d' : DS) (LB LBL : list block)
      (ra sp' tp : word) (fc : bv 32) (lo B : Z),
    0 <= Dw -> cpre Dw TICKS m st d LB LBL ra sp' tp fc lo B ->
    FR.munch ([(bv_unsigned sp' - Dw, bv_unsigned sp'); (TS.PLAN_TAB SYS_B, TS.SYS_END SYS_B)] ++ [TS.errno_ivl tp]) m m' ->
    FR.wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned sp') ->
    TS.sys_cells psegsS SYS_B m' (DslZlibS.zt_sys (DState.d_t d')) ->
    rw_cells psegsS m' (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d')))] ->
    DState.d_blocks d' = DState.d_blocks d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d ->
    cpost sp' tp LB LBL (fun _ => False) lo m st d' m' LBL fc B.
  Proof using GZ_RAUXV_TSYS GZ_RHEAP_BELOW GZ_RHEAP_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_BELOW GZ_SCHED_DSTATE GZ_SCHED_FRAME GZ_TSYS_BELOW.
    intros Dw TICKS m m' st d d' LB LBL ra sp' tp fc lo B HDw PRE MU WM MI' ST' SC' EC' DB DS' DA DC.
    destruct PRE as ((HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK) &
                     (HTP & _ & _ & HFRM & _ & _ & _ & _ & _ & _ & _ & HIDS)).
    destruct HSYSP as (_ & _ & LOD & _ & SAP & _). destruct HERRP as (_ & EAP & EAP2).
    pose proof (@ATOP_lo rc) as HA0.
    assert (OUT : forall x : word, ~ (bv_unsigned sp' - Dw <= bv_unsigned x < bv_unsigned sp') ->
                    ~ GC.gz_tsys SYS_B tp (bv_unsigned x) -> m' x = m x).
    { intros x H1 H2. apply MU. cbn [FR.outside TS.errno_ivl app fst snd].
      unfold GC.gz_tsys in H2. repeat split; try lia; try exact I. }
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HR Hk)))).
    unfold GC.gz_call_post, GC.gz_dpost, GC.gz_xpost. rewrite DB, DA.
    split; [split|].
    - exact MI'.
    - split; [exact ST'|].
      split.
      { apply (GZ_RAUXV_TSYS st (LB ++ LBL) m m' B HAUX HR WM). intros x [(Hx & _ & Ht)|Hx]; [apply OUT; [lia| subst tp; exact Ht]|].
        apply OUT; [lia|]. subst tp. intros Ht. pose proof (GZ_TSYS_BELOW _ Ht). lia. }
      split.
      { apply (GZ_RHEAP_TSYS st (LB ++ LBL) m m' HR WM). intros x Hx _ Ht. apply OUT; [lia| subst tp; exact Ht]. }
      split; [exact HL|].
      split.
      { apply (GZ_RPRES_X (LB ++ LBL) lo (bv_unsigned sp') _ m m' HATOP BLW WM).
        intros x Hx HX. apply OUT; [lia|]. intros Ht. apply HX. right. unfold GC.gz_xsys, GC.gz_tsys in *.
        destruct Ht as [Ht|Ht]; [left; exact Ht| right; left; exact Ht]. }
      split; [exact SC'|]. split; [exact EC'|].
      split.
      { apply (GZ_SCHED_DSTATE m' d d'); [| exact DS'| exact DA| exact DC].
        apply (GZ_SCHED_FRAME m m' d HSCH WM). intros x Hx. apply OUT.
        - pose proof (GZ_SCHED_BELOW _ Hx). lia.
        - subst tp. exact (GZ_SCHED_APART_TSYS _ Hx). }
      intros k Hk. left. exact Hk.
    - split; [exact (conj HFRM HBRK)|]. split; [exact HND| exact HIDS].
  Qed.

  

  Lemma gzk_store_cpost : forall (sp tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m : mem) (st : PState)
      (d1 : DS) (m1 : mem) (LBL1 : list block) (fc : bv 32) (B : Z) (d2 : DS) (m2 : mem),
    cpost sp tp LB LBL X lo m st d1 m1 LBL1 fc B ->
    tp = Z_to_bv 64 RATPS -> ATOP <= lo -> lo <= bv_unsigned sp -> bv_unsigned sp <= B ->
    (forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP) ->
    FR.wmono psegsS m1 m2 -> mem_inv psegsS m2 -> stk psegsS m2 lo (bv_unsigned sp) ->
    (forall x : word, ~ (lo <= bv_unsigned x < bv_unsigned sp) ->
       ~ (X (bv_unsigned x) /\ GC.gz_in_blks (LB ++ LBL1) (bv_unsigned x)) ->
       ~ GC.gz_tsys SYS_B tp (bv_unsigned x) -> m2 x = m1 x) ->
    TS.sys_cells psegsS SYS_B m2 (DslZlibS.zt_sys (DState.d_t d2)) ->
    rw_cells psegsS m2 (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d2)))] ->
    DState.d_blocks d2 = DState.d_blocks d1 -> DState.d_sched32 d2 = DState.d_sched32 d1 ->
    DState.d_alloc_n d2 = DState.d_alloc_n d1 -> DState.d_cfg d2 = DState.d_cfg d1 ->
    cpost sp tp LB LBL X lo m st d2 m2 LBL1 fc B.
  Proof using GZ_HEAP_APART_XSYS GZ_RAUXV_TSYS GZ_RHEAP_BELOW GZ_RHEAP_TSYS GZ_RPRES_TRANS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_BELOW GZ_SCHED_DSTATE GZ_SCHED_FRAME GZ_TSYS_BELOW.
    intros sp tp LB LBL X lo m st d1 m1 LBL1 fc B d2 m2
      ((MI & ST & RA & RH & LR & RP & SC & EC & SR & LS) & XP & ND & IDS) HTP HAL HLS HSB BLW WMo MI2 ST2 CH SC2 EC2
      DB DS' DA DC.
    pose proof (@ATOP_lo rc) as HA0.
    unfold GC.gz_call_post, GC.gz_dpost. rewrite DB, DA.
    split; [split|].
    - exact MI2.
    - split; [exact ST2|].
      split.
      { apply (GZ_RAUXV_TSYS st (LB ++ LBL1) m1 m2 B RA RH WMo). intros x [(Hx & Hn & Ht)|Hx].
        - apply CH; [lia| intros [_ Hb]; exact (Hn Hb)| subst tp; exact Ht].
        - apply CH; [lia|..].
          + intros [_ (k & Hk & Hr)].
            pose proof (proj2 (proj2 (GZ_RHEAP_BELOW st (LB ++ LBL1) m1 k RH Hk))). lia.
          + subst tp. intros Ht. pose proof (GZ_TSYS_BELOW _ Ht). lia. }
      split.
      { apply (GZ_RHEAP_TSYS st (LB ++ LBL1) m1 m2 RH WMo). intros x Hx Hn Ht.
        apply CH; [lia| intros [_ Hb]; exact (Hn Hb)| subst tp; exact Ht]. }
      split; [exact LR|].
      split.
      { apply (GZ_RPRES_TRANS (LB ++ LBL) (bv_unsigned sp) _ m m1 m2 RP).
        apply (GZ_RPRES_X (LB ++ LBL) lo (bv_unsigned sp) _ m1 m2 HAL BLW WMo).
        intros x Hx HX. apply CH; [exact Hx| intros [H _]; exact (HX (or_introl H))|].
        intros Ht. apply HX. right. unfold GC.gz_xsys, GC.gz_tsys in *.
        destruct Ht as [Ht|Ht]; [left; exact Ht| right; left; exact Ht]. }
      split; [exact SC2|]. split; [exact EC2|].
      split.
      { apply (GZ_SCHED_DSTATE m2 d1 d2); [| exact DS'| exact DA| exact DC].
        apply (GZ_SCHED_FRAME m1 m2 d1 SR WMo). intros x Hx.
        pose proof (GZ_SCHED_BELOW _ Hx) as Hb.
        apply CH; [lia|..].
        - intros [_ Hl]. subst tp. apply (GZ_HEAP_APART_XSYS st (LB ++ LBL1) m1 _ RH Hl). right. right. exact Hx.
        - subst tp. exact (GZ_SCHED_APART_TSYS _ Hx). }
      exact LS.
    - split; [exact XP|]. split; [exact ND| exact IDS].
  Qed.

   
  Lemma gzk_inv_init : forall (D TICKS k : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) (m1 : mem),
    0 <= k <= D -> cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    FR.munch [(bv_unsigned sp - k, bv_unsigned sp)] m m1 -> FR.wmono psegsS m m1 -> mem_inv psegsS m1 ->
    stk psegsS m1 lo (bv_unsigned sp) ->
    cpost sp tp LB LBL (fun _ => False) lo m st d m1 LBL fc B.
  Proof using GZ_RAUXV_FRAME GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_STK GZ_SCHED_BELOW GZ_SCHED_FRAME.
    intros D TICKS k m st d LB LBL ra sp tp fc lo B m1 HD PRE MU WM MI ST.
    exact (GDS.gz_call_post_frame psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
             D TICKS m st d LB LBL ra sp tp fc lo B (bv_unsigned sp - k) m1 (fun _ => False) PRE ltac:(lia) MU WM MI ST).
  Qed.

   
  Lemma gzk_inv_extend : forall (D TICKS k : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) (X1 Xk : Z -> Prop) (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32),
    0 <= k <= D ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    (forall a, X1 a -> GC.gz_in_blks (LB ++ LBL) a) ->
    (forall i, 0 <= i < 8 -> ~ X1 (bv_unsigned tp - 48 + i)) ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d1 = DState.d_alloc_n d ->
    cpost (Z_to_bv 64 (bv_unsigned sp - k)) tp LB LBL1 Xk lo m1 st2 d2 m2 LBL2 fc2 B ->
    stk psegsS m2 (bv_unsigned sp - k) (bv_unsigned sp) ->
    cpost sp tp LB LBL (fun a => X1 a \/ Xk a) lo m st2 d2 m2 LBL2 fc2 B.
  Proof using GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_SCHED_BELOW GZ_SCHED_FRAME GZ_TLS_CLIENT.
    intros D TICKS k m st d LB LBL ra sp tp fc lo B X1 Xk st1 d1 m1 LBL1 fc1 st2 d2 m2 LBL2 fc2 HD PRE P1 X1B X1T S1 C1 A1 P2
      STK2.
    pose proof PRE as PRE'. destruct PRE' as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _) & _ & _ & HATOP & _) &
                                             (_ & _ & HRA & _ & _ & _ & _ & _ & _ & HAT & _ & _)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - k)) = bv_unsigned sp - k) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof (GDS.gz_call_pre_next psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                  D TICKS D TICKS m st d LB LBL ra ra sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 PRE P1 X1B X1T
                  ltac:(lia) HRA S1 C1 ltac:(lia) ltac:(lia)) as PRE1.
    pose proof P2 as P2'. destruct P2' as ((MI2 & _) & _).
    pose proof (GDS.gz_call_post_seq psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS
                  GZ_RPRES_WEAKEN D m1 st1 d1 LB LBL1 sp (Z_to_bv 64 (bv_unsigned sp - k)) tp lo B m1 m2 m2 Xk Xk st2 d2 LBL2
                  fc2 (proj1 PRE1) ltac:(rewrite USP; lia) (FR.munch_refl _ _) (FR.wmono_refl _ _) P2
                  (FR.munch_refl _ _) (FR.wmono_refl _ _) MI2 ltac:(rewrite USP; exact STK2) (fun a H => H)) as P2S.
    destruct P1 as (DP1 & _). destruct P2S as (DP2 & XP2).
    split; [| exact XP2].
    apply (GDS.gz_dpost_trans psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST sp tp LB LBL LBL1 LBL2 X1 Xk lo B m m1 m2 st1 st2 d1 d2 DP1 DP2).
    destruct DP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & KP1). exact KP1.
  Qed.

   
  Lemma gzk_cpost_weaken : forall (sp tp : word) (LB LBL : list block) (X X' : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z),
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B -> (forall a, X a -> X' a) ->
    cpost sp tp LB LBL X' lo m st' d' m' LBL' fc' B.
  Proof using GZ_RPRES_WEAKEN.
    intros sp tp LB LBL X X' lo m st' d' m' LBL' fc' B ((MI & ST & RA & RH & LR & RP & SC & EC & SR & LS) & XP) XX.
    assert (RP' : rpresS (LB ++ LBL) (bv_unsigned sp) (fun a => X' a \/ GC.gz_xsys SYS_B sched_fp tp a) m m').
    { apply (GZ_RPRES_WEAKEN _ _ _ _ _ _ _ _ RP); [lia| intros b Hb; exact Hb|].
      intros a [H|H]; [left; exact (XX a H)| right; exact H]. }
    assert (LS' : forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X' a)).
    { intros k Hk. destruct (LS k Hk) as [H|H]; [left; exact H| right; intros a Ha; exact (XX a (H a Ha))]. }
    exact (conj (conj MI (conj ST (conj RA (conj RH (conj LR (conj RP' (conj SC (conj EC (conj SR LS'))))))))) XP).
  Qed.
End GzWalkKitGlue.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Module MIP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.
Module GSP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.

Section GzWalkKitCells.
  Variable segs : list Segment.

  Lemma gzk_cells_split : forall (m : mem) (A : Z) (pre : list cell) (c : cell) (post : list cell),
    rw_cells segs m A (pre ++ c :: post) ->
    rw_cells segs m A pre /\ rw_cells segs m (A + Z.of_nat (cells_size pre)) [c]
    /\ rw_cells segs m (A + Z.of_nat (cells_size pre) + Z.of_nat (csize c)) post.
  Proof using.
    intros m A pre c post H.
    apply (proj1 (MIP.rw_cells_app segs m A pre (c :: post))) in H. destruct H as [H1 H2].
    apply (proj1 (MIP.rw_cells_app segs m _ [c] post)) in H2. destruct H2 as [H2 H3].
    cbn [cells_size] in H3. rewrite Nat.add_0_r in H3.
    split; [exact H1|]. split; [exact H2| exact H3].
  Qed.

  Lemma gzk_cells_join : forall (m : mem) (A : Z) (pre : list cell) (c : cell) (post : list cell),
    rw_cells segs m A pre -> rw_cells segs m (A + Z.of_nat (cells_size pre)) [c] ->
    rw_cells segs m (A + Z.of_nat (cells_size pre) + Z.of_nat (csize c)) post ->
    rw_cells segs m A (pre ++ c :: post).
  Proof using.
    intros m A pre c post H1 H2 H3.
    apply (proj2 (MIP.rw_cells_app segs m A pre (c :: post))). split; [exact H1|].
    apply (proj2 (MIP.rw_cells_app segs m _ [c] post)). split; [exact H2|].
    cbn [cells_size]. rewrite Nat.add_0_r. exact H3.
  Qed.

   
  Lemma gzk_cells_nth : forall (m : mem) (A : Z) (cs : list cell) (k : nat),
    rw_cells segs m A cs -> (k < length cs)%nat ->
    rw_cells segs m (A + Z.of_nat (cells_size (firstn k cs))) [nth k cs (CB 0 [])].
  Proof using.
    intros m A cs k H Hk.
    assert (E : cs = firstn k cs ++ nth k cs (CB 0 []) :: skipn (S k) cs).
    { clear H. revert k Hk. induction cs as [|c cs IH]; intros k Hk; [cbn in Hk; exfalso; lia|].
      destruct k as [|k]; [reflexivity|]. cbn [firstn nth skipn app]. f_equal. apply IH. cbn in Hk. lia. }
    rewrite E in H. exact (proj1 (proj2 (gzk_cells_split m A _ _ _ H))).
  Qed.

  

  Lemma gzk_cells_upd : forall (m m' : mem) (A : Z) (pre : list cell) (c c' : cell) (post : list cell),
    rw_cells segs m A (pre ++ c :: post) -> FR.wmono segs m m' ->
    (forall a, ~ (A + Z.of_nat (cells_size pre) <= a < A + Z.of_nat (cells_size pre) + Z.of_nat (csize c)) ->
       m' (wa a) = m (wa a)) ->
    rw_cells segs m' (A + Z.of_nat (cells_size pre)) [c'] -> csize c' = csize c ->
    rw_cells segs m' A (pre ++ c' :: post).
  Proof using.
    intros m m' A pre c c' post H WM AG HC SZ.
    destruct (gzk_cells_split m A pre c post H) as (H1 & _ & H3).
    apply gzk_cells_join; [| exact HC|].
    - apply (GSP.rw_cells_agree segs m m' A pre H1 WM). intros a Ha. apply AG. lia.
    - rewrite SZ. apply (GSP.rw_cells_agree segs m m' _ post H3 WM). intros a Ha. apply AG. lia.
  Qed.
End GzWalkKitCells.
