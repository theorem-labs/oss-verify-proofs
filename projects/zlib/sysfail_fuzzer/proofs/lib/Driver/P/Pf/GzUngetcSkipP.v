(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst
  InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzBoundS GzReadSkipNx GzReadSzPf GzEAKeepLoad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP AddrPS GzOpenS GzLoopAccP GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadPW2C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP GzUngetcRepP GzRdOpsRdUP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDpostSeqP SysCellsP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP GzUngetcSkipS GzUngetcSkipS2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RoLitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzMsgRoKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRclientLaws GzBmapLawsP GzGrantLaws.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcSkipFetchP GzUngetcSkipEofP.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Lemma inv_skip_have : forall g, GzUngetcInvP.INV g -> 0 < gz_have g -> GzUngetcInvP.INV (GzReadM.gz_skip_have_m g).
Proof.
  intros g (RH & RW & MO & CP & EA & SZ & RG) H.
  destruct (GzReadSkipW.INVW_skip_have g (conj (conj RH MO) RW) H) as [[RH' MO'] RW'].
  split; [exact RH'|]. split; [exact RW'|]. split; [exact MO'|].
  split; [exact CP|]. split; [exact EA|]. split; [exact SZ|].
  exact (GzUngetcRepP.ranges_skip_have g RG).
Qed.

Lemma ps_skip_have : forall g, gz_ranges g ->
  gz_pos (GzReadM.gz_skip_have_m g) + gz_skip (GzReadM.gz_skip_have_m g) = gz_pos g + gz_skip g.
Proof.
  intros g Hr. pose proof (GzUngetcRepP.s64_skip_have g Hr) as Es.
  change (gz_pos (GzReadM.gz_skip_have_m g)) with (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))).
  change (gz_skip (GzReadM.gz_skip_have_m g)) with (gz_skip g - Z.min (gz_have g) (gz_skip g)).
  rewrite Es. lia.
Qed.

Lemma lowU_skip_have : forall g, gz_ranges g -> GzBoundS.gz_lowU g -> GzBoundS.gz_lowU (GzReadM.gz_skip_have_m g).
Proof.
  intros g Hr (S0 & P0). pose proof (GzUngetcRepP.s64_skip_have g Hr) as Es.
  pose proof (GzUngetcRepP.ranges_facts g Hr) as (H0 & _).
  unfold GzBoundS.gz_lowU.
  change (gz_skip (GzReadM.gz_skip_have_m g)) with (gz_skip g - Z.min (gz_have g) (gz_skip g)).
  change (gz_pos (GzReadM.gz_skip_have_m g)) with (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))).
  change (gz_have (GzReadM.gz_skip_have_m g)) with (gz_have g - Z.min (gz_have g) (gz_skip g)).
  rewrite Es. lia.
Qed.

 
Lemma inv_of_parts : forall g1,
  GzReadM.gz_rhinv g1 -> GzReadRun.gz_wq g1 -> GzReadRun.gz_ui g1 -> (gz_how g1 = COPY -> gz_avail_in g1 = 0) ->
  GzReadRun.gz_msgok g1 -> GzReadRun.gz_rdWB g1 -> GzEAKeepLoad.gz_ea g1 -> GzReadSzPf.SZ0 g1 -> gz_ranges g1 ->
  GzUngetcInvP.INV g1.
Proof.
  intros g1 RH WQ UI CP MO WB EA SZ RG.
  exact (conj RH (conj (conj WB (conj WQ UI)) (conj MO (conj CP (conj EA (conj SZ RG)))))).
Qed.

 
 
 
 
Lemma outside_dec : forall (W : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.ivl) (a : Z), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W a \/ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W a.
Proof.
  induction W as [|[lo hi] W IH]; intros a; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]; [left; exact I|].
  destruct (IH a) as [H|H]; [|right; intros [_ H']; exact (H H')].
  destruct (Z_le_dec lo a) as [L1|L1]; [destruct (Z_lt_dec a hi) as [L2|L2]|].
  - right. intros [H' _]. lia.
  - left. split; [lia| exact H].
  - left. split; [lia| exact H].
Qed.

Section SkipStore.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME DPSImg.psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RHEAP_TSYS : GzCallP.GZ_RHEAP_TSYS DPSImg.psegsS SYS_B RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GzCallP.GZ_RAUXV_TSYS DPSImg.psegsS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc DPSImg.psegsS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GzCallP.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GzCallP.GZ_TSYS_BELOW rc SYS_B RATPS.

  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation acc := (GzLoopAccP.acc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                                  bmapS).

  

  Lemma acc_hstore : forall (sp tp : word) (LB LBL : list block) (lo B p : Z) (m0 : mem) (d0 : DS) (g0 : gzst)
      (st : PState) (d : DS) (m : mem) (LBL1 : list block) (fc : bv 32) (g g' : gzst) (m' : mem) (H : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.ivl),
    acc sp tp LB LBL lo B p (fun _ => False) m0 d0 g0 st d m LBL1 fc g ->
    tp = Z_to_bv 64 RATPS -> ATOP <= lo -> lo <= bv_unsigned sp -> bv_unsigned sp <= B ->
    (forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP) ->
    Frame.munch H m m' -> Frame.wmono DPSImg.psegsS m m' -> mem_inv DPSImg.psegsS m' ->
    stk DPSImg.psegsS m' lo (bv_unsigned sp) ->
    (forall a, ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside H a -> GzStateP.gzfp (Lof d0 LBL) p g0 a /\ GzCallP.gz_in_blks (LB ++ LBL1) a) ->
    gz_blks g' = gz_blks g -> gz_self g' = gz_self g ->
    acc sp tp LB LBL lo B p (fun _ => False) m0 d0 g0 st d m' LBL1 fc g'.
  Proof using GZ_HEAP_APART_XSYS GZ_RAUXV_TSYS GZ_RHEAP_BELOW GZ_RHEAP_TSYS GZ_RPRES_TRANS GZ_RPRES_X
    GZ_SCHED_APART_TSYS GZ_SCHED_BELOW GZ_SCHED_DSTATE GZ_SCHED_FRAME GZ_TSYS_BELOW.
    intros sp tp LB LBL lo B p m0 d0 g0 st d m LBL1 fc g g' m' H
      (CP & LK & MK & FP & R0 & S1 & C1 & A1) HTP HAL HLS HSB BLW MU WM MI ST HIN EB ES.
    pose proof CP as CP'. destruct CP' as ((_ & _ & _ & RH & _ & _ & SC & EC & _ & _) & _).
    pose proof (DrvAgree.magree_of_munch DPSImg.psegsS H m m' MU WM) as MAG.
    split.
    - eapply (GzWalkKitP.gzk_store_cpost DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW);
        [exact CP | exact HTP | exact HAL | exact HLS | exact HSB | exact BLW | exact WM | exact MI | exact ST | | | |
         reflexivity | reflexivity | reflexivity | reflexivity].
      + intros x _ HX _. destruct (outside_dec H (bv_unsigned x)) as [O|NO]; [exact (MU x O)|]. exfalso. apply HX.
        destruct (HIN _ NO) as [F IB]. split; [left; exact F| exact IB].
      +  
        apply (SysCellsP.sys_cells_magree DPSImg.psegsS SYS_B _ m m' _ MAG); [| exact SC].
        intros a Ha. destruct (outside_dec H a) as [O|NO]; [exact O|]. exfalso.
        apply (GZ_HEAP_APART_XSYS st (LB ++ LBL1) m a RH (proj2 (HIN a NO))).
        unfold GzCallP.gz_xsys. left. exact Ha.
      +  
        apply (DrvAgree.rw_cells_magree DPSImg.psegsS _ m m' _ _ MAG EC).
        intros a Ha. destruct (outside_dec H a) as [O|NO]; [exact O|]. exfalso.
        apply (GZ_HEAP_APART_XSYS st (LB ++ LBL1) m a RH (proj2 (HIN a NO))).
        cbn [Cells.cells_size Cells.csize] in Ha. unfold GzCallP.gz_xsys. right. left. subst tp. lia.
    - split; [exact LK|]. split.
      { intros b0 I0 I2. rewrite EB in I2. exact (MK b0 I0 I2). }
      split.
      { intros a F2. apply FP. unfold GzStateP.gzfp in F2 |- *. rewrite EB, ES in F2. exact F2. }
      split; [exact R0|]. split; [exact S1|]. split; [exact C1| exact A1].
  Qed.
End SkipStore.

Module LF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.

 
 
 
Section Loop.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables GZFETCH_DEPTH_S GZERROR_STACK_S : Z.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME DPSImg.psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RHEAP_TSYS : GzCallP.GZ_RHEAP_TSYS DPSImg.psegsS SYS_B RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GzCallP.GZ_RAUXV_TSYS DPSImg.psegsS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc DPSImg.psegsS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GzCallP.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GzCallP.GZ_TSYS_BELOW rc SYS_B RATPS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME DPSImg.psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME DPSImg.psegsS gz_infrep.
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc DPSImg.psegsS RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc DPSImg.psegsS rauxv_okS.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc DPSImg.psegsS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.
   
  Hypothesis DEPTH_NN : 0 <= Z.max GZFETCH_DEPTH_S GZERROR_STACK_S.

  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS
                                   prelro0S).

   
  Variables (f : nat) (q lo B p : Z) (tp : word) (LB LBL : list block) (ra0 sv0 sv1 sv2 : word) (m0 : mem) (d0 : DS)
    (g0 : gzst) (st0 : PState) (ra00 : word) (fc0 : bv 32) (gp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (K : (Z * gzst) * DS -> PState -> machine_state -> Prop).
  Hypothesis PRE : cpre (Z.max GZFETCH_DEPTH_S GZERROR_STACK_S) (6 + GzReadPW2.GZFETCH_TICKS_W) m0 st0 d0 LB LBL ra00
    (Z_to_bv 64 (q - 32)) tp fc0 lo B.
  Hypothesis Q64 : 0 <= q < 2 ^ 64.
  Hypothesis PLO : p + 248 <= lo.
  Hypothesis S1P : bv_unsigned s1 = p.

  #[local] Abbreviation core := (GzUngetcSkipS.skip_core SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
                                   gz_defrep gz_infrep q tp LB LBL lo B p ra0 sv0 sv1 sv2 m0 d0 g0).

   
  Lemma pre_facts : tp = Z_to_bv 64 RATPS /\ ATOP <= lo /\ bv_unsigned (Z_to_bv 64 (q - 32)) <= B
    /\ lo <= bv_unsigned (Z_to_bv 64 (q - 32)) /\ (forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP).
  Proof.
    destruct PRE as ((HR & _ & _ & _ & HSPB & HSYSP & _ & _ & HATOP & _) & (HTP & _)).
    destruct HSYSP as (_ & _ & LOD & _).
    split; [exact HTP|]. split; [exact HATOP|]. split; [exact HSPB|]. split; [lia|].
    intros k Hk. exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HR Hk))).
  Qed.

   
  Lemma sp_val : forall m, rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32.
  Proof.
    intros m [[_ (A0 & _)] _]. clear -Q64 A0. rewrite Mem.wa_unsigned by lia. reflexivity.
  Qed.

   
  Lemma core_skip_have : forall (st : PState) (d : DS) (m : mem) (LBL1 : list block) (fc : bv 32) (g : gzst) (m' : mem)
      (pa ma ia oa nx st1 jk hw ef rs fn ni no ao nx' : Z) (pad1 pad2 zr1 zr2 : list byte),
    core st d m LBL1 fc g -> 0 < gz_have g ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st1 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    LF.munch [(p, p + 24); (p + 112, p + 120)] m m' -> LF.wmono DPSImg.psegsS m m' -> mem_inv DPSImg.psegsS m' ->
    rw_cells DPSImg.psegsS m' p
      (gz_cells (GzReadM.gz_skip_have_m g) pa ma ia oa nx' st1 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    core st d m' LBL1 fc (GzReadM.gz_skip_have_m g).
  Proof.
    intros st d m LBL1 fc g m' pa ma ia oa nx st1 jk hw ef rs fn ni no ao nx' pad1 pad2 zr1 zr2
      (ACC & REP & HEAP & INV & LOW & PS & BND & F2S & FRM & MI) HV HC MU WM MI' HC'.
    destruct pre_facts as (HTP & HAL & HSB & HLS & BLW).
    pose proof (sp_val m FRM) as SPV. rewrite SPV in HSB, HLS.
    pose proof INV as (RH & _ & _ & _ & _ & _ & RG). pose proof RH as (MD & _).
    pose proof REP as (pa0 & ma0 & ia0 & oa0 & nx0 & st0' & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3 & q4
                       & HS & _).
    pose proof HEAP as (_ & HB & _).
    destruct HS as (k & Lk & Ak & Sk).
    assert (SELF : In (gz_self g) (gz_blks g)) by (unfold gz_blks; left; reflexivity).
    destruct (HB _ SELF) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
     
    assert (HIN : forall a, ~ LF.outside [(p, p + 24); (p + 112, p + 120)] a ->
                   GzStateP.gzfp (Lof d0 LBL) p g0 a /\ GzCallP.gz_in_blks (LB ++ LBL1) a).
    { intros a Ha. cbn [LF.outside] in Ha. split; [left; lia|]. exists k. split; [exact Ik'| lia]. }
    assert (STK : stk DPSImg.psegsS m' lo (bv_unsigned (Z_to_bv 64 (q - 32)))).
    { rewrite SPV. destruct ACC as (CP & _). destruct CP as ((_ & ST & _) & _). rewrite SPV in ST.
      apply (LF.stk_transport DPSImg.psegsS _ m m' lo (q - 32) ST MU WM).
      intros x Hx. left. cbn [LF.outside]. lia. }
    rewrite <- SPV in HSB, HLS.
    pose proof (acc_hstore SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS bmapS GZ_RHEAP_BELOW
                  GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X
                  GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW (Z_to_bv 64 (q - 32)) tp LB LBL lo B p m0 d0 g0
                  st d m LBL1 fc g (GzReadM.gz_skip_have_m g) m' _ ACC HTP HAL HLS HSB BLW MU WM MI' STK HIN
                  eq_refl eq_refl) as ACC'.
    pose proof (DrvAgree.magree_of_munch DPSImg.psegsS _ m m' MU WM) as MAG.
    pose proof HC as [[_ (P0 & _)] _].
    split; [exact ACC'|]. split.
    {  
      apply (GzUngetcRepP.ungetc_rep_skip_have gz_defrep gz_infrep FDH FIH m m' (Lof d LBL1) p g pa ma ia oa nx nx' st1
               jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 REP MD HC HC'); [| exact WM].
      intros a Ha Hw. apply MU. rewrite Mem.wa_unsigned.
      - cbn [LF.outside]. unfold gz_state_w in Hw. lia.
      - destruct Ha as [Ha|(b & kb & Ib & Lb & Hb)]; [lia|].
        assert (Ib' : In b (gz_blks g)) by (unfold gz_owned in Ib; destruct (gz_blks g); [destruct Ib| right; exact Ib]).
        destruct (HB _ Ib') as (kb' & Lb' & Ikb). rewrite Lb in Lb'. injection Lb' as <-.
        destruct ACC as (CP & _). destruct CP as ((_ & _ & _ & RHm & _) & _).
        pose proof (GZ_RHEAP_BELOW _ _ _ _ RHm Ikb) as (Ka & _ & Kb). lia. }
    split; [exact HEAP|]. split; [exact (inv_skip_have g INV HV)|].
    split; [exact (lowU_skip_have g RG LOW)|].
    split; [rewrite (ps_skip_have g RG); exact PS|]. split; [rewrite (ps_skip_have g RG); exact BND|].
    split; [exact F2S|]. split; [| exact MI'].
    apply (DrvAgree.rw_cells_magree DPSImg.psegsS _ m m' _ _ MAG FRM).
    intros a Ha. cbn [Cells.cells_size Cells.csize] in Ha. cbn [LF.outside]. lia.
  Qed.

  #[local] Abbreviation spost := (GzUngetcSkipS.skip_post SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
                                    gz_defrep gz_infrep q tp LB LBL lo B p ra0 sv0 sv1 sv2 m0 d0 g0).
  #[local] Abbreviation curS := (GzUngetcSkipS.cur SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
                                   gz_defrep gz_infrep q tp LB LBL lo B p ra0 sv0 sv1 sv2 m0 d0 g0 f).
  #[local] Abbreviation loopM n g := (fun hk => GzReadM.gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h)
                                        (@GzReadFuel.rd_look StrError.strerror_m)
                                        (@GzReadFuel.rd_decomp StrError.strerror_m f) hk n f g).
  #[local] Abbreviation headMS ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m :=
    (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1))
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrPS.f_gzungetc + 196)) fc None m (seg_rom DPSImg.psegsS)).

   
  Hypothesis EXA : forall (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (g' : gzst)
      (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
    spost st' d' m' LBL' fc' g' -> gz_skip g' = 0 ->
    evt DPSImg.psegsS (K ((0, g'), d') st')
      (MS (mkR ra' (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (-1))
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
          F' (Z_to_bv 64 (AddrPS.f_gzungetc + 264)) fc' None m' (seg_rom DPSImg.psegsS)).

   
  Lemma post_of_core : forall st d m LBL1 fc g,
    core st d m LBL1 fc g -> DState.d_alloc_n d <= DState.d_alloc_n d0 + 6 -> spost st d m LBL1 fc g.
  Proof.
    intros st d m LBL1 fc g (ACC & REP & HEAP & INV & LOW & PS & _ & F2S & FRM & _) T.
    exact (conj ACC (conj REP (conj HEAP (conj INV (conj LOW (conj PS (conj F2S (conj FRM T)))))))).
  Qed.

   
  Definition loop_at (n : nat) : Prop :=
    forall (st : PState) (d : DS) (m : mem) (LBL1 : list block) (fc : bv 32) (g : gzst)
      (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    curS n st d m LBL1 fc g ->
    implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (loopM n g) d) st K
      (headMS ra t0 t1 t2 (Z_to_bv 64 (gz_skip g)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).

   
  Lemma turn_have : forall (n' : nat) (st : PState) (d : DS) (m : mem) (LBL1 : list block) (fc : bv 32) (g : gzst)
      (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    curS (S n') st d m LBL1 fc g -> gz_have g <> 0 -> loop_at n' ->
    implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (loopM (S n') g) d) st K
      (headMS ra t0 t1 t2 (Z_to_bv 64 (gz_skip g)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
  Proof.
    intros n' st d m LBL1 fc g ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F (CORE & POT & SK & (L & NX)) HV IH.
    pose proof CORE as (ACC & REP & HEAP & INV & LOW & PS & BND & F2S & FRM & MI).
    pose proof INV as (RH & _ & _ & _ & _ & _ & RG).
    pose proof RH as (MD & _ & _ & H4 & H5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & H15 & _).
    pose proof REP as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & HC & L1 & L2 & L3 & L4 & _).
    assert (HP : 0 < gz_have g) by lia.
    destruct (H5 HP) as [_ HN].
    unfold GzBoundS.gz_lowU in LOW. unfold GzBoundS.GZ_BND in BND.
    pose proof (GzReadSkipW.psiL_ge0 g) as PSI.
    assert (KS : gz_skip (GzReadM.gz_skip_have_m g) = gz_skip g - Z.min (gz_have g) (gz_skip g)) by reflexivity.
    assert (E1 : negb (gz_have g =? 0) = true) by (apply negb_true_iff, Z.eqb_neq; exact HV).
    cbn [GzReadM.gz_skip_loop]. rewrite E1. cbv iota.
    eapply implM_evt; cycle 1; [intros ms' Hm; exact Hm|].
    eapply GzRdOpsRdUP.gzungetc_skiphave_machine;
      [exact S1P | exact MD | exact HC | exact L1 | exact L2 | exact L3 | exact L4 | lia | lia | reflexivity | exact MI
      | |].
    -  
      intros HLE m' a0' a1' a2' a3' a4' MU WM MI' HC'. apply evt_done.
      assert (E2 : (gz_skip (GzReadM.gz_skip_have_m g) =? 0) = true) by (apply Z.eqb_eq; rewrite KS; lia).
      rewrite E2. cbv iota.
      rewrite <- (GzUngetcRepP.ungetc_skip_have_le g RG HLE) in HC'.
      pose proof (core_skip_have st d m LBL1 fc g m' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CORE HP HC MU WM MI' HC')
        as CORE'.
      eapply (GzWalkKitP.gzk_zlift_nolog raw_malloc raw_free); [reflexivity | reflexivity |].
      rewrite (@ZliftSKitP.zexit_gs0 bptr d).
      apply (EXA st d m' LBL1 fc); [apply post_of_core; [exact CORE'| lia] | apply Z.eqb_eq; exact E2].
    -  
      intros HGT m' a0' a1' a2' a3' a4' Ea0 MU WM MI' HC'. apply evt_done.
      assert (E2 : (gz_skip (GzReadM.gz_skip_have_m g) =? 0) = false) by (apply Z.eqb_neq; rewrite KS; lia).
      rewrite E2. cbv iota.
      rewrite <- (GzUngetcRepP.ungetc_skip_have_gt g RG HGT) in HC'.
      pose proof (core_skip_have st d m LBL1 fc g m' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CORE HP HC MU WM MI' HC')
        as CORE'.
      replace a0' with (Z_to_bv 64 (gz_skip (GzReadM.gz_skip_have_m g))) by (rewrite Ea0, KS; f_equal; lia).
      unfold loop_at in IH. apply (IH st d m' LBL1 fc). split; [exact CORE'|].
      split; [rewrite (GzReadSkipW.psiL_skip_have g); exact POT|].
      split; [rewrite KS; lia|].
      exists L. inversion NX as [n0 g1 gh1 N0 C2 C3]. apply (C2 HV). rewrite KS. lia.
  Qed.

   
  Hypothesis EXB : forall (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (g'' : gzst)
      (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
    spost st' d' m' LBL' fc' g'' -> gz_have g'' = 0 -> gz_eof g'' <> 0 -> gz_avail_in g'' = 0 ->
    evt DPSImg.psegsS
      (K ((0, gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g'') (gz_next g'') (gz_pos g'') 0 g'')), d') st')
      (MS (mkR ra' (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (-1))
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
          F' (Z_to_bv 64 (AddrPS.f_gzungetc + 436)) fc' None m' (seg_rom DPSImg.psegsS)).

   
  Lemma eof_ranges : forall g, GzUngetcInvP.INV g ->
    -2^31 <= gz_eof g < 2^31 /\ -2^31 <= gz_how g < 2^31 /\ -2^31 <= gz_err g < 2^31.
  Proof.
    intros g (RH & _). destruct RH as (_ & H2 & _ & _ & _ & _ & _ & _ & _ & H10 & _ & _ & _ & _ & _ & _ & _ & H18 & _).
    unfold LOOK, COPY, GZIP in H2. cbn [In] in H18.
    unfold ZIface.Z_OK, ZIface.Z_BUF_ERROR, ZIface.Z_ERRNO, ZIface.Z_STREAM_ERROR, ZIface.Z_DATA_ERROR,
      ZIface.Z_MEM_ERROR in H18.
    lia.
  Qed.

  

  Lemma turn_eof_nomsg : forall (n' : nat) (st : PState) (d : DS) (m : mem) (LBL1 : list block) (fc : bv 32)
      (g : gzst) (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    curS (S n') st d m LBL1 fc g -> gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
    ~ (gz_how g = GZIP /\ gz_err g = ZIface.Z_OK) ->
    implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (loopM (S n') g) d) st K
      (headMS ra t0 t1 t2 (Z_to_bv 64 (gz_skip g)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
  Proof.
    intros n' st d m LBL1 fc g ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F (CORE & POT & SK & _) HV HE HA HNM.
    pose proof CORE as (ACC & REP & HEAP & INV & LOW & PS & BND & F2S & FRM & MI).
    pose proof INV as (RH & _). pose proof RH as (MD & _).
    pose proof REP as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & HC & L1 & L2 & L3 & L4 & _).
    destruct (eof_ranges g INV) as (RE & RW & RR).
    pose proof (GzReadSkipW.psiL_ge0 g) as PSI.
    assert (E1 : negb (gz_have g =? 0) = false) by (rewrite HV; reflexivity).
    assert (E2 : (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true).
    { rewrite HA. destruct (gz_eof g =? 0) eqn:X; [apply Z.eqb_eq in X; contradiction | reflexivity]. }
    assert (E3 : (gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK) = false).
    { destruct (gz_how g =? GZIP) eqn:X; destruct (gz_err g =? ZIface.Z_OK) eqn:Y; try reflexivity.
      exfalso. apply HNM. split; [apply Z.eqb_eq; exact X | apply Z.eqb_eq; exact Y]. }
    cbn [GzReadM.gz_skip_loop]. rewrite E1, E2, E3. cbv iota.
    eapply implM_evt; cycle 1; [intros ms' Hm; exact Hm|].
    eapply GzRdOpsRdUP.gzungetc_skipeof_nomsg_machine;
      [exact S1P | exact MD | exact HC | exact L1 | exact L2 | exact L3 | exact L4 | exact HV | exact RE | exact HE
      | exact HA | exact RW | exact RR | |].
    - intros [Hw Hr]. apply HNM. split; [exact Hw| exact Hr].
    - intros a0' a1'. apply evt_done.
      eapply (GzWalkKitP.gzk_zlift_nolog raw_malloc raw_free); [reflexivity | reflexivity |].
      rewrite (@ZliftSKitP.zexit_gs0 bptr d).
      apply (EXB st d m LBL1 fc); [apply post_of_core; [exact CORE| lia] | exact HV | exact HE | exact HA].
  Qed.

   
  Hypothesis REP0 : GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m0 (Lof d0 LBL) p g0.
  Hypothesis HEAP0 : GzStateP.gz_in_heap (Lof d0 LBL) g0 (LB ++ LBL).
  Hypothesis HF : (GzReadM.GZ_RD_FUEL <= f)%nat.
   
  Hypothesis FETCHT : @GzUngetcSkipS.skip_fetch_turn_stmt rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    RATPS prelro0S bmapS gz_defrep gz_infrep GZFETCH_DEPTH_S GZERROR_STACK_S.
  Hypothesis EOFT : @GzUngetcSkipS2.skip_eofmsg_turn_stmt rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZFETCH_DEPTH_S GZERROR_STACK_S.
  Hypothesis MSGK : forall st d m LBL1 fc g, core st d m LBL1 fc g ->
    @GzUngetcSkipS2.eof_msg_pre SYS_B sched_fp str_out rclientS bmapS LB LBL1 (Z_to_bv 64 (q - 32)) tp m d p g.

   
  Lemma turn_eof_msg : forall (n' : nat) (st : PState) (d : DS) (m : mem) (LBL1 : list block) (fc : bv 32)
      (g : gzst) (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    curS (S n') st d m LBL1 fc g -> gz_have g = 0 -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
    gz_how g = GZIP -> gz_err g = ZIface.Z_OK ->
    implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (loopM (S n') g) d) st K
      (headMS ra t0 t1 t2 (Z_to_bv 64 (gz_skip g)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
  Proof.
    intros n' st d m LBL1 fc g ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CUR HV HE HA HW HR.
    pose proof CUR as (CORE & _).
    pose proof CORE as (ACC & REP & HEAP & INV & LOW & PS & BND & F2S & FRM & MI).
    pose proof INV as (RH & _). pose proof RH as (MD & _).
    pose proof REP as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & HC & L1 & L2 & L3 & L4 & _).
    destruct (eof_ranges g INV) as (RE & _ & _).
    apply (GzUngetcSkipS2.skip_loop_eofmsg_form f n' g d st K _ HV HE HA HW HR).
    eapply implM_evt; cycle 1; [intros ms' Hm; exact Hm|].
    eapply GzRdOpsRdUP.gzungetc_skipeof_err_call_machine;
      [exact S1P | exact MD | exact HC | exact L1 | exact L2 | exact L3 | exact L4 | exact HV | exact RE | exact HE
      | exact HA | exact HW | exact HR |].
    intros a1' a2' -> ->. apply evt_done.
    apply (EOFT f n' q lo B p tp LB LBL ra0 sv0 sv1 sv2 m0 d0 g0 st0 ra00 fc0 st d m LBL1 fc g gp t0 t1 t2 s0 s1
             a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F K PRE REP0 HEAP0 Q64 PLO S1P CUR HV HE HA HW HR
             (MSGK st d m LBL1 fc g CORE)).
    intros st' d' m' LBL' fc' g'' t0' t1' t2' a0' a1'' a2'' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' CORE'' T'' HV'' HE''
      HA''.
    apply (EXB st' d' m' LBL' fc'); [apply post_of_core; [exact CORE''| exact T''] | exact HV'' | exact HE'' | exact HA''].
  Qed.

   
  Hypothesis EXC : forall (st' : PState) (d' : DS) (m' m'' : mem) (LBL' : list block) (fc' : bv 32) (g' : gzst)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
    spost st' d' m' LBL' fc' g' -> gz_have g' = 0 ->
    LF.munch [(q - 32, q)] m' m'' -> LF.wmono DPSImg.psegsS m' m'' -> mem_inv DPSImg.psegsS m'' ->
    stk DPSImg.psegsS m'' lo q ->
    K ((-1, g'), d') st'
      (MS (mkR ra0 (Z_to_bv 64 q) gp tp t0' t1' t2' sv0 sv1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7' sv2
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
          F' (ret_pc ra0) fc' None m'' (seg_rom DPSImg.psegsS)).

  

  Lemma turn_fetch : forall (n' : nat) (st : PState) (d : DS) (m : mem) (LBL1 : list block) (fc : bv 32)
      (g : gzst) (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    curS (S n') st d m LBL1 fc g -> gz_have g = 0 -> ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) -> loop_at n' ->
    implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (loopM (S n') g) d) st K
      (headMS ra t0 t1 t2 (Z_to_bv 64 (gz_skip g)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
  Proof.
    intros n' st d m LBL1 fc g ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CUR HV NE IH.
    pose proof CUR as (CORE & _).
    pose proof CORE as (ACC & REP & HEAP & INV & LOW & PS & BND & F2S & FRM & MI).
    pose proof INV as (RH & _).
    pose proof RH as (MD & _ & _ & _ & _ & H6 & _ & _ & _ & _ & _ & _ & _ & _ & H15 & _).
    pose proof REP as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & HC & L1 & L2 & L3 & L4 & _).
    destruct (eof_ranges g INV) as (RE & _ & _).
    apply (GzUngetcSkipS.skip_loop_fetch_form f n' g d st K _ HV NE).
    eapply implM_evt; cycle 1; [intros ms' Hm; exact Hm|].
    eapply GzRdOpsRdUP.gzungetc_skipfetch_call_machine;
      [exact S1P | exact MD | exact HC | exact L1 | exact L2 | exact L3 | exact L4 | exact HV | exact RE | lia
      | destruct (Z.eq_dec (gz_eof g) 0) as [E0|E0]; [left; exact E0| right; intros E1; apply NE; split; assumption]
      |].
    intros a1'. apply evt_done.
    apply (FETCHT f n' q lo B p tp LB LBL ra0 sv0 sv1 sv2 m0 d0 g0 st0 ra00 fc0 st d m LBL1 fc g gp t0 t1 t2 s0 s1
             a1' a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F K HF PRE REP0 HEAP0 Q64 PLO S1P CUR HV NE).
     
    intros frc g1 st2 d2 m2 LBL2 fc2 t0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' F' (CORE2 & RC & T2 & NEX).
    pose proof CORE2 as (ACC2 & REP2 & HEAP2 & INV2 & LOW2 & PS2 & BND2 & F2S2 & FRM2 & MI2).
    pose proof INV2 as (RH2 & _).
    pose proof RH2 as (MD2 & _ & _ & H42 & H52 & _ & _ & _ & _ & _ & _ & _ & _ & _ & H152 & _).
    pose proof REP2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st2' & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & qa & qb & qc
                        & qd & _ & HC2 & K1 & K2 & K3 & K4 & _).
    pose proof (sp_val m2 FRM2) as SPV.
    destruct pre_facts as (_ & _ & _ & HLS & _). rewrite SPV in HLS.
    pose proof ACC2 as ((( _ & ST2 & _) & _) & _). rewrite SPV in ST2.
    unfold GzBoundS.gz_lowU in LOW2. unfold GzBoundS.GZ_BND in BND2.
    assert (HH : 0 <= gz_have g1 < 2 ^ 31).
    { split; [exact H42|]. destruct (Z.eq_dec (gz_have g1) 0) as [E|E]; [lia|].
      destruct (H52 ltac:(lia)) as [_ HN]. lia. }
    eapply implM_evt; cycle 1; [intros ms' Hm; exact Hm|].
    eapply GzRdOpsRdUP.gzungetc_after_fetch_machine;
      [exact S1P | exact MD2 | exact HC2 | exact K1 | exact K2 | exact K3 | exact K4 | reflexivity | exact RC
      | reflexivity | exact HH | lia | exact ST2 | exact FRM2 | lia | exact Q64 | exact PLO | exact MI2 | | |].
    -  
      intros E1 HV1 m'' a0' MU WM MI'' ST'' Ea0. subst frc a0'.
      unfold GzUngetcSkipS.skip_after.
      assert (EB : ((-1 =? -1) && (gz_have g1 =? 0)) = true) by (rewrite HV1; reflexivity).
      rewrite EB. cbv iota.
      eapply (GzWalkKitP.gzk_zlift_nolog raw_malloc raw_free); [reflexivity | reflexivity |].
      rewrite (@ZliftSKitP.zexit_gs0 bptr d2). apply evt_done.
      apply (EXC st2 d2 m2 m'' LBL2 fc2); [apply post_of_core; [exact CORE2| exact T2] | exact HV1 | exact MU | exact WM
                                          | exact MI'' | exact ST''].
    -  
      intros NX1 SK1 a0' Ea0. subst a0'. apply evt_done.
      unfold GzUngetcSkipS.skip_after.
      assert (EB : ((frc =? -1) && (gz_have g1 =? 0)) = false).
      { destruct (frc =? -1) eqn:X; destruct (gz_have g1 =? 0) eqn:Y; try reflexivity.
        exfalso. apply NX1. split; [apply Z.eqb_eq; exact X | apply Z.eqb_eq; exact Y]. }
      assert (ES : (gz_skip g1 =? 0) = false) by (apply Z.eqb_neq; exact SK1).
      rewrite EB, ES. cbv iota.
      destruct (NEX NX1) as (POT1 & NXS).
      unfold loop_at in IH. apply (IH st2 d2 m2 LBL2 fc2). split; [exact CORE2|]. split; [exact POT1|].
      split; [lia| exact (NXS SK1)].
    -  
      intros NX1 SK1 a0'. apply evt_done.
      unfold GzUngetcSkipS.skip_after.
      assert (EB : ((frc =? -1) && (gz_have g1 =? 0)) = false).
      { destruct (frc =? -1) eqn:X; destruct (gz_have g1 =? 0) eqn:Y; try reflexivity.
        exfalso. apply NX1. split; [apply Z.eqb_eq; exact X | apply Z.eqb_eq; exact Y]. }
      assert (ES : (gz_skip g1 =? 0) = true) by (apply Z.eqb_eq; exact SK1).
      rewrite EB, ES. cbv iota.
      eapply (GzWalkKitP.gzk_zlift_nolog raw_malloc raw_free); [reflexivity | reflexivity |].
      rewrite (@ZliftSKitP.zexit_gs0 bptr d2).
      apply (EXA st2 d2 m2 LBL2 fc2); [apply post_of_core; [exact CORE2| exact T2] | exact SK1].
  Qed.

   
  Lemma loop_all : forall n, loop_at n.
  Proof.
    induction n as [|n' IH]; intros st d m LBL1 fc g ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CUR.
    - exfalso. destruct CUR as (_ & _ & _ & (L & NX)). inversion NX. congruence.
    - destruct (Z.eq_dec (gz_have g) 0) as [HV|HV]; [| eapply turn_have; eassumption].
      destruct (Z.eq_dec (gz_eof g) 0) as [HE|HE].
      { eapply turn_fetch; [exact CUR | exact HV | intros [X _]; contradiction | exact IH]. }
      destruct (Z.eq_dec (gz_avail_in g) 0) as [HA|HA].
      2:{ eapply turn_fetch; [exact CUR | exact HV | intros [_ X]; contradiction | exact IH]. }
      destruct (Z.eq_dec (gz_how g) GZIP) as [HW|HW]; [destruct (Z.eq_dec (gz_err g) ZIface.Z_OK) as [HR|HR]|].
      + eapply turn_eof_msg; eassumption.
      + eapply turn_eof_nomsg; [exact CUR | exact HV | exact HE | exact HA | intros [_ X]; contradiction].
      + eapply turn_eof_nomsg; [exact CUR | exact HV | exact HE | exact HA | intros [X _]; contradiction].
  Qed.

   
  Variable n0 : nat.
  Hypothesis NX0 : GzReadSkipNx.skip_nx f n0 g0 (ZHooksS.gs0 d0).
  Hypothesis SK0 : 0 < gz_skip g0.
  Hypothesis HI0 : GzUngetcSkipS.skip_hinv g0 d0.
  Hypothesis MI0 : mem_inv DPSImg.psegsS m0.
  Hypothesis FRM0 : rw_cells DPSImg.psegsS m0 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0].

   
  Lemma loop_entry : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (loopM n0 g0) d0) st0 K
      (headMS ra00 t0 t1 t2 (Z_to_bv 64 (gz_skip g0)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc0 m0).
  Proof.
    intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F.
    apply (loop_all n0 st0 d0 m0 LBL fc0 g0).
    destruct HI0 as (INV & (LOW & SUM) & F2S).
    pose proof PRE as ((_ & HL & _ & _ & _ & (_ & ST & _) & _) & _).
    assert (CP : GzCallP.gz_call_post DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                   (Z_to_bv 64 (q - 32)) tp LB LBL (fun _ => False) lo m0 st0 d0 m0 LBL fc0 B).
    { apply (GzWalkKitP.gzk_inv_init DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
               prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               (Z.max GZFETCH_DEPTH_S GZERROR_STACK_S) (6 + GzReadPW2.GZFETCH_TICKS_W) 0 m0 st0 d0 LB LBL ra00
               (Z_to_bv 64 (q - 32)) tp fc0 lo B m0);
        [lia | exact PRE | exact (LF.munch_refl _ m0) | exact (LF.wmono_refl DPSImg.psegsS m0) | exact MI0 | exact ST]. }
    pose proof (GzWalkKitP.gzk_cpost_weaken DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  GZ_RPRES_WEAKEN _ _ _ _ _ (fun a => GzStateP.gzfp (Lof d0 LBL) p g0 a \/ False) _ _ _ _ _ _ _ _ CP
                  (fun a (H : False) => False_ind _ H)) as CPW.
    pose proof INV as (RH & _ & _ & _ & _ & _ & RG). pose proof RH as (_ & _ & _ & H4 & _).
    unfold GzBoundS.gz_sum in SUM. unfold GzBoundS.GZ_BND in SUM.
    split; [split|].
    - exact (GzLoopAccP.acc_init DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS BMAP_IN
               (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m0 d0 g0 st0 fc0 CPW HL).
    - split; [exact REP0|]. split; [exact HEAP0|]. split; [exact INV|]. split; [exact LOW|].
      split; [reflexivity|]. split; [unfold GzBoundS.GZ_BND; lia|].
      split; [exact F2S|]. split; [exact FRM0| exact MI0].
    - pose proof (GzReadSkipW.psiL_range g0). split; [lia|]. split; [exact SK0|].
      exists []. exact NX0.
  Qed.
End Loop.

 
 
 
Section EofMsg.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.
  Hypothesis RHNR : GzMsgRoKitP.RHEAP_NOT_RO DPSImg.psegsS RHEAP.
   
  Hypothesis STR_EOF : str_out AddrPS.a_gzungetc_2 (Z.of_nat (length GzReadM.msg_unexpected_eof) + 1).

  Lemma eof_msg_pre_of_core : forall q tp LB LBL lo B p ra0 sv0 sv1 sv2 m0 d0 g0 st d m LBL1 fc g,
    GzUngetcSkipS.skip_core SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
      q tp LB LBL lo B p ra0 sv0 sv1 sv2 m0 d0 g0 st d m LBL1 fc g ->
    @GzUngetcSkipS2.eof_msg_pre SYS_B sched_fp str_out rclientS bmapS LB LBL1 (Z_to_bv 64 (q - 32)) tp m d p g.
  Proof.
    intros q tp LB LBL lo B p ra0 sv0 sv1 sv2 m0 d0 g0 st d m LBL1 fc g
      (ACC & REP & (ND & HB & INJ) & _ & _ & _ & _ & _ & _ & MI).
    destruct ACC as (((_ & _ & _ & RHm & _) & _) & _).
    assert (HEAP1 : GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL1) g LBL1).
    { split; [exact ND|]. split; [| exact INJ].
      intros b Ib. destruct (HB b Ib) as (k & Lk & _). exists k. split; [exact Lk| exact (BMAP_IN _ _ _ _ Lk)]. }
    pose proof (GzMsgRoKitP.gz_error_x_not_ro DPSImg.psegsS RHEAP gz_defrep gz_infrep RHNR st m LB LBL1
                  (bmapS (DState.d_blocks d) LBL1) p g MI REP HEAP1 RHm) as XNR.
    destruct (GzMsgRoKitP.gz_ungetc_eof_lit_P m MI) as (slack & A0 & AE & BY & BR & LEN & RO & SL & SLB).
    assert (ME : GzReadM.msg_unexpected_eof = RoLitP.GzMsg.eof) by reflexivity.
    unfold GzUngetcSkipS2.eof_msg_pre. rewrite ME. rewrite ME in STR_EOF.
    exact (GzMsgRoKitP.gz_msg_some_ok DPSImg.psegsS SYS_B sched_fp str_out rclientS m AddrPS.a_gzungetc_2
             RoLitP.GzMsg.eof slack (LB ++ LBL1) (Z_to_bv 64 (q - 32)) tp (bmapS (DState.d_blocks d) LBL1) p g
             A0 AE BY BR LEN RO SL SLB STR_EOF XNR).
  Qed.
End EofMsg.

 
 
 
Section UngetcSkip.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables GZFETCH_DEPTH_S GZERROR_STACK_S : Z.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME DPSImg.psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RHEAP_TSYS : GzCallP.GZ_RHEAP_TSYS DPSImg.psegsS SYS_B RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GzCallP.GZ_RAUXV_TSYS DPSImg.psegsS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc DPSImg.psegsS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GzCallP.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GzCallP.GZ_TSYS_BELOW rc SYS_B RATPS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME DPSImg.psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME DPSImg.psegsS gz_infrep.
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc DPSImg.psegsS RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc DPSImg.psegsS rauxv_okS.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc DPSImg.psegsS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_NONCLIENT : GzRclientLaws.GZ_RPRES_NONCLIENT rpresS rclientS.
  Hypothesis GZ_RCLIENT_HEAP : GzRclientLaws.GZ_RCLIENT_HEAP RHEAP rclientS.
  Hypothesis GZ_BMAP_KEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis GZ_RHEAP_DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis GZ_GRANT_UNKEPT : GzGrantLaws.GZ_GRANT_UNKEPT RHEAP lbl_relS bmapS.
  Hypothesis GZ_LBL_NAMED : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT DPSImg.psegsS rpresS rclientS.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS : GzCallP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
   
  Hypothesis DEPTH0 : 0 <= GZFETCH_DEPTH_S.
  Hypothesis FETCH : @GzReadPW2C.gz_fetch_stmtPW2 rc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep AddrPS.f_gz_fetch GZFETCH_DEPTH_S.
   
  Hypothesis GZERROR_STACK_NN : 0 <= GZERROR_STACK_S.
  Hypothesis ERRD : @GzOpenS.gz_error_spec_s_stmtD rc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis RHNR : GzMsgRoKitP.RHEAP_NOT_RO DPSImg.psegsS RHEAP.
  Hypothesis STR_EOF : str_out AddrPS.a_gzungetc_2 (Z.of_nat (length GzReadM.msg_unexpected_eof) + 1).

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation skip_post := (GzUngetcSkipS.skip_post SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                                        bmapS gz_defrep gz_infrep).

  Lemma ungetc_skip_loop : forall (n f : nat) (p q lo B : Z) (g : gzst) (d : DS) (st : PState)
      (LB LBL : list block) (m : mem)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 sv0 sv1 sv2 : word) (F : bvmap 5 word) (fc : bv 32)
      (K : (Z * gzst) * DS -> PState -> machine_state -> Prop),
    (GzReadM.GZ_RD_FUEL <= f)%nat -> GzReadSkipNx.skip_nx f n g (ZHooksS.gs0 d) -> 0 < gz_skip g ->
    bv_unsigned s1 = p ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
      (Z.max GZFETCH_DEPTH_S GZERROR_STACK_S) (6 + GzReadPW2.GZFETCH_TICKS_W) m st d LB LBL ra (Z_to_bv 64 (q - 32))
      tp fc lo B ->
    mem_inv DPSImg.psegsS m ->
    GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m (Lof d LBL) p g ->
    GzStateP.gz_in_heap (Lof d LBL) g (LB ++ LBL) ->
    GzUngetcSkipS.skip_hinv g d ->
    rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> 0 <= q < 2 ^ 64 -> p + 248 <= lo ->
     
    (forall (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (g' : gzst)
            (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
       skip_post q tp LB LBL lo B p ra0 sv0 sv1 sv2 m d g st' d' m' LBL' fc' g' -> gz_skip g' = 0 ->
       evt DPSImg.psegsS (K ((0, g'), d') st')
         (MS (mkR ra' (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (-1))
                  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F' (Z_to_bv 64 (AddrPS.f_gzungetc + 264)) fc' None m' (seg_rom DPSImg.psegsS))) ->
     
    (forall (st' : PState) (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (g'' : gzst)
            (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
       skip_post q tp LB LBL lo B p ra0 sv0 sv1 sv2 m d g st' d' m' LBL' fc' g'' ->
       gz_have g'' = 0 -> gz_eof g'' <> 0 -> gz_avail_in g'' = 0 ->
       evt DPSImg.psegsS
         (K ((0, gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g'') (gz_next g'') (gz_pos g'') 0 g'')), d') st')
         (MS (mkR ra' (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (-1))
                  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F' (Z_to_bv 64 (AddrPS.f_gzungetc + 436)) fc' None m' (seg_rom DPSImg.psegsS))) ->
     
    (forall (st' : PState) (d' : DS) (m' m'' : mem) (LBL' : list block) (fc' : bv 32) (g' : gzst)
            (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
       skip_post q tp LB LBL lo B p ra0 sv0 sv1 sv2 m d g st' d' m' LBL' fc' g' -> gz_have g' = 0 ->
       Frame.munch [(q - 32, q)] m' m'' -> Frame.wmono DPSImg.psegsS m' m'' -> mem_inv DPSImg.psegsS m'' ->
       stk DPSImg.psegsS m'' lo q ->
       K ((-1, g'), d') st'
         (MS (mkR ra0 (Z_to_bv 64 q) gp tp t0' t1' t2' sv0 sv1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7' sv2
                  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F' (ret_pc ra0) fc' None m'' (seg_rom DPSImg.psegsS))) ->
    implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
        (fun hk => GzReadM.gz_skip_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     n f g) d) st K
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (gz_skip g)) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrPS.f_gzungetc + 196)) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros n f p q lo B g d st LB LBL m ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
      t5 t6 ra0 sv0 sv1 sv2 F fc K HF NX SK S1P PRE MI REP HEAP HI FRM Q64 PLO EXA EXB EXC.
    assert (DEPTH_NN : 0 <= Z.max GZFETCH_DEPTH_S GZERROR_STACK_S) by lia.
    pose proof (GzUngetcSkipFetchP.skip_fetch_turn SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  prelro0S bmapS gz_defrep gz_infrep GZFETCH_DEPTH_S GZERROR_STACK_S rclientS FETCH GZ_RPRES_TRANS
                  GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP GZ_BMAP_KEEP GZ_RHEAP_NODUP
                  GZ_RHEAP_DISJ GZ_GRANT_UNKEPT GZ_LBL_NAMED GZ_BMAP_LOOKUP GZ_RHEAP_BELOW DEPTH0 GZ_PRELRO_RPRES
                  GZ_RPRES_CLIENT GZ_TLS_CLIENT GZ_RHEAP_TLS GZ_RCLIENT_ABOVE GZ_SCHED_BELOW GZ_TSYS_BELOW) as FETCHT.
    pose proof (GzUngetcSkipEofP.skip_eofmsg_turn SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS
                  prelro0S rclientS bmapS gz_defrep gz_infrep GZFETCH_DEPTH_S GZERROR_STACK_S GZERROR_STACK_NN ERRD
                  GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT GZ_RHEAP_TLS GZ_RCLIENT_ABOVE GZ_RHEAP_BELOW
                  GZ_SCHED_BELOW GZ_TSYS_BELOW BMAP_IN GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT
                  GZ_RCLIENT_HEAP GZ_BMAP_KEEP GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_GRANT_UNKEPT GZ_LBL_NAMED GZ_BMAP_LOOKUP)
      as EOFT.
    exact (loop_entry SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS
             gz_defrep gz_infrep GZFETCH_DEPTH_S GZERROR_STACK_S GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW
             GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE
             GZ_TSYS_BELOW FDH FIH GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_RPRES_STK GZ_RPRES_WEAKEN BMAP_IN DEPTH_NN
             f q lo B p tp LB LBL ra0 sv0 sv1 sv2 m d g st ra fc gp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 K
             PRE Q64 PLO S1P EXA EXB REP HEAP HF FETCHT EOFT
             (eof_msg_pre_of_core SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out rclientS bmapS
                gz_defrep gz_infrep BMAP_IN RHNR STR_EOF q tp LB LBL lo B p ra0 sv0 sv1 sv2 m d g)
             EXC n NX SK HI MI FRM
             t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F).
  Qed.
End UngetcSkip.
