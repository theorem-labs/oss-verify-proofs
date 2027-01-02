(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzRdOpsM GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP AddrPS TrampSysStmt SysCellsP GzErrNullP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsNrP GzRdOpsNrUP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcCaseP GzUngetcErrP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzBmapLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdOpsP GzRclientLaws GzDpostNarrowP GzLoopAccP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsRdUP GzWalkKitP GzUngetcInvP GzUngetcRepP.
Import ListNotations.
Open Scope Z_scope.

Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section TailG.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZUNGETC_DEPTH_S : Z.
  Hypothesis HD32 : 32 <= GZUNGETC_DEPTH_S.
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc DPSImg.psegsS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc DPSImg.psegsS rpresS.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc DPSImg.psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME DPSImg.psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME DPSImg.psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME DPSImg.psegsS gz_infrep.
  Hypothesis BMAPIN : GzCallP.BMAP_IN bmapS.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc DPSImg.psegsS prelro0S.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RHEAP_HSTORE : @GzCallP.GZ_RHEAP_HSTORE rc DPSImg.psegsS RHEAP.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc DPSImg.psegsS rpresS.
  Hypothesis GZ_RAUXV_HSTORE : @GzCallP.GZ_RAUXV_HSTORE rc DPSImg.psegsS RHEAP rauxv_okS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RHEAP_DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Hypothesis GZ_RPRES_NONCLIENT : GzRclientLaws.GZ_RPRES_NONCLIENT rpresS rclientS.
  Hypothesis GZ_RCLIENT_HEAP : GzRclientLaws.GZ_RCLIENT_HEAP RHEAP rclientS.
   
  Variable str_out : Z -> Z -> Prop.
  Variable GZERROR_STACK_S : Z.
  Hypothesis GZERROR_STACK_NN : 0 <= GZERROR_STACK_S.
  Hypothesis ERRD : @GzOpenS.gz_error_spec_s_stmtD rc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
                      rauxv_okS str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep
                      GZERROR_STACK_S.
  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT DPSImg.psegsS rpresS rclientS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RCLIENT_ABOVE : GC.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_RAUXV_TSYS : GC.GZ_RAUXV_TSYS DPSImg.psegsS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RHEAP_TSYS : GC.GZ_RHEAP_TSYS DPSImg.psegsS SYS_B RHEAP RATPS.
  Hypothesis GZ_SCHED_APART_TSYS : GC.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GC.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GC.GZ_TSYS_BELOW rc SYS_B RATPS.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr DPSImg.psegsS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZ_RHEAP_NOT_RO : forall (st : PState) (LB : list block) (m : mem) (k : block) (a : Z),
    RHEAP st LB m -> In k LB -> blk_addr k <= a < blk_addr k + blk_size k ->
    Mem.ro_addr DPSImg.psegsS (Z_to_bv 64 a) = false.
  Hypothesis BKEEP : GC.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.

  #[local] Abbreviation ACC := (GzLoopAccP.acc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                                 bmapS).
  #[local] Abbreviation ug_post := (GzUngetcCaseP.ug_post SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
                               gz_defrep gz_infrep).
  #[local] Abbreviation ug_finish := (GzUngetcCaseP.ug_finish SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
      prelro0S bmapS gz_defrep gz_infrep GZUNGETC_DEPTH_S HD32 GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE
      GZ_RPRES_X GZ_RAUXV_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN rclientS GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP).
  #[local] Abbreviation ug_handle_disj := (GzUngetcCaseP.ug_handle_disj RHEAP GZ_RHEAP_DISJ).

   
  Lemma ug_tail_push_empty : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word) (fc : bv 32)
      (lo B q p c : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DPSImg.psegsS m_pre m ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 ->
    rw_cells DPSImg.psegsS m1 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DPSImg.psegsS m1 lo (q - 32) ->
    mem_inv DPSImg.psegsS m1 ->
    s0 = GzReadP.wz c -> 0 <= c < 2147483648 -> bv_unsigned s1 = p -> 0 < p ->
    gz_have g1 = 0 -> 0 < gz_size g1 ->
    evt DPSImg.psegsS
      (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B
         ((c, GzRdOpsM.gz_push_empty c g1), d1) st1)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 264)) fc1 None m1 (seg_rom DPSImg.psegsS)).
  Proof using HD32 GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE
    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP FDH FIH GZ_RHEAP_DISJ.
    intros m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HINV FR ST MI Hs0 Hc Hs1 HP0 Hhv Hsz.
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof PRE as PRE0.
    destruct PRE0 as ((_ & _ & _ & _ & _ & (_ & _ & HLOD & _ & _ & _) & _ & _ & HATOP & _) & _).
    rewrite USP in HLOD.
    pose proof ACC1 as ACC0. destruct ACC0 as (((_ & _ & _ & RH1 & _) & _) & _).
    set (L := bmapS (DState.d_blocks d1) LBL1) in *.
    pose proof HINV as (Hrh & Hrdw & Hmok & Hcp & Hea & Hsl & Hrg0).
    pose proof Hrh as Hrh0. destruct Hrh0 as (Hm & _ & Hbuf & _).
    destruct Hbuf as [(E0 & _)|(_ & bi & ii & bo & oo & Hin0 & Hli & Hout & Hlo)]; [lia|].
    pose proof Hrep1 as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hcl & L1 & L2 & L3 & L4 & Hrg & Hrest & _ & _ & Hap).
    pose proof HIH1 as (HND & HIN & HINJ).
    destruct Hself as (kS & LkS & AkS & SkS).
    destruct (HIN (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (kS' & LkS' & IkS).
    rewrite LkS in LkS'. injection LkS' as <-.
    pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kS RH1 IkS) as (BS0 & BS1 & BS2).
    destruct Hrest as (_ & _ & _ & Hbo & _).
    assert (HB1 : gz_bufs g1 = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
    destruct (Hbo HB1) as [_ HBO]. rewrite Hout in HBO.
    unfold gz_out_live in HBO. rewrite Hm, Z.eqb_refl, Hhv in HBO. cbn [Z.ltb Z.compare fst snd] in HBO.
    pose proof HBO as HBO0. destruct HBO0 as ((kO & LkO & AkO & SkO) & _).
    pose proof (GzStateP.in_owned_out g1 bo oo Hout) as IOo.
    assert (IOb : In bo (gz_blks g1)) by exact (GzUngetcRepP.owned_blks g1 bo IOo).
    destruct (HIN _ IOb) as (kO' & LkO' & IkO). rewrite LkO in LkO'. injection LkO' as <-.
    pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kO RH1 IkO) as (BO0 & BO1 & BO2).
    pose proof (Hap bo kO IOo LkO) as APo.
    destruct (GzUngetcCaseP.ug_buf_byte m1 L bo oo oa (2 * gz_size g1 - 1) HBO ltac:(lia)) as [bt Hbt].
    replace (oa + (2 * gz_size g1 - 1)) with (oa + 2 * gz_size g1 - 1) in Hbt by lia.
    assert (Hs0s : 0 <= bv_signed s0)
      by (rewrite Hs0; unfold GzReadP.wz; rewrite GzUngetcCaseP.ug_signed64 by lia; lia).
    eapply GzRdOpsRdUP.gzungetc_have0_machine; [exact Hs1 | exact Hm | exact Hcl | exact L1 | exact L2 | exact L3
      | exact L4 | exact Hs0s | exact Hhv |].
    intros a1z.
    eapply GzRdOpsRdUP.gzungetc_pushe_machine with (lo := lo) (q := q); [exact Hs1 | exact Hm | exact Hcl | exact L1
      | exact L2 | exact L3 | exact L4 | exact Hhv | pose proof (GzUngetcCaseP.ug_size_bound g1 Hrh); lia | lia | exact Hbt
      | lia | lia | lia | exact HP0 | lia | lia | exact ST | exact FR | exact MI |].
    intros m' a0' a1' a2' MU' WM' MI' ST' Hc' Hby' Ea0. subst a0'.
    pose proof (GzUngetcInvP.ungetc_inv_push_empty c g1 Hc HINV Hsz Hhv) as HINV'.
    assert (Hcs : Z_to_bv 8 (bv_unsigned s0) = Z_to_bv 8 c).
    { rewrite Hs0. unfold GzReadP.wz. rewrite unsigned_lit by lia. reflexivity. }
    rewrite Hcs in Hby'.
    assert (HNS : bo <> gz_self g1).
    { intros E. subst bo. rewrite LkS in LkO. injection LkO as <-. lia. }
    assert (HSW : forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g1) a) -> 0 <= a < ATOP).
    { intros a [Ha | (b & k & Ib & Lb & Hk)]; [lia|].
      destruct (HIN b (GzUngetcRepP.owned_blks g1 b Ib)) as (k' & Lk' & Ik). rewrite Lb in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k RH1 Ik) as (K0 & K1 & K2). lia. }
    assert (Hreph : GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m' L p (GzRdOpsM.gz_push_empty c g1)).
    { apply (GzUngetcRepP.ungetc_rep_push_empty gz_defrep gz_infrep FDH FIH m1 m' L p g1 c pa ma ia oa nx
               (oa + (2 * gz_size g1 - 1)) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep1 Hc HINV Hsz Hhv Hcl).
      - rewrite (GzUngetcRepP.ungetc_cells_push_empty c g1 pa ma ia oa (oa + (2 * gz_size g1 - 1)) st0 jk hw ef rs fn ni
                   no ao pad1 pad2 zr1 zr2 Hrg). exact Hc'.
      - rewrite <- AkO. exact BO0.
      - exact Hby'.
      - intros a Ha Hw Hb. pose proof (HSW a Ha) as HA. unfold gz_state_w in Hw.
        apply (GzUngetcCaseP.ug_agree4 m1 m1 m' q p (oa + 2 * gz_size g1 - 1) (oa + 2 * gz_size g1) a
                 (Frame.munch_refl [(q - 32, q)] m1) MU').
        + clear - HA HATOP HLOD HD32 Q64. lia.
        + clear - HA HATOP HLOD HD32. lia.
        + intros H. apply Hw. left. clear - H. lia.
        + intros H. apply Hw. left. clear - H. lia.
        + intros H. apply Hb. clear - H. lia.
      - exact WM'.
      - exact HND.
      - intros b1 b2 k1 k2 I1 I2 NE L1' L2'.
        exact (ug_handle_disj st1 (LB ++ LBL1) m1 L g1 RH1 HIH1 b1 b2 k1 k2 I1 I2 NE L1' L2'). }
    assert (HW2 : forall a, ((p <= a < p + 24) \/ (p + 92 <= a < p + 96)
                             \/ (oa + 2 * gz_size g1 - 1 <= a < oa + 2 * gz_size g1)) -> gzfp L p g1 a).
    { intros a [Ha | [Ha | Ha]]; [left; lia | left; lia |].
      right. exists bo, kO. split; [exact IOb|]. split; [exact HNS|]. split; [exact LkO|]. lia. }
    assert (HST : forall x : word, ~ (q - 32 <= bv_unsigned x < q) ->
                  ~ ((p <= bv_unsigned x < p + 24) \/ (p + 92 <= bv_unsigned x < p + 96)
                     \/ (oa + 2 * gz_size g1 - 1 <= bv_unsigned x < oa + 2 * gz_size g1)) -> m' x = m1 x).
    { intros xw H1 H2.
      apply (GzUngetcCaseP.ug_agree4w m1 m1 m' q p (oa + 2 * gz_size g1 - 1) (oa + 2 * gz_size g1) xw
               (Frame.munch_refl [(q - 32, q)] m1) MU' H1);
        intros H; apply H2; [left; exact H | right; left; exact H | right; right; exact H]. }
    destruct HINV' as (Rh' & Rw' & _ & Rc' & _ & R0' & _).
    destruct (ug_finish m_pre m m1 m' st d LB LBL ra0 tp fc lo B q p g st1 d1 LBL1 fc1 g1 (GzRdOpsM.gz_push_empty c g1)
                (fun a => (p <= a < p + 24) \/ (p + 92 <= a < p + 96)
                          \/ (oa + 2 * gz_size g1 - 1 <= a < oa + 2 * gz_size g1)) c
                Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HW2 HST WM' MI' ST' Hreph Rh' Rw' Rc' R0')
      as (PC & PK & PH).
    unfold GzUngetcCaseP.ug_post. cbv beta iota.
    exists t0, t1, t2, a1', a2', a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc1, m', LBL1.
    split; [rewrite Hs0; reflexivity|].
    exact (conj PC (conj PK PH)).
  Qed.

   
  Lemma ug_buf_byte_front : forall (m : mem) L bo (oo : list Z) a lo hi,
    buf_ok DPSImg.psegsS m L (Some (bo, oo)) a lo hi -> 0 < lo ->
    exists b, rw_cells DPSImg.psegsS m (a + lo - 1) [C1 b].
  Proof using.
    intros m L bo oo a lo hi (HB & Hlh & Hh & j1 & j2 & Hc) Hlo.
    pose proof Hc as Hc0. destruct Hc0 as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (Lj1 & _).
    change [CB (Z.to_nat lo) j1; CB (Z.to_nat (hi - lo)) (zbytes (gz_slice oo lo hi)); CB (length oo - Z.to_nat hi) j2]
      with ([CB (Z.to_nat lo) j1] ++ [CB (Z.to_nat (hi - lo)) (zbytes (gz_slice oo lo hi));
                                      CB (length oo - Z.to_nat hi) j2]) in Hc.
    apply GzRdOpsRdUP.rd_split2 in Hc as [C1' _].
    set (k := Z.to_nat (lo - 1)).
    assert (NE : nth k j1 (Z_to_bv 8 0) = nth 0 (skipn k j1) (Z_to_bv 8 0)).
    { rewrite <- (firstn_skipn k j1) at 1. rewrite app_nth2 by (rewrite length_firstn; lia).
      rewrite length_firstn. f_equal. lia. }
    assert (E : skipn k j1 = [nth k j1 (Z_to_bv 8 0)]).
    { assert (LS : length (skipn k j1) = 1%nat) by (rewrite length_skipn; lia).
      rewrite NE. destruct (skipn k j1) as [|x [|y r]]; cbn in LS |- *; [lia | reflexivity | lia]. }
    exists (nth k j1 (Z_to_bv 8 0)).
    assert (C2 : rw_cells DPSImg.psegsS m a ([CB k (firstn k j1)] ++ [C1 (nth k j1 (Z_to_bv 8 0))])).
    { eapply rw_cells_recast; [exact C1' | | |].
      - cbn [cells_wf cell_wf app]. rewrite length_firstn. repeat split; lia.
      - cbn [cells_bytes cbytes app]. rewrite app_nil_r. rewrite <- E. rewrite firstn_skipn. reflexivity.
      - cbn [cells_size csize app]. lia. }
    apply GzRdOpsRdUP.rd_split2 in C2 as [_ C3].
    apply (GzRdOpsRdUP.rd_cells_base m _ _ _ C3). cbn [cells_size csize]. lia.
  Qed.

  

  Lemma ug_tail_push : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word) (fc : bv 32)
      (lo B q p c : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DPSImg.psegsS m_pre m ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 ->
    rw_cells DPSImg.psegsS m1 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DPSImg.psegsS m1 lo (q - 32) ->
    mem_inv DPSImg.psegsS m1 ->
    s0 = GzReadP.wz c -> 0 <= c < 2147483648 -> bv_unsigned s1 = p -> 0 < p ->
    0 < gz_have g1 < 2 * gz_size g1 -> gz_next g1 <> 0 ->
    evt DPSImg.psegsS
      (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B
         ((c, GzRdOpsM.gz_push c g1), d1) st1)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 264)) fc1 None m1 (seg_rom DPSImg.psegsS)).
  Proof using HD32 GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE
    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP FDH FIH GZ_RHEAP_DISJ.
    intros m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HINV FR ST MI Hs0 Hc Hs1 HP0 Hhv
      Hnx.
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof PRE as PRE0.
    destruct PRE0 as ((_ & _ & _ & _ & _ & (_ & _ & HLOD & _ & _ & _) & _ & _ & HATOP & _) & _).
    rewrite USP in HLOD.
    pose proof ACC1 as ACC0. destruct ACC0 as (((_ & _ & _ & RH1 & _) & _) & _).
    set (L := bmapS (DState.d_blocks d1) LBL1) in *.
    pose proof HINV as (Hrh & Hrdw & Hmok & Hcp & Hea & Hsl & Hrg0).
    pose proof Hrh as Hrh0. destruct Hrh0 as (Hm & _ & Hbuf & Hh0 & Hnh & _).
    destruct (Hnh ltac:(lia)) as [Hn0 Hnh2].
    assert (Hn1 : 0 < gz_next g1) by lia.
    destruct Hbuf as [(E0 & _)|(_ & bi & ii & bo & oo & Hin0 & Hli & Hout & Hlo)]; [lia|].
    pose proof Hrep1 as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hcl & L1 & L2 & L3 & L4 & Hrg & Hrest & _ & _ & Hap).
    pose proof HIH1 as (HND & HIN & HINJ).
    destruct Hself as (kS & LkS & AkS & SkS).
    destruct (HIN (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (kS' & LkS' & IkS).
    rewrite LkS in LkS'. injection LkS' as <-.
    pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kS RH1 IkS) as (BS0 & BS1 & BS2).
    destruct Hrest as (_ & _ & _ & Hbo & _).
    assert (HB1 : gz_bufs g1 = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
    destruct (Hbo HB1) as [_ HBO]. rewrite Hout in HBO.
    unfold gz_out_live in HBO. rewrite Hm, Z.eqb_refl in HBO.
    replace (0 <? gz_have g1) with true in HBO by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd] in HBO.
    pose proof HBO as HBO0. destruct HBO0 as ((kO & LkO & AkO & SkO) & _).
    pose proof (GzStateP.in_owned_out g1 bo oo Hout) as IOo.
    assert (IOb : In bo (gz_blks g1)) by exact (GzUngetcRepP.owned_blks g1 bo IOo).
    destruct (HIN _ IOb) as (kO' & LkO' & IkO). rewrite LkO in LkO'. injection LkO' as <-.
    pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kO RH1 IkO) as (BO0 & BO1 & BO2).
    pose proof (Hap bo kO IOo LkO) as APo.
    destruct (ug_buf_byte_front m1 L bo oo oa (gz_next g1) (gz_next g1 + gz_have g1) HBO Hn1) as [bt Hbt].
    assert (Hs0s : 0 <= bv_signed s0)
      by (rewrite Hs0; unfold GzReadP.wz; rewrite GzUngetcCaseP.ug_signed64 by lia; lia).
    pose proof (GzUngetcCaseP.ug_size_bound g1 Hrh) as HSB.
    eapply GzRdOpsRdUP.gzungetc_test_machine; [exact Hs1 | exact Hm | exact Hcl | exact L1 | exact L2 | exact L3
      | exact L4 | exact Hs0s | lia | lia | |].
    { intros Hfull. exfalso. lia. }
    intros _ a0x a1x a2x Ea0x Ea1x.
    eapply GzRdOpsRdUP.gzungetc_push_machine with (lo := lo) (q := q); [exact Hs1 | exact Hm | exact Hcl | exact L1
      | exact L2 | exact L3 | exact L4 | lia | exact Hn1 | lia | lia | exact Ea1x | lia | exact Hbt
      | lia | lia | lia | exact HP0 | lia | lia | exact ST | exact FR | exact MI |].
    intros m' a0' a1' a2' a3' a4' MU' WM' MI' ST' Hc' Hby' Ea0. subst a0'.
    pose proof (GzUngetcInvP.ungetc_inv_push c g1 Hc HINV Hhv Hn1) as HINV'.
    assert (Hcs : Z_to_bv 8 (bv_unsigned s0) = Z_to_bv 8 c).
    { rewrite Hs0. unfold GzReadP.wz. rewrite unsigned_lit by lia. reflexivity. }
    rewrite Hcs in Hby'.
    assert (HNS : bo <> gz_self g1).
    { intros E. subst bo. rewrite LkS in LkO. injection LkO as <-. lia. }
    assert (HSW : forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g1) a) -> 0 <= a < ATOP).
    { intros a [Ha | (b & k & Ib & Lb & Hk)]; [lia|].
      destruct (HIN b (GzUngetcRepP.owned_blks g1 b Ib)) as (k' & Lk' & Ik). rewrite Lb in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k RH1 Ik) as (K0 & K1 & K2). lia. }
    assert (Hreph : GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m' L p (GzRdOpsM.gz_push c g1)).
    { apply (GzUngetcRepP.ungetc_rep_push gz_defrep gz_infrep FDH FIH m1 m' L p g1 c pa ma ia oa nx
               (oa + (gz_next g1 - 1)) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep1 Hc HINV Hhv Hn1 Hcl).
      - rewrite (GzUngetcRepP.ungetc_cells_push c g1 pa ma ia oa (oa + (gz_next g1 - 1)) st0 jk hw ef rs fn ni
                   no ao pad1 pad2 zr1 zr2 Hrg). exact Hc'.
      - lia.
      - exact Hby'.
      - intros a Ha Hw Hb. pose proof (HSW a Ha) as HA. unfold gz_state_w in Hw.
        apply (GzUngetcCaseP.ug_agree4 m1 m1 m' q p (oa + gz_next g1 - 1) (oa + gz_next g1) a
                 (Frame.munch_refl [(q - 32, q)] m1) MU').
        + clear - HA HATOP HLOD HD32 Q64. lia.
        + clear - HA HATOP HLOD HD32. lia.
        + intros H. apply Hw. left. clear - H. lia.
        + intros H. apply Hw. left. clear - H. lia.
        + intros H. apply Hb. clear - H. lia.
      - exact WM'.
      - exact HND.
      - intros b1 b2 k1 k2 I1 I2 NE L1' L2'.
        exact (ug_handle_disj st1 (LB ++ LBL1) m1 L g1 RH1 HIH1 b1 b2 k1 k2 I1 I2 NE L1' L2'). }
    assert (HW2 : forall a, ((p <= a < p + 24) \/ (p + 92 <= a < p + 96)
                             \/ (oa + gz_next g1 - 1 <= a < oa + gz_next g1)) -> gzfp L p g1 a).
    { intros a [Ha | [Ha | Ha]]; [left; lia | left; lia |].
      right. exists bo, kO. split; [exact IOb|]. split; [exact HNS|]. split; [exact LkO|]. lia. }
    assert (HST : forall x : word, ~ (q - 32 <= bv_unsigned x < q) ->
                  ~ ((p <= bv_unsigned x < p + 24) \/ (p + 92 <= bv_unsigned x < p + 96)
                     \/ (oa + gz_next g1 - 1 <= bv_unsigned x < oa + gz_next g1)) -> m' x = m1 x).
    { intros xw H1 H2.
      apply (GzUngetcCaseP.ug_agree4w m1 m1 m' q p (oa + gz_next g1 - 1) (oa + gz_next g1) xw
               (Frame.munch_refl [(q - 32, q)] m1) MU' H1);
        intros H; apply H2; [left; exact H | right; left; exact H | right; right; exact H]. }
    destruct HINV' as (Rh' & Rw' & _ & Rc' & _ & R0' & _).
    destruct (ug_finish m_pre m m1 m' st d LB LBL ra0 tp fc lo B q p g st1 d1 LBL1 fc1 g1 (GzRdOpsM.gz_push c g1)
                (fun a => (p <= a < p + 24) \/ (p + 92 <= a < p + 96)
                          \/ (oa + gz_next g1 - 1 <= a < oa + gz_next g1)) c
                Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HW2 HST WM' MI' ST' Hreph Rh' Rw' Rc' R0')
      as (PC & PK & PH).
    unfold GzUngetcCaseP.ug_post. cbv beta iota.
    exists t0, t1, t2, a1', a2', a3', a4', a5, a6, a7, t3, t4, t5, t6, F, fc1, m', LBL1.
    split; [rewrite Hs0; reflexivity|].
    exact (conj PC (conj PK PH)).
  Qed.

   
  Lemma ug_buf_whole : forall (m : mem) L bo (oo : list Z) a lo hi,
    buf_ok DPSImg.psegsS m L (Some (bo, oo)) a lo hi ->
    exists o, length o = length oo /\ rw_cells DPSImg.psegsS m a [CB (length oo) o].
  Proof using.
    intros m L bo oo a lo hi (HB & Hlh & Hh & j1 & j2 & Hc).
    pose proof Hc as Hc0. destruct Hc0 as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (Lj1 & LX & Lj2 & _).
    exists (j1 ++ zbytes (gz_slice oo lo hi) ++ j2).
    assert (LO : length (j1 ++ zbytes (gz_slice oo lo hi) ++ j2) = length oo) by (rewrite !length_app; lia).
    split; [exact LO|].
    eapply rw_cells_recast; [exact Hc | | |].
    - cbn [cells_wf cell_wf]. split; [exact LO | exact I].
    - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
    - cbn [cells_size csize]. lia.
  Qed.

  

  Lemma ug_tail_slide_push : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word)
      (fc : bv 32) (lo B q p c : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DPSImg.psegsS m_pre m ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 ->
    rw_cells DPSImg.psegsS m1 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DPSImg.psegsS m1 lo (q - 32) ->
    mem_inv DPSImg.psegsS m1 ->
    s0 = GzReadP.wz c -> 0 <= c < 2147483648 -> bv_unsigned s1 = p -> 0 < p ->
    0 < gz_have g1 < 2 * gz_size g1 -> gz_next g1 = 0 ->
    evt DPSImg.psegsS
      (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B
         ((c, GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g1)), d1) st1)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 264)) fc1 None m1 (seg_rom DPSImg.psegsS)).
  Proof using HD32 GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE
    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP FDH FIH GZ_RHEAP_DISJ.
    intros m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HINV FR ST MI Hs0 Hc Hs1 HP0 Hhv
      Hnx0.
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof PRE as PRE0.
    destruct PRE0 as ((_ & _ & _ & _ & _ & (_ & _ & HLOD & _ & _ & _) & _ & _ & HATOP & _) & _).
    rewrite USP in HLOD.
    pose proof ACC1 as ACC0. destruct ACC0 as (((_ & _ & _ & RH1 & _) & _) & _).
    set (L := bmapS (DState.d_blocks d1) LBL1) in *.
    pose proof HINV as (Hrh & Hrdw & Hmok & Hcp & Hea & Hsl & Hrg0).
    pose proof Hrh as Hrh0. destruct Hrh0 as (Hm & _ & Hbuf & Hh0 & Hnh & _).
    destruct Hbuf as [(E0 & _)|(_ & bi & ii & bo & oo & Hin0 & Hli & Hout & Hlo)]; [lia|].
    pose proof Hrep1 as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hcl & L1 & L2 & L3 & L4 & Hrg & Hrest & _ & _ & Hap).
    pose proof HIH1 as (HND & HIN & HINJ).
    destruct Hself as (kS & LkS & AkS & SkS).
    destruct (HIN (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (kS' & LkS' & IkS).
    rewrite LkS in LkS'. injection LkS' as <-.
    pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kS RH1 IkS) as (BS0 & BS1 & BS2).
    destruct Hrest as (_ & _ & _ & Hbo & _).
    assert (HB1 : gz_bufs g1 = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
    destruct (Hbo HB1) as [_ HBO]. rewrite Hout in HBO.
    unfold gz_out_live in HBO. rewrite Hm, Z.eqb_refl in HBO.
    replace (0 <? gz_have g1) with true in HBO by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd] in HBO.
    pose proof HBO as HBO0. destruct HBO0 as ((kO & LkO & AkO & SkO) & _).
    pose proof (GzStateP.in_owned_out g1 bo oo Hout) as IOo.
    assert (IOb : In bo (gz_blks g1)) by exact (GzUngetcRepP.owned_blks g1 bo IOo).
    destruct (HIN _ IOb) as (kO' & LkO' & IkO). rewrite LkO in LkO'. injection LkO' as <-.
    pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kO RH1 IkO) as (BO0 & BO1 & BO2).
    pose proof (Hap bo kO IOo LkO) as APo.
    destruct (ug_buf_whole m1 L bo oo oa (gz_next g1) (gz_next g1 + gz_have g1) HBO) as (o & Lo & Hwhole).
    set (w := length oo) in *.
    set (n := Z.to_nat (gz_have g1)).
    assert (HN : gz_have g1 = Z.of_nat n) by (subst n; lia).
    assert (HW : 2 * gz_size g1 = Z.of_nat w) by lia.
    assert (Hs0s : 0 <= bv_signed s0)
      by (rewrite Hs0; unfold GzReadP.wz; rewrite GzUngetcCaseP.ug_signed64 by lia; lia).
    pose proof (GzUngetcCaseP.ug_size_bound g1 Hrh) as HSB.
    eapply GzRdOpsRdUP.gzungetc_test_machine; [exact Hs1 | exact Hm | exact Hcl | exact L1 | exact L2 | exact L3
      | exact L4 | exact Hs0s | lia | lia | |].
    { intros Hfull. exfalso. lia. }
    intros _ a0x a1x a2x Ea0x Ea1x.
    eapply GzRdOpsRdUP.gzungetc_slide_machine with (lo := lo) (q := q) (o := o) (w := w) (n := n) (d := Z_to_bv 8 0);
      [exact Hs1 | exact Hm | exact Hcl | exact L1 | exact L2 | exact L3 | exact L4 | exact HN | exact HW | lia | lia
      | exact Lo | lia | exact Hnx0 | exact Ea0x | exact Ea1x | lia | lia | lia | lia | exact HP0 | lia | lia
      | exact ST | exact FR | exact MI | exact Hwhole |].
    intros m' a0' a1' a2' a3' a4' MU' WM' MI' ST' Hc' Hb' Ea0. subst a0'.
    pose proof (GzUngetcInvP.ungetc_inv_slide_push c g1 Hc HINV Hhv Hnx0) as HINV'.
    assert (Hcs : Z_to_bv 8 (bv_unsigned s0) = Z_to_bv 8 c).
    { rewrite Hs0. unfold GzReadP.wz. rewrite unsigned_lit by lia. reflexivity. }
    rewrite Hcs in Hb'.
    assert (HNS : bo <> gz_self g1).
    { intros E. subst bo. rewrite LkS in LkO. injection LkO as <-. lia. }
    assert (HSW : forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g1) a) -> 0 <= a < ATOP).
    { intros a [Ha | (b & k & Ib & Lb & Hk)]; [lia|].
      destruct (HIN b (GzUngetcRepP.owned_blks g1 b Ib)) as (k' & Lk' & Ik). rewrite Lb in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k RH1 Ik) as (K0 & K1 & K2). lia. }
    assert (Hreph : GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m' L p (GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g1))).
    { apply (GzUngetcRepP.ungetc_rep_slide_push gz_defrep gz_infrep FDH FIH m1 m' L p g1 c o w n pa ma ia oa nx
               (oa + (Z.of_nat (w - n) - 1)) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep1 Hc HINV Hhv Hnx0 HN HW Hcl).
      - rewrite (GzUngetcRepP.ungetc_cells_slide_push c g1 w n pa ma ia oa (oa + (Z.of_nat (w - n) - 1)) st0 jk hw ef rs
                   fn ni no ao pad1 pad2 zr1 zr2 Hrg HN HW ltac:(lia)). exact Hc'.
      - lia.
      - exact Hwhole.
      - exact Hb'.
      - intros a Ha Hw Hb. pose proof (HSW a Ha) as HA. unfold gz_state_w in Hw.
        apply (GzUngetcCaseP.ug_agree4 m1 m1 m' q p oa (oa + Z.of_nat w) a (Frame.munch_refl [(q - 32, q)] m1) MU').
        + clear - HA HATOP HLOD HD32 Q64. lia.
        + clear - HA HATOP HLOD HD32. lia.
        + intros H. apply Hw. left. clear - H. lia.
        + intros H. apply Hw. left. clear - H. lia.
        + exact Hb.
      - exact WM'.
      - exact HND.
      - intros b1 b2 k1 k2 I1 I2 NE L1' L2'.
        exact (ug_handle_disj st1 (LB ++ LBL1) m1 L g1 RH1 HIH1 b1 b2 k1 k2 I1 I2 NE L1' L2'). }
    assert (HW2 : forall a, ((p <= a < p + 24) \/ (p + 92 <= a < p + 96) \/ (oa <= a < oa + Z.of_nat w)) -> gzfp L p g1 a).
    { intros a [Ha | [Ha | Ha]]; [left; lia | left; lia |].
      right. exists bo, kO. split; [exact IOb|]. split; [exact HNS|]. split; [exact LkO|]. lia. }
    assert (HST : forall x : word, ~ (q - 32 <= bv_unsigned x < q) ->
                  ~ ((p <= bv_unsigned x < p + 24) \/ (p + 92 <= bv_unsigned x < p + 96)
                     \/ (oa <= bv_unsigned x < oa + Z.of_nat w)) -> m' x = m1 x).
    { intros xw H1 H2.
      apply (GzUngetcCaseP.ug_agree4w m1 m1 m' q p oa (oa + Z.of_nat w) xw (Frame.munch_refl [(q - 32, q)] m1) MU' H1);
        intros H; apply H2; [left; exact H | right; left; exact H | right; right; exact H]. }
    destruct HINV' as (Rh' & Rw' & _ & Rc' & _ & R0' & _).
    destruct (ug_finish m_pre m m1 m' st d LB LBL ra0 tp fc lo B q p g st1 d1 LBL1 fc1 g1
                (GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g1))
                (fun a => (p <= a < p + 24) \/ (p + 92 <= a < p + 96) \/ (oa <= a < oa + Z.of_nat w)) c
                Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HW2 HST WM' MI' ST' Hreph Rh' Rw' Rc' R0')
      as (PC & PK & PH).
    unfold GzUngetcCaseP.ug_post. cbv beta iota.
    exists t0, t1, t2, a1', a2', a3', a4', a5, a6, a7, t3, t4, t5, t6, F, fc1, m', LBL1.
    split; [rewrite Hs0; reflexivity|].
    exact (conj PC (conj PK PH)).
  Qed.

  #[local] Abbreviation ug_tail_cneg := (GzUngetcCaseP.ug_tail_cneg SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
      rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep GZUNGETC_DEPTH_S HD32 GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW
      FDH FIH GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN rclientS
      GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP).
  #[local] Abbreviation ug_tail_full_serious := (GzUngetcCaseP.ug_tail_full_serious SYS_B RHEAP rpresS lbl_relS sched_rep
      sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep GZUNGETC_DEPTH_S HD32 GZ_RHEAP_BELOW GZ_SCHED_FRAME
      GZ_SCHED_BELOW FDH FIH GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN
      rclientS GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP).

   
  #[local] Abbreviation ROOM_ERR_ACC_E3 := (GzUngetcErrP.ungetc_room_err_acc' SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
      rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZERROR_STACK_S GZUNGETC_DEPTH_S
      GzRdOpsP.GZUNGETC_TICKS_W GZERROR_STACK_NN ERRD GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RPRES_STK GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_TLS_CLIENT GZ_RHEAP_TLS0 TLSB0 GZ_RCLIENT_ABOVE BMAPIN GZ_HEAP_APART_XSYS GZ_RAUXV_TSYS GZ_RHEAP_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW FDH FIH GZ_STR_OUT_RO GZ_RHEAP_NOT_RO GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP).

  

  Lemma ug_tail_full_room : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word)
      (fc : bv 32) (lo B q p c : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DPSImg.psegsS m_pre m ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 ->
    rw_cells DPSImg.psegsS m1 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DPSImg.psegsS m1 lo (q - 32) ->
    mem_inv DPSImg.psegsS m1 ->
    s0 = GzReadP.wz c -> 0 <= c < 2147483648 -> bv_unsigned s1 = p -> 0 < p ->
    mem_inv DPSImg.psegsS m -> rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    stk DPSImg.psegsS m lo (q - 32) ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g ->
    GZERROR_STACK_S + 32 <= GZUNGETC_DEPTH_S -> DState.d_alloc_n d1 + 1 < 2 ^ 31 ->
    GzBoundS.gz_lowU g1 -> GzUngetcErrP.ue_file_ok g1 d1 ->
    gz_have g1 = 2 * gz_size g1 -> 0 < gz_size g1 -> GzReadM.gz_serious g1 = false ->
    implM DPSImg.psegsS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room))
                                 (fun g4 => ZIface.sret (-1, g4))) d1) st1
      (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 264)) fc1 None m1 (seg_rom DPSImg.psegsS)).
  Proof using GZERROR_STACK_NN ERRD GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RPRES_STK GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_TLS_CLIENT GZ_RHEAP_TLS0 TLSB0 GZ_RCLIENT_ABOVE BMAPIN GZ_HEAP_APART_XSYS GZ_RAUXV_TSYS GZ_RHEAP_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW FDH FIH GZ_STR_OUT_RO GZ_RHEAP_NOT_RO GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP.
    intros m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HINV FR ST MI Hs0 Hc Hs1 HP0
      MI0 FR0 ST0 HEAP0 REP0 DST TKB LOW FOK Hfull Hsz Hser.
    pose proof HINV as (Hrh & _).
    pose proof Hrh as Hrh0. destruct Hrh0 as (Hm & _).
    pose proof Hrep1 as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hcl & L1 & L2 & L3 & L4 & _).
    assert (HERR : gz_err g1 = 0 \/ gz_err g1 = -5).
    { destruct (Z.eq_dec (gz_err g1) 0) as [E|E]; [left; exact E|].
      destruct (Z.eq_dec (gz_err g1) (-5)) as [E5|E5]; [right; exact E5|].
      rewrite (GzUngetcCaseP.ug_serious_of g1 E E5) in Hser. discriminate. }
    assert (Hs0s : 0 <= bv_signed s0)
      by (rewrite Hs0; unfold GzReadP.wz; rewrite GzUngetcCaseP.ug_signed64 by lia; lia).
    pose proof (GzUngetcCaseP.ug_have_bound g1 Hrh) as HHB.
    pose proof (GzUngetcCaseP.ug_size_bound g1 Hrh) as HSB.
    apply (implM_evt DPSImg.psegsS _ _ _
             (fun ms' => exists a0x a1x a2x : word,
                ms' = MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0x a1x a2x a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                              s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 292)) fc1 None m1
                         (seg_rom DPSImg.psegsS))).
    - eapply GzRdOpsRdUP.gzungetc_test_machine; [exact Hs1 | exact Hm | exact Hcl | exact L1 | exact L2 | exact L3
        | exact L4 | exact Hs0s | lia | lia | |].
      + intros _ a0x a1x a2x. apply evt_done. exists a0x, a1x, a2x. reflexivity.
      + intros Hne. exfalso. exact (Hne Hfull).
    - intros ms' (a0x & a1x & a2x & ->).
      assert (Es0 : s0 = Z_to_bv 64 c) by (rewrite Hs0; reflexivity).
      assert (Es1 : s1 = Z_to_bv 64 p) by (rewrite <- Hs1; symmetry; apply Z_to_bv_bv_unsigned).
      rewrite Es0, Es1.
      exact (ROOM_ERR_ACC_E3 ra0 ra gp tp t0 t1 t2 sv0 sv1 sv2 a0x a1x a2x a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc fc1 m_pre m m1 st st1 d d1 LB LBL LBL1 p c q lo B g g1
               PRE MUp WMp MI0 FR0 ST0 HEAP0 REP0 ACC1 Hrep1 HIH1 HINV LOW FOK FR ST MI DST TKB Hfull Hsz HERR).
  Qed.

  

  Lemma ug_tail_all : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word) (fc : bv 32)
      (lo B q p c : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DPSImg.psegsS m_pre m ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 ->
    rw_cells DPSImg.psegsS m1 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DPSImg.psegsS m1 lo (q - 32) ->
    mem_inv DPSImg.psegsS m1 ->
    s0 = GzReadP.wz c -> - 2147483648 <= c < 2147483648 -> bv_unsigned s1 = p -> 0 < p ->
    mem_inv DPSImg.psegsS m -> rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    stk DPSImg.psegsS m lo (q - 32) ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g ->
    GZERROR_STACK_S + 32 <= GZUNGETC_DEPTH_S -> DState.d_alloc_n d1 + 1 < 2 ^ 31 ->
    GzBoundS.gz_lowU g1 -> GzUngetcErrP.ue_file_ok g1 d1 ->
    0 < gz_size g1 ->
    implM DPSImg.psegsS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => if c <? 0 then ZIface.sret (-1, g1)
                    else if gz_have g1 =? 0 then ZIface.sret (c, GzRdOpsM.gz_push_empty c g1)
                    else if gz_have g1 =? 2 * gz_size g1 then
                      if GzReadM.gz_serious g1 then ZIface.sret (-1, g1)
                      else ZIface.sbind (GzErrorS.gz_error_h hk g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room))
                                        (fun g4 => ZIface.sret (-1, g4))
                    else ZIface.sret (c, GzRdOpsM.gz_push c (if gz_next g1 =? 0 then GzRdOpsM.gz_slide g1 else g1))) d1)
      st1
      (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 264)) fc1 None m1 (seg_rom DPSImg.psegsS)).
  Proof using HD32 GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE
    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP FDH FIH GZ_RHEAP_DISJ
    GZERROR_STACK_NN ERRD GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RPRES_STK GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_TLS_CLIENT GZ_RHEAP_TLS0 TLSB0 GZ_RCLIENT_ABOVE BMAPIN GZ_HEAP_APART_XSYS GZ_RAUXV_TSYS GZ_RHEAP_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW FDH FIH GZ_STR_OUT_RO GZ_RHEAP_NOT_RO GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP.
    intros m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HINV FR ST MI Hs0 Hcr Hs1 HP0
      MI0 FR0 ST0 HEAP0 REP0 DST TKB LOW FOK Hsz.
    pose proof HINV as (Hrh & Hrdw & Hmok & Hcp & Hea & Hsl & Hrg).
    pose proof Hrh as Hrh0. destruct Hrh0 as (_ & _ & _ & Hh0 & Hnh & _).
    destruct (Z.ltb_spec c 0) as [Hneg | Hnn].
    -  
      apply GzRdOpsNrP.nr_implM with (r := (-1, g1)); [reflexivity|].
      assert (Hs0n : bv_signed s0 < 0)
        by (rewrite Hs0; unfold GzReadP.wz; rewrite GzUngetcCaseP.ug_signed64 by lia; lia).
      exact (ug_tail_cneg m_pre m m1 st d LB LBL tp fc lo B q p g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4
               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1
               Hrh Hrdw Hcp Hsl FR ST MI Hs0n).
    - assert (Hc : 0 <= c < 2147483648) by lia.
      destruct (Z.eqb_spec (gz_have g1) 0) as [Hh | Hh].
      +  
        apply GzRdOpsNrP.nr_implM with (r := (c, GzRdOpsM.gz_push_empty c g1)); [reflexivity|].
        exact (ug_tail_push_empty m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 s0 s1 a0 a1
                 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1
                 Hrep1 HIH1 HINV FR ST MI Hs0 Hc Hs1 HP0 Hh Hsz).
      + destruct (Z.eqb_spec (gz_have g1) (2 * gz_size g1)) as [Hf | Hf].
        * destruct (GzReadM.gz_serious g1) eqn:Hser.
          --  
             apply GzRdOpsNrP.nr_implM with (r := (-1, g1)); [reflexivity|].
             assert (Hs0s : 0 <= bv_signed s0)
               by (rewrite Hs0; unfold GzReadP.wz; rewrite GzUngetcCaseP.ug_signed64 by lia; lia).
             exact (ug_tail_full_serious m_pre m m1 st d LB LBL tp fc lo B q p g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 s0 s1 a0
                      a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp
                      ACC1 Hrep1 HIH1 Hrh Hrdw Hcp Hsl FR ST MI Hs1 Hs0s Hf Hsz Hser Hrg).
          --  
             exact (ug_tail_full_room m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 s0 s1 a0
                      a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp
                      ACC1 Hrep1 HIH1 HINV FR ST MI Hs0 Hc Hs1 HP0 MI0 FR0 ST0 HEAP0 REP0 DST TKB LOW FOK Hf Hsz Hser).
        * assert (Hhv : 0 < gz_have g1 < 2 * gz_size g1).
          { destruct (Hnh ltac:(lia)) as [Hn0 Hn2]. lia. }
          destruct (Z.eqb_spec (gz_next g1) 0) as [Hn | Hn].
          --  
             apply GzRdOpsNrP.nr_implM with (r := (c, GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g1))); [reflexivity|].
             exact (ug_tail_slide_push m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 s0 s1
                      a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp
                      WMp ACC1 Hrep1 HIH1 HINV FR ST MI Hs0 Hc Hs1 HP0 Hhv Hn).
          --  
             apply GzRdOpsNrP.nr_implM with (r := (c, GzRdOpsM.gz_push c g1)); [reflexivity|].
             exact (ug_tail_push m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 s0 s1 a0 a1
                      a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1
                      Hrep1 HIH1 HINV FR ST MI Hs0 Hc Hs1 HP0 Hhv Hn).
  Qed.
End TailG.
