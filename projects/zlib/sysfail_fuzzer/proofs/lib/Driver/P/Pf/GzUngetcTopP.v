(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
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
  GzRdOpsM GzReadRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP AddrPS TrampSysStmt SysCellsP GzErrNullP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsNrP GzRdOpsNrUP GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzBmapLawsP GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdSFuel GzUngetcRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdOpsP GzRclientLaws GzDpostNarrowP GzLoopAccP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsRdUP GzWalkKitP GzUngetcInvP GzUngetcRepP GzUngetcCaseP
  GzUngetcErrP GzUngetcTailP GzWalkKitFrameP GzUngetcSkipKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadPW2C GzLoopTurnP GzFetchTurnP GzGrantLaws.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadSzPf GzEAKeepLoad GzGrowS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPd GzReadRunL GzReadSkipNx GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcSkipS GzUngetcSkipFetchP GzUngetcSkipEofP GzUngetcSkipP
  GzUngetcEofTailP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section TopG.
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
  Hypothesis HDE : GZERROR_STACK_S + 32 <= GZUNGETC_DEPTH_S.
  Hypothesis ERRD : @GzOpenS.gz_error_spec_s_stmtD rc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
                      rauxv_okS str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT DPSImg.psegsS rpresS rclientS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS0 : GzCallP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
   
  Hypothesis GZ_RAUXV_TSYS : GzCallP.GZ_RAUXV_TSYS DPSImg.psegsS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RHEAP_TSYS : GzCallP.GZ_RHEAP_TSYS DPSImg.psegsS SYS_B RHEAP RATPS.
  Hypothesis GZ_SCHED_APART_TSYS : GzCallP.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GzCallP.GZ_TSYS_BELOW rc SYS_B RATPS.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr DPSImg.psegsS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZ_RHEAP_NOT_RO : forall (st : PState) (LB : list block) (m : mem) (k : block) (a : Z),
    RHEAP st LB m -> In k LB -> blk_addr k <= a < blk_addr k + blk_size k ->
    Mem.ro_addr DPSImg.psegsS (Z_to_bv 64 a) = false.
   
  Variable GZLOOK_DEPTH_S : Z.
  Hypothesis HDL0 : 0 <= GZLOOK_DEPTH_S.
  Hypothesis HDL : GZLOOK_DEPTH_S + 32 <= GZUNGETC_DEPTH_S.
  Hypothesis HLOOK : @GzReadPW2C.gz_look_stmtPW2 rc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep AddrPS.f_gz_look GZLOOK_DEPTH_S.
  Hypothesis UNKEPT : GzGrantLaws.GZ_GRANT_UNKEPT RHEAP lbl_relS bmapS.
  Hypothesis NAMED : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
   
  Variable GZFETCH_DEPTH_S : Z.
  Hypothesis HDF0 : 0 <= GZFETCH_DEPTH_S.
  Hypothesis HDF : GZFETCH_DEPTH_S + 32 <= GZUNGETC_DEPTH_S.
  Hypothesis FETCH : @GzReadPW2C.gz_fetch_stmtPW2 rc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep AddrPS.f_gz_fetch GZFETCH_DEPTH_S.

  #[local] Abbreviation ACC := (GzLoopAccP.acc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                                 bmapS).
  #[local] Abbreviation again_err_acc := (@GzUngetcErrP.ungetc_again_err_acc' rc SYS_B RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZERROR_STACK_S GZUNGETC_DEPTH_S
    GzRdOpsP.GZUNGETC_TICKS_W GZERROR_STACK_NN ERRD GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME
    GZ_SCHED_BELOW GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RPRES_STK GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN
    GZ_TLS_CLIENT GZ_RHEAP_TLS0 TLSB0 GZ_RCLIENT_ABOVE BMAPIN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP LOOKUP).
  #[local] Abbreviation ug_post := (GzUngetcCaseP.ug_post SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
                                     gz_defrep gz_infrep).
  #[local] Abbreviation ug_rep_frame := (@GzUngetcCaseP.ug_rep_frame rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH).
  #[local] Abbreviation ug_finish := (@GzUngetcCaseP.ug_finish rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    RATPS prelro0S bmapS gz_defrep gz_infrep GZUNGETC_DEPTH_S HD32 GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW
    GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN rclientS GZ_RPRES_NONCLIENT
    GZ_RCLIENT_HEAP).

   
  #[local] Lemma ug_refuse48 : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word) (fc : bv 32)
      (lo B q p : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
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
    bv_unsigned s1 = p ->
    (GzReadM.gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0)) = true ->
    evt DPSImg.psegsS
      (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B ((-1, g1), d1) st1)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 72)) fc1 None m1 (seg_rom DPSImg.psegsS)).
  Proof using HD32 GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_HSTORE GZ_RPRES_X GZ_RAUXV_HSTORE
    GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP FDH FIH.
    intros m_pre m m1 st d LB LBL tp fc lo B q p g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HINV FR ST MI Hs1 ES.
    pose proof HINV as (Rh & Rw & _ & Rc & _ & R0 & _).
    pose proof PRE as PRE0.
    destruct PRE0 as ((_ & _ & _ & _ & _ & (_ & _ & HLOD & _ & _ & _) & _ & _ & HATOP & _) & _).
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    rewrite USP in HLOD.
    pose proof ACC1 as ACC0. destruct ACC0 as (((_ & _ & _ & RH1 & _) & _) & _).
    pose proof Rh as (Hm & _).
    pose proof Hrep1 as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & L1 & L2 & L3 & L4 & Hrg & _).
    assert (HPB : p + 248 <= ATOP).
    { destruct HIH1 as (_ & HIN & _).
      destruct (HIN (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (k & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k RH1 Hin) as (_ & _ & HBk). lia. }
    destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rer & _).
    unfold gz_s32 in Rer.
    apply andb_true_iff in ES as [ES Esz]. apply andb_true_iff in ES as [Es Eag].
    apply Z.eqb_eq in Eag. apply Z.eqb_eq in Esz.
    destruct (GzUngetcCaseP.ug_serious_ne g1 Es) as [N0 N5].
    eapply GzRdOpsRdUP.gzungetc_serious_machine; [exact Hs1 | exact Hm | exact Hc | exact L1 | exact L2 | exact L3
      | exact L4 | exact Rer | exact N0 | exact N5 | exact Eag | exact Esz | exact ST | exact FR | lia | lia | lia
      | exact MI |].
    intros m' a0' a1' MU' WM' MI' ST' E0. subst a0'.
    pose proof (ug_rep_frame m1 m' st1 (LB ++ LBL1) _ lo q p g1 Hrep1 HIH1 RH1 HATOP ltac:(lia) MU' WM') as Hrep'.
    destruct (ug_finish m_pre m m1 m' st d LB LBL ra0 tp fc lo B q p g st1 d1 LBL1 fc1 g1 g1 (fun _ => False) (-1)
                Q64 PRE MUp WMp ACC1 Hrep1 HIH1 (fun a H => match H with end)
                (fun x H1 _ => GzRdOpsNrUP.munch1_word m1 m' (q - 32) q x MU' ltac:(lia)) WM' MI' ST' Hrep' Rh Rw Rc R0)
      as (PC & PK & PH).
    unfold GzUngetcCaseP.ug_post. cbv beta iota.
    exists t0, t1, t2, a1', a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc1, m', LBL1.
    split; [reflexivity|]. exact (conj PC (conj PK PH)).
  Qed.

   
  #[local] Abbreviation ug_tail_all := (@GzUngetcTailP.ug_tail_all rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep GZUNGETC_DEPTH_S HD32 GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK
    GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW FDH FIH BMAPIN GZ_PRELRO_FRAME TLSB0 GZ_RHEAP_HSTORE GZ_RPRES_X
    GZ_RAUXV_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RHEAP_DISJ rclientS GZ_RPRES_NONCLIENT
    GZ_RCLIENT_HEAP str_out GZERROR_STACK_S GZERROR_STACK_NN ERRD GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_RPRES_LIST
    GZ_TLS_CLIENT GZ_RHEAP_TLS0 GZ_RCLIENT_ABOVE GZ_RAUXV_TSYS GZ_RHEAP_TSYS GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE
    GZ_TSYS_BELOW GZ_STR_OUT_RO GZ_RHEAP_NOT_RO BKEEP NODUP).

   
  #[local] Lemma ug_from80_noskip : forall (sf f : nat) (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word)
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
    s0 = GzReadP.wz c -> -2147483648 <= c < 2147483648 -> bv_unsigned s1 = p -> 0 < p ->
    GzBoundS.gz_lowU g1 -> GzUngetcErrP.ue_file_ok g1 d1 -> DState.d_alloc_n d1 + 1 < 2 ^ 31 ->
    gz_skip g1 = 0 -> 0 < gz_size g1 ->
    mem_inv DPSImg.psegsS m -> rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    stk DPSImg.psegsS m lo (q - 32) -> gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g ->
    implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzUngetcRunS.ug_after_ac sf f c g1) d1)
      st1 (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
               t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 128)) fc1 None m1 (seg_rom DPSImg.psegsS)).
  Proof.
    intros sf f m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HINV FR ST MI Es0 Hc0
      Hs1 Hp LOW FOK TKB HSK HSZ MIm FRm STm HEAP0 REP0.
    apply (GzErrNullP.zliftS_run_eq _ (fun hk => GzUngetcRunS.ug_tail c (0, g1) hk)).
    { unfold GzUngetcRunS.ug_after_ac, GzUngetcRunS.ug_skp. rewrite HSK. reflexivity. }
    pose proof HINV as (Rh & _).
    pose proof Rh as (Hm & _).
    pose proof Hrep1 as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
    pose (Pc := fun ms' : machine_state => exists a0' : word,
      ms' = MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 264)) fc1 None m1 (seg_rom DPSImg.psegsS)).
    apply (implM_evt DPSImg.psegsS _ st1 _ Pc).
    - apply (GzRdOpsRdUP.gzungetc_noskip_machine ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc1 m1 p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
               zr1 zr2 Pc Hs1 Hm Hc L1 L2 L3 L4 HSK).
      intros a0'. apply evt_done. exists a0'. reflexivity.
    - intros ms' (a0' & ->).
      exact (ug_tail_all m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4
               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HINV
               FR ST MI Es0 Hc0 Hs1 Hp MIm FRm STm HEAP0 REP0 HDE TKB LOW FOK HSZ).
  Qed.

  

  #[local] Definition ug_run (q p c : Z) (tp : word) (LB LBL : list block) (lo B : Z) (ra0 sv0 sv1 sv2 : word) (m_pre m : mem)
      (st : PState) (d : DS) (g : gzst) (fc : bv 32) (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block)
      (fc1 : bv 32) (g1 : gzst) : Prop :=
    0 <= q < 2^64
    /\ @GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
         GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B
    /\ Frame.munch [(q - 32, q)] m_pre m /\ Frame.wmono DPSImg.psegsS m_pre m /\ mem_inv DPSImg.psegsS m
    /\ rw_cells DPSImg.psegsS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] /\ stk DPSImg.psegsS m lo (q - 32)
    /\ gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL)
    /\ GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g
    /\ ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1
    /\ GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1
    /\ gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1)
    /\ GzUngetcInvP.INV g1 /\ GzBoundS.gz_lowU g1 /\ GzUngetcErrP.ue_file_ok g1 d1
    /\ rw_cells DPSImg.psegsS m1 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] /\ stk DPSImg.psegsS m1 lo (q - 32)
    /\ mem_inv DPSImg.psegsS m1
    /\ -2147483648 <= c < 2147483648 /\ 0 < p < 2 ^ 64
    /\ DState.d_alloc_n d1 + 15 < 2 ^ 31
    /\ gz_pos g1 + gz_skip g1 <= GzBoundS.GZ_BND
    /\ - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t d1) < 2 ^ 31.

   
  #[local] Abbreviation ug_handle_disj := (GzUngetcCaseP.ug_handle_disj RHEAP GZ_RHEAP_DISJ).

   
  #[local] Lemma ug_eof_roaddr : forall x,
    AddrPS.a_gzungetc_2 <= x < AddrPS.a_gzungetc_2 + (Z.of_nat (length GzReadM.msg_unexpected_eof) + 1) ->
    Mem.ro_addr DPSImg.psegsS (Z_to_bv 64 x) = true.
  Proof.
    intros x Hx.
    assert (FB : forallb (fun i => Mem.ro_addr DPSImg.psegsS (Z_to_bv 64 (AddrPS.a_gzungetc_2 + Z.of_nat i)))
                   (seq 0 (S (length GzReadM.msg_unexpected_eof))) = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in FB.
    specialize (FB (Z.to_nat (x - AddrPS.a_gzungetc_2)) ltac:(apply in_seq; lia)).
    rewrite Z2Nat.id in FB by lia. replace (AddrPS.a_gzungetc_2 + (x - AddrPS.a_gzungetc_2)) with x in FB by lia.
    exact FB.
  Qed.

   
  #[local] Lemma ug_skp_runLS : forall sf f g2, GzReadSkipW.INVW g2 ->
    GzRunFacts.gz_runL 6 6 ZHooksD.G0 (GzUngetcRunS.ug_skp sf f g2) (gz_blks g2)
      (fun r kept => GzReadSkipW.INVW (snd r) /\ Permutation (gz_blks (snd r)) kept /\ gz_self (snd r) = gz_self g2).
  Proof.
    intros sf f g2 HI. unfold GzUngetcRunS.ug_skp. pose proof (GzReadSkipW.psiL_range g2) as PR.
    destruct (negb (gz_skip g2 =? 0)).
    - unfold GzReadM.gz_skip_m.
      eapply GzRunFacts.gz_runL_weaken; [| | | exact (GzReadLoopDS.gz_skip_loop_runL (@GzReadFuel.rd_look StrError.strerror_m)
          (@GzReadFuel.rd_decomp StrError.strerror_m f) f GzReadRunL.gz_psiL GzReadSkipW.INVW
          (GzReadSkipW.fetch_inst GzReadRunPd.gz_fetch_runPdL f) GzReadSkipW.INVW_msgok GzReadSkipW.INVW_path
          GzReadSkipW.INVW_skip_have GzReadSkipW.psiL_skip_have GzReadSkipW.psiL_nonneg GzReadSkipW.psiL_eofmsg
          GzReadSkipW.INVW_have_nonneg GzReadSkipW.INVW_eof GzReadSkipW.INVW_eof_err sf g2 HI)]; [lia | lia |].
      intros a k (HI1 & P1 & S1). exact (conj HI1 (conj P1 S1)).
    - apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj HI (conj (Permutation_refl _) eq_refl))].
  Qed.

   
  #[local] Lemma ug_err_none_errno : forall (d : DS) (g : gzst) (err : Z) (a : gzst) (gh' : ZHooksS.zgS),
    GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err None (ZHooksS.gs0 d) = Prog.MRet (a, gh') ->
    ZHooksS.gs_errno gh' = ZHooksS.gs_errno (ZHooksS.gs0 d).
  Proof.
    intros d g err a gh' E. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h in E.
    destruct (gz_msg_freed g) as [b|]; cbn in E; injection E as Ea Eg; subst gh'; reflexivity.
  Qed.

  #[local] Lemma pos_err_m : forall g e msg a, gz_pos (gz_error_m g e msg a) = gz_pos g.
  Proof. intros g e msg a. unfold gz_error_m. destruct msg; [destruct (e =? ZIface.Z_MEM_ERROR); [|destruct a]|];
    reflexivity. Qed.

   
  #[local] Lemma ug_inv_eofres : forall g, GzUngetcInvP.INV g -> gz_eof g <> 0 -> gz_avail_in g = 0 ->
    GzUngetcInvP.INV (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g)).
  Proof.
    intros g (RH & RW & MO & CPY & EA & SZ0 & RNG) HE HA.
    assert (EF : (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true).
    { apply andb_true_iff. split; [apply negb_true_iff, Z.eqb_neq; exact HE | apply Z.eqb_eq; exact HA]. }
    destruct (GzReadSkipW.INVW_eof g (conj (conj RH MO) RW) EF) as ((RH' & MO') & RW').
    split; [exact RH'|]. split; [exact RW'|]. split; [exact MO'|].
    split; [exact CPY|]. split; [exact EA|]. split; [exact SZ0|].
    exact (GzUngetcRepP.ranges_eofres g RNG).
  Qed.

  

  #[local] Lemma ug_acc_after : forall (q p lo B : Z) (tp : word) (LB LBL LBL1 LBL' : list block) (m m1 m' : mem)
      (d d1 d' : DS) (g g1 g' : gzst) (st1 st' : PState) (fc1 fc' : bv 32) (kept : list N),
    0 <= q < 2^64 -> ATOP <= q - 32 ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d) ->
    GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL1 lo B p (fun _ => False) m1 d1 g1 st' d' m' LBL' fc' g' ->
    gz_in_heap (bmapS (DState.d_blocks d') LBL') g' (LB ++ LBL') ->
    (forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d') = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e \/ DState.d_alloc_n d1 <= Z.of_N x) ->
    (forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d') = Some e \/ In x (gz_blks g1)) ->
    Permutation (gz_blks g') kept ->
    (forall b, In b kept -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b) ->
    gz_self g' = gz_self g1 ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st' d' m' LBL' fc' g'.
  Proof.
    intros q p lo B tp LB LBL LBL1 LBL' m m1 m' d d1 d' g g1 g' st1 st' fc1 fc' kept Q64 HAQ ACC1 HEAP0 HIDS Hrep1 HIH1
      LA HEAP2 FRL DRL PK GR SELF.
    pose proof ACC1 as (((_ & _ & _ & RH1 & _) & _) & _).
    pose proof LA as (CP2 & LK2 & MK2 & _ & _ & S2 & C2 & A2).
    pose proof (@ATOP_lo rc) as AL.
    assert (USPK : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32) by (rewrite unsigned_lit by lia; reflexivity).
    assert (FPB : forall a, GzStateP.gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a ->
                            GzCallP.gz_in_blks (LB ++ LBL1) a /\ a < bv_unsigned (Z_to_bv 64 (q - 32))).
    { intros a Ha. split; [exact (GzUngetcErrP.ue_fp_in_blks gz_defrep gz_infrep m1 _ p g1 _ a Hrep1 HIH1 Ha)|].
      destruct (@GzUngetcErrP.ue_fp_below rc RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 _ m1 m1 _ p g1 a RH1 Hrep1 HIH1
                  Ha) as ((_ & LA') & _).
      rewrite USPK. clear - LA' HAQ. lia. }
    exact (GzLoopTurnP.acc_turn DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS bmapS
             GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP GZ_RHEAP_DISJ
             UNKEPT NAMED LOOKUP (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1
             (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a \/ False) st' d' m' LBL' fc' g'
             kept ACC1 HEAP0 HIDS CP2
             (fun a H => match H with or_introl H1 => or_introl H1 | or_intror H2 => False_ind _ H2 end)
             (fun a H => False_ind _ H) LK2 HEAP2 MK2 FPB FRL DRL PK GR SELF S2 C2 A2).
  Qed.

  #[local] Abbreviation skpost := (GzUngetcSkipS.skip_post SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
                                     gz_defrep gz_infrep).

  

  #[local] Definition ug_skx (q p c : Z) (tp : word) (LB LBL1 : list block) (lo B : Z) (ra0 sv0 sv1 sv2 : word) (m1 : mem)
      (d1 : DS) (g1 : gzst) (gp s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      : (Z * gzst) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '((rc, g'), d') := r in
      (exists (m' : mem) (LBL' : list block) (fc' : bv 32)
              (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
         skpost q tp LB LBL1 lo B p ra0 sv0 sv1 sv2 m1 d1 g1 st' d' m' LBL' fc' g' /\ gz_skip g' = 0 /\ rc = 0
         /\ ms' = MS (mkR ra' (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' (Z_to_bv 64 c) (Z_to_bv 64 p) a0' a1' a2' a3' a4' a5'
                          a6' a7' (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                     F' (Z_to_bv 64 (AddrPS.f_gzungetc + 264)) fc' None m' (seg_rom DPSImg.psegsS))
      \/ (exists (m' : mem) (LBL' : list block) (fc' : bv 32) (g'' : gzst)
                 (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
            skpost q tp LB LBL1 lo B p ra0 sv0 sv1 sv2 m1 d1 g1 st' d' m' LBL' fc' g''
            /\ gz_have g'' = 0 /\ gz_eof g'' <> 0 /\ gz_avail_in g'' = 0
            /\ g' = gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g'') (gz_next g'') (gz_pos g'') 0 g'') /\ rc = 0
            /\ ms' = MS (mkR ra' (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' (Z_to_bv 64 c) (Z_to_bv 64 p) a0' a1' a2' a3' a4'
                             a5' a6' a7' (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F' (Z_to_bv 64 (AddrPS.f_gzungetc + 436)) fc' None m' (seg_rom DPSImg.psegsS))
      \/ (exists (m' m'' : mem) (LBL' : list block) (fc' : bv 32)
                 (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
            skpost q tp LB LBL1 lo B p ra0 sv0 sv1 sv2 m1 d1 g1 st' d' m' LBL' fc' g' /\ gz_have g' = 0 /\ rc = -1
            /\ Frame.munch [(q - 32, q)] m' m'' /\ Frame.wmono DPSImg.psegsS m' m'' /\ mem_inv DPSImg.psegsS m''
            /\ stk DPSImg.psegsS m'' lo q
            /\ ms' = MS (mkR ra0 (Z_to_bv 64 q) gp tp t0' t1' t2' sv0 sv1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7' sv2
                             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F' (ret_pc ra0) fc' None m'' (seg_rom DPSImg.psegsS)).

  

  #[local] Lemma ug_skip_eof : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word) (fc : bv 32)
      (lo B q p c : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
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
    -2147483648 <= c < 2147483648 -> 0 < p ->
    gz_have g1 = 0 -> gz_eof g1 <> 0 -> gz_avail_in g1 = 0 -> 0 < gz_size g1 ->
    implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
        (fun hk => GzUngetcRunS.ug_tail c (0, gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (gz_pos g1) 0 g1))
                     hk) d1)
      st1 (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 c) (Z_to_bv 64 p) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 436)) fc1 None m1 (seg_rom DPSImg.psegsS)).
  Proof.
    intros m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
      s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HINV FR ST MI Hc HP0 HHV HEF
      HAV HSZ.
    pose proof (ug_inv_eofres g1 HINV HEF HAV) as INVE.
    set (ge := gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (gz_pos g1) 0 g1)) in *.
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof PRE as PRE0.
    destruct PRE0 as ((_ & _ & _ & _ & _ & (_ & _ & HLOD & _ & _ & _) & _ & _ & HATOP & _) & _).
    rewrite USP in HLOD.
    pose proof ACC1 as ACC0. destruct ACC0 as (((_ & _ & _ & RH1 & _) & _) & _).
    set (L := bmapS (DState.d_blocks d1) LBL1) in *.
    pose proof HINV as (Hrh & _).
    pose proof Hrh as (Hm & _).
    pose proof Hrep1 as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hcl & L1 & L2 & L3 & L4 & Hrg & _).
    pose proof HIH1 as (HND & HIN & HINJ).
    destruct Hself as (kS & LkS & AkS & SkS).
    destruct (HIN (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (kS' & LkS' & IkS).
    rewrite LkS in LkS'. injection LkS' as <-.
    pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kS RH1 IkS) as (BS0 & BS1 & BS2).
    assert (HPB : p + 248 <= ATOP) by lia.
    assert (Hs1 : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by lia; reflexivity).
    assert (HSW : forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g1) a) -> 0 <= a < ATOP).
    { intros a [Ha | (b & k & Ib & Lb & Hk)]; [lia|].
      destruct (HIN b (GzUngetcRepP.owned_blks g1 b Ib)) as (k' & Lk' & Ik). rewrite Lb in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k RH1 Ik) as (K0 & K1 & K2). lia. }
     
    assert (REPE : forall m', Frame.munch [(q - 32, q); (p + 92, p + 96); (p + 112, p + 120)] m1 m' ->
                     Frame.wmono DPSImg.psegsS m1 m' ->
                     rw_cells DPSImg.psegsS m' p (gz_cells ge pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
                     GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m' L p ge).
    { intros m' MU' WM' Hc'.
      apply (GzUngetcRepP.ungetc_rep_eofres gz_defrep gz_infrep FDH FIH m1 m' L p g1 pa ma ia oa nx nx st0 jk hw ef rs fn
               ni no ao pad1 pad2 zr1 zr2 Hrep1 Hcl Hc'); [| exact WM'].
      intros a Ha Hw. pose proof (HSW a Ha) as HA. apply MU'.
      rewrite Mem.wa_unsigned by (clear - HA HATOP HLOD HD32 Q64; lia). cbn [Frame.outside]. unfold gz_state_w in Hw.
      split; [clear - HA HATOP HLOD HD32; lia|]. split; [intros H; apply Hw; left; clear - H; lia|].
      split; [intros H; apply Hw; left; clear - H; lia | exact I]. }
    assert (HVE : gz_have ge = 0) by exact HHV.
    assert (HSZE : 0 < gz_size ge) by exact HSZ.
    destruct (Z_lt_ge_dec c 0) as [Hneg|Hnn].
    -  
      apply (GzErrNullP.zliftS_run_eq _ (fun _ => ZIface.sret (-1, ge))).
      { unfold GzUngetcRunS.ug_tail. cbn [fst snd]. replace (c <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
        reflexivity. }
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free DPSImg.psegsS _ ZHooksD.G0 (-1, ge) d1 st1 _ _)).
      eapply GzRdOpsRdUP.gzungetc_skipeof_tail_machine; [exact Hs1 | exact Hm | exact Hcl | exact L1 | exact L2
        | exact L3 | exact L4 | exact ST | exact FR | lia | exact Q64 | exact HP0 | lia | exact MI | |].
      + intros Hs0. exfalso. rewrite GzUngetcCaseP.ug_signed64 in Hs0 by lia. lia.
      + intros _ m' a0' MU' WM' MI' ST' Hc' ->.
        pose proof (REPE m' MU' WM' Hc') as Hreph.
        pose proof INVE as (Rh' & Rw' & _ & Rc' & _ & R0' & _).
        assert (HW2 : forall a, ((p + 92 <= a < p + 96) \/ (p + 112 <= a < p + 120)) -> gzfp L p g1 a)
          by (intros a [Ha|Ha]; left; lia).
        assert (HST : forall x : word, ~ (q - 32 <= bv_unsigned x < q) ->
                        ~ ((p + 92 <= bv_unsigned x < p + 96) \/ (p + 112 <= bv_unsigned x < p + 120)) -> m' x = m1 x).
        { intros x H1 H2. apply MU'. cbn [Frame.outside]. split; [exact H1|].
          split; [intros H; apply H2; left; exact H|]. split; [intros H; apply H2; right; exact H | exact I]. }
        destruct (ug_finish m_pre m m1 m' st d LB LBL ra0 tp fc lo B q p g st1 d1 LBL1 fc1 g1 ge
                    (fun a => (p + 92 <= a < p + 96) \/ (p + 112 <= a < p + 120)) (-1)
                    Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HW2 HST WM' MI' ST' Hreph Rh' Rw' Rc' R0') as (PC & PK & PH).
        unfold GzUngetcCaseP.ug_post. cbv beta iota.
        exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc1, m', LBL1.
        split; [reflexivity|]. exact (conj PC (conj PK PH)).
    -  
      apply (GzErrNullP.zliftS_run_eq _ (fun _ => ZIface.sret (c, GzRdOpsM.gz_push_empty c ge))).
      { unfold GzUngetcRunS.ug_tail. cbn [fst snd]. replace (c <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite HVE. reflexivity. }
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free DPSImg.psegsS _ ZHooksD.G0
                      (c, GzRdOpsM.gz_push_empty c ge) d1 st1 _ _)).
      eapply GzRdOpsRdUP.gzungetc_skipeof_tail_machine; [exact Hs1 | exact Hm | exact Hcl | exact L1 | exact L2
        | exact L3 | exact L4 | exact ST | exact FR | lia | exact Q64 | exact HP0 | lia | exact MI | |].
      2:{ intros Hs0. exfalso. rewrite GzUngetcCaseP.ug_signed64 in Hs0 by lia. lia. }
      intros _ m2 a0z MU2 WM2 MI2 ST2 FR2 Hc2.
      pose proof (REPE m2 MU2 WM2 Hc2) as Hrep2.
      pose proof INVE as (Hrhe & Hrdwe & Hmoke & Hcpe & Heae & Hsle & Hrge).
      pose proof Hrhe as Hrhe0. destruct Hrhe0 as (Hme & _ & Hbuf & _).
      destruct Hbuf as [(E0 & _)|(_ & bi & ii & bo & oo & Hin0 & Hli & Hout & Hlo)]; [lia|].
      pose proof Hrep2 as Hrep0'. unfold GzReadP.rep, gzrep in Hrep0'.
      destruct Hrep0' as (pa2 & ma2 & ia2 & oa2 & nx2 & st2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & pad1' & pad2'
                          & zr1' & zr2' & _ & Hcl2 & L1' & L2' & L3' & L4' & Hrg2 & Hrest2 & _ & _ & Hap2).
      eapply GzUngetcEofTailP.gzungetc_have0_join_machine; [exact Hs1 | exact Hme | exact Hcl2 | exact L1' | exact L2'
        | exact L3' | exact L4' | exact HVE |].
      intros a1z.
      destruct Hrest2 as (_ & _ & _ & Hbo & _).
      assert (HB1 : gz_bufs ge = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; lia).
      destruct (Hbo HB1) as [_ HBO]. rewrite Hout in HBO.
      unfold gz_out_live in HBO. rewrite Hme, Z.eqb_refl, HVE in HBO. cbn [Z.ltb Z.compare fst snd] in HBO.
      pose proof HBO as HBO0. destruct HBO0 as ((kO & LkO & AkO & SkO) & _).
      pose proof (GzStateP.in_owned_out ge bo oo Hout) as IOo.
      assert (IOb : In bo (gz_blks g1)) by exact (GzUngetcRepP.owned_blks ge bo IOo).
      destruct (HIN _ IOb) as (kO' & LkO' & IkO). rewrite LkO in LkO'. injection LkO' as <-.
      pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 kO RH1 IkO) as (BO0 & BO1 & BO2).
      pose proof (Hap2 bo kO IOo LkO) as APo.
      destruct (GzUngetcCaseP.ug_buf_byte m2 L bo oo oa2 (2 * gz_size ge - 1) HBO ltac:(lia)) as [bt Hbt].
      replace (oa2 + (2 * gz_size ge - 1)) with (oa2 + 2 * gz_size ge - 1) in Hbt by lia.
      eapply GzRdOpsRdUP.gzungetc_pushe_machine with (lo := lo) (q := q); [exact Hs1 | exact Hme | exact Hcl2 | exact L1'
        | exact L2' | exact L3' | exact L4' | exact HVE | pose proof (GzUngetcCaseP.ug_size_bound ge Hrhe); lia | lia
        | exact Hbt | lia | lia | lia | exact HP0 | lia | lia | exact ST2 | exact FR2 | exact MI2 |].
      intros m3 a0' a1' a2' MU3 WM3 MI3 ST3 Hc3 Hby3 Ea0. subst a0'.
      pose proof (GzUngetcInvP.ungetc_inv_push_empty c ge ltac:(lia) INVE HSZE HVE) as HINV3.
      assert (Hcs : Z_to_bv 8 (bv_unsigned (Z_to_bv 64 c)) = Z_to_bv 8 c) by (rewrite unsigned_lit by lia; reflexivity).
      rewrite Hcs in Hby3.
      assert (HNS : bo <> gz_self g1).
      { intros E. subst bo. rewrite LkS in LkO. injection LkO as <-. lia. }
      assert (Hreph : GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m3 L p (GzRdOpsM.gz_push_empty c ge)).
      { apply (GzUngetcRepP.ungetc_rep_push_empty gz_defrep gz_infrep FDH FIH m2 m3 L p ge c pa2 ma2 ia2 oa2 nx2
                 (oa2 + (2 * gz_size ge - 1)) st2 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 pad1' pad2' zr1' zr2' Hrep2 ltac:(lia)
                 INVE HSZE HVE Hcl2).
        - rewrite (GzUngetcRepP.ungetc_cells_push_empty c ge pa2 ma2 ia2 oa2 (oa2 + (2 * gz_size ge - 1)) st2 jk2 hw2 ef2
                     rs2 fn2 ni2 no2 ao2 pad1' pad2' zr1' zr2' Hrg2). exact Hc3.
        - rewrite <- AkO. exact BO0.
        - exact Hby3.
        - intros a Ha Hw Hb. pose proof (HSW a Ha) as HA. unfold gz_state_w in Hw.
          apply (GzUngetcCaseP.ug_agree4 m2 m2 m3 q p (oa2 + 2 * gz_size ge - 1) (oa2 + 2 * gz_size ge) a
                   (Frame.munch_refl [(q - 32, q)] m2) MU3).
          + clear - HA HATOP HLOD HD32 Q64. lia.
          + clear - HA HATOP HLOD HD32. lia.
          + intros H. apply Hw. left. clear - H. lia.
          + intros H. apply Hw. left. clear - H. lia.
          + intros H. apply Hb. clear - H. lia.
        - exact WM3.
        - exact HND.
        - intros b1 b2 k1 k2 I1 I2 NE L1x L2x.
          exact (ug_handle_disj st1 (LB ++ LBL1) m1 L g1 RH1 HIH1 b1 b2 k1 k2 I1 I2 NE L1x L2x). }
      assert (HW2 : forall a, ((p <= a < p + 24) \/ (p + 92 <= a < p + 96) \/ (p + 112 <= a < p + 120)
                               \/ (oa2 + 2 * gz_size ge - 1 <= a < oa2 + 2 * gz_size ge)) -> gzfp L p g1 a).
      { intros a [Ha | [Ha | [Ha | Ha]]]; [left; lia | left; lia | left; lia |].
        right. exists bo, kO. split; [exact IOb|]. split; [exact HNS|]. split; [exact LkO|]. lia. }
      assert (HST : forall x : word, ~ (q - 32 <= bv_unsigned x < q) ->
                    ~ ((p <= bv_unsigned x < p + 24) \/ (p + 92 <= bv_unsigned x < p + 96)
                       \/ (p + 112 <= bv_unsigned x < p + 120)
                       \/ (oa2 + 2 * gz_size ge - 1 <= bv_unsigned x < oa2 + 2 * gz_size ge)) -> m3 x = m1 x).
      { intros xw H1 H2. transitivity (m2 xw).
        - apply MU3. cbn [Frame.outside]. split; [exact H1|]. split; [intros H; apply H2; left; exact H|].
          split; [intros H; apply H2; right; left; exact H|].
          split; [intros H; apply H2; right; right; right; exact H | exact I].
        - apply MU2. cbn [Frame.outside]. split; [exact H1|]. split; [intros H; apply H2; right; left; exact H|].
          split; [intros H; apply H2; right; right; left; exact H | exact I]. }
      assert (WM13 : Frame.wmono DPSImg.psegsS m1 m3) by (intros x H; exact (WM3 x (WM2 x H))).
      destruct HINV3 as (Rh3 & Rw3 & _ & Rc3 & _ & R03 & _).
      destruct (ug_finish m_pre m m1 m3 st d LB LBL ra0 tp fc lo B q p g st1 d1 LBL1 fc1 g1 (GzRdOpsM.gz_push_empty c ge)
                  (fun a => (p <= a < p + 24) \/ (p + 92 <= a < p + 96) \/ (p + 112 <= a < p + 120)
                            \/ (oa2 + 2 * gz_size ge - 1 <= a < oa2 + 2 * gz_size ge)) c
                  Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HW2 HST WM13 MI3 ST3 Hreph Rh3 Rw3 Rc3 R03) as (PC & PK & PH).
      unfold GzUngetcCaseP.ug_post. cbv beta iota.
      exists t0, t1, t2, a1', a2', a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc1, m3, LBL1.
      split; [reflexivity|]. exact (conj PC (conj PK PH)).
  Qed.

  

  #[local] Lemma ug_skip : forall (sf f : nat) (q p c : Z) (tp : word) (LB LBL : list block) (lo B : Z) (ra0 sv0 sv1 sv2 : word)
      (m_pre m : mem) (st : PState) (d : DS) (g : gzst) (fc : bv 32) (st1 : PState) (d1 : DS) (m1 : mem)
      (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    ug_run q p c tp LB LBL lo B ra0 sv0 sv1 sv2 m_pre m st d g fc st1 d1 m1 LBL1 fc1 g1 ->
    gz_skip g1 <> 0 -> 0 < gz_size g1 -> (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g1 <= sf)%nat ->
    implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzUngetcRunS.ug_after_ac sf f c g1) d1)
      st1 (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 c) (Z_to_bv 64 p) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 128)) fc1 None m1 (seg_rom DPSImg.psegsS)).
  Proof.
    intros sf f q p c tp LB LBL lo B ra0 sv0 sv1 sv2 m_pre m st d g fc st1 d1 m1 LBL1 fc1 g1 ra gp t0 t1 t2 a0 a1 a2 a3
      a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F RUN HSK HSZ HF HSF.
    pose proof RUN as (Q64 & PRE & MUp & WMp & MIm & FRm & STm & HEAP0 & REP0 & ACC1 & Hrep1 & HIH1 & HINV & LOW & FOK
                       & FR1 & ST1 & MI1 & Hc0 & Hp & TKB & SUM1 & ERR1).
    pose proof HINV as (Rh & Rw & Rm & Rcp & Rea & R0 & Rrg).
    pose proof Rh as (Hm & _).
    pose proof FOK as (FD & SWd).
    assert (Hs1 : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by lia; reflexivity).
    assert (UQ : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof PRE as PRE0.
    destruct PRE0 as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPS) & HERRP & HSCH & HATOP
                       & HBRK) & (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    rewrite UQ in HLOD.
    pose proof ACC1 as (CPA & LKA & MKA & FPA & R0a & SA & CA & AA).
    pose proof CPA as ((_ & _ & _ & RH1 & LR1 & _) & _ & ND1 & IDS1).
    pose proof (GzUngetcRepP.ranges_facts g1 Rrg) as (_ & _ & SKR).
    assert (SKP : 0 < gz_skip g1) by (destruct LOW as (L0 & _); lia).
    pose proof Hrep1 as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & L1 & L2 & L3 & L4 & _).
    assert (HPB : p + 248 <= ATOP).
    { destruct HIH1 as (_ & HIN & _).
      destruct (HIN (gz_self g1) ltac:(unfold gz_blks; left; reflexivity)) as (k & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st1 (LB ++ LBL1) m1 k RH1 Hin) as (_ & _ & HBk). lia. }
    pose proof (@ATOP_lo rc) as AL.
    assert (HAQ : ATOP <= q - 32) by (clear - HATOP HLOD HD32; lia).
    assert (LOQ : lo <= q - 32) by (clear - HLOD HD32; lia).
    assert (USPK : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32)
      by (rewrite unsigned_lit by (clear - Q64 HAQ AL; lia); reflexivity).
    assert (PLO : p + 248 <= lo) by (clear - HPB HATOP; lia).
    assert (DNN : 0 <= Z.max GZFETCH_DEPTH_S GZERROR_STACK_S) by (clear - HDF0; lia).
    assert (STR_EOF : str_out AddrPS.a_gzungetc_2 (Z.of_nat (length GzReadM.msg_unexpected_eof) + 1))
      by (apply GZ_STR_OUT_RO; [lia | exact ug_eof_roaddr]).
     
    assert (NB : negb (gz_skip g1 =? 0) = true) by (apply negb_true_iff, Z.eqb_neq; exact HSK).
    assert (EM : GzUngetcRunS.ug_skp sf f g1 = (fun hk => GzReadM.gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h)
                   (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk sf f g1)).
    { unfold GzUngetcRunS.ug_skp, GzReadM.gz_skip_m. rewrite NB. reflexivity. }
    pose proof (ug_skp_runLS sf f g1 (conj (conj Rh Rm) Rw)) as RSK. rewrite EM in RSK.
    destruct (RSK (ZHooksS.gs0 d1) SWd) as ([rcE gE] & ghE & esE & EE & _).
    pose proof (GzReadSzPf.skip_loop_sz ZHooksD.G0 f sf f g1 R0 (GzReadSzPf.rhinv_want g1 Rh) (ZHooksS.gs0 d1) (rcE, gE)
                  ghE EE) as (_ & _ & SZE).
     
    pose (Pc := fun ms' : machine_state =>
      ms' = MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 c) (Z_to_bv 64 p) (Z_to_bv 64 (gz_skip g1)) a1 a2
                    a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
               (Z_to_bv 64 (AddrPS.f_gzungetc + 196)) fc1 None m1 (seg_rom DPSImg.psegsS)).
    apply (implM_evt DPSImg.psegsS _ st1 _ Pc).
    { apply (GzRdOpsRdUP.gzungetc_skipent_machine ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 c) (Z_to_bv 64 p)
               a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc1 m1 p g1 pa ma ia oa nx st0 jk hw ef
               rs fn ni no ao pad1 pad2 zr1 zr2 Pc Hs1 Hm Hc L1 L2 L3 L4 ltac:(lia)).
      intros a0' s2' -> ->. apply evt_done. reflexivity. }
    intros ms' ->.
     
    assert (MU' : Frame.munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m_pre m)
      by (rewrite UQ; exact MUp).
    assert (ST' : stk DPSImg.psegsS m lo (bv_unsigned (Z_to_bv 64 q) - 32)) by (rewrite UQ; exact STm).
    assert (FR' : rw_cells DPSImg.psegsS m (bv_unsigned (Z_to_bv 64 q) - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0])
      by (rewrite UQ; exact FRm).
    assert (CP0 : GzCallP.gz_call_post DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q)
                    tp LB LBL (fun _ => False) lo m_pre st d m LBL fc B).
    { exact (GzWalkKitFrameP.gzk_post_push DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
               prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               GZUNGETC_DEPTH_S GzRdOpsP.GZUNGETC_TICKS_W 32 m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B m
               [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ltac:(lia) PRE MU' WMp MIm ST' FR' eq_refl). }
    assert (FP0 : forall a, gzfp (bmapS (DState.d_blocks d) LBL) p g a -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct (GzUngetcErrP.ue_fp_in_blks gz_defrep gz_infrep m_pre _ p g (LB ++ LBL) a REP0 HEAP0 Ha)
        as (k & Hk & Hr).
      exists k. split; [exact Hk| exact Hr]. }
    pose proof (stk_of_rw_cells DPSImg.psegsS m1 (q - 32) _ FR1) as SK1.
    replace (Z.of_nat (cells_size [C8 sv2; C8 sv1; C8 sv0; C8 ra0])) with 32 in SK1 by reflexivity.
    replace (q - 32 + 32) with q in SK1 by lia.
    assert (CPq1 : GzCallP.gz_call_post DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                     (Z_to_bv 64 q) tp LB LBL (fun a => False \/ (gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ False)) lo
                     m_pre st1 d1 m1 LBL1 fc1 B).
    { eapply GzWalkKitFrameP.gzk_inv_extend_t with (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES) (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME)
        (GZ_RHEAP_BELOW := GZ_RHEAP_BELOW) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT)
        (GZ_RPRES_LIST := GZ_RPRES_LIST) (GZ_RPRES_STK := GZ_RPRES_STK) (GZ_RPRES_TRANS := GZ_RPRES_TRANS)
        (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
        (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (k := 32) (D := GZUNGETC_DEPTH_S) (TICKS := GzRdOpsP.GZUNGETC_TICKS_W);
        [lia| exact PRE| exact CP0| intros a []| intros i _ []| reflexivity| reflexivity| lia| lia| | ].
      + rewrite UQ. exact CPA.
      + rewrite UQ. exact SK1. }
    set (ra00 := Z_to_bv 64 (AddrPS.f_gzungetc + 196)).
    assert (HPREL : @GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                      (Z.max GZFETCH_DEPTH_S GZERROR_STACK_S) (6 + GzReadPW2.GZFETCH_TICKS_W) m1 st1 d1 LB LBL1 ra00
                      (Z_to_bv 64 (q - 32)) tp fc1 lo B).
    { replace (q - 32) with (bv_unsigned (Z_to_bv 64 q) - 32) by lia.
      eapply GzWalkKitFrameP.gzk_pre_kt with (GZ_PRELRO_FRAME := GZ_PRELRO_FRAME) (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES)
        (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RHEAP_TLS0 := GZ_RHEAP_TLS0)
        (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
        (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (TLSB0 := TLSB0) (STACK := GZUNGETC_DEPTH_S)
        (TICKS := GzRdOpsP.GZUNGETC_TICKS_W) (k := 32).
      - lia.
      - reflexivity.
      - lia.
      - lia.
      - exact PRE.
      - exact CPq1.
      - intros a [[]|[Ha|[]]]. exact (FP0 a Ha).
      - first [exact SA | symmetry; exact SA].
      - first [exact CA | symmetry; exact CA].
      - lia.
      - unfold GzReadPW2.GZFETCH_TICKS_W. lia.
      - rewrite UQ. exact ST1.
      - vm_compute. reflexivity. }
     
    pose proof (GzUngetcSkipFetchP.skip_fetch_turn SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  bmapS gz_defrep gz_infrep GZFETCH_DEPTH_S GZERROR_STACK_S rclientS FETCH GZ_RPRES_TRANS GZ_RPRES_WEAKEN
                  GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP GZ_RHEAP_DISJ UNKEPT NAMED LOOKUP
                  GZ_RHEAP_BELOW HDF0 GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT GZ_RHEAP_TLS0 GZ_RCLIENT_ABOVE
                  GZ_SCHED_BELOW GZ_TSYS_BELOW) as FETCHT.
    pose proof (GzUngetcSkipEofP.skip_eofmsg_turn SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS
                  prelro0S rclientS bmapS gz_defrep gz_infrep GZFETCH_DEPTH_S GZERROR_STACK_S GZERROR_STACK_NN ERRD
                  GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT GZ_RHEAP_TLS0 GZ_RCLIENT_ABOVE GZ_RHEAP_BELOW
                  GZ_SCHED_BELOW GZ_TSYS_BELOW BMAPIN GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT
                  GZ_RCLIENT_HEAP BKEEP NODUP GZ_RHEAP_DISJ UNKEPT NAMED LOOKUP) as EOFT.
    pose proof (GzUngetcSkipP.eof_msg_pre_of_core SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out rclientS
                  bmapS gz_defrep gz_infrep BMAPIN GZ_RHEAP_NOT_RO STR_EOF q tp LB LBL1 lo B p ra0 sv0 sv1 sv2 m1 d1 g1)
      as MSGK.
     
    pose proof HPREL as ((_ & HLL & _ & _ & _ & (_ & STL & _) & _) & _).
    assert (CPL : GzCallP.gz_call_post DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                    (Z_to_bv 64 (q - 32)) tp LB LBL1 (fun _ => False) lo m1 st1 d1 m1 LBL1 fc1 B).
    { apply (GzWalkKitP.gzk_inv_init DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
               prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               (Z.max GZFETCH_DEPTH_S GZERROR_STACK_S) (6 + GzReadPW2.GZFETCH_TICKS_W) 0 m1 st1 d1 LB LBL1 ra00
               (Z_to_bv 64 (q - 32)) tp fc1 lo B m1);
        [lia | exact HPREL | exact (Frame.munch_refl _ m1) | exact (Frame.wmono_refl DPSImg.psegsS m1) | exact MI1
        | exact STL]. }
    pose proof (GzWalkKitP.gzk_cpost_weaken DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  GZ_RPRES_WEAKEN _ _ _ _ _ (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d1) LBL1) p g1 a \/ False)
                  _ _ _ _ _ _ _ _ CPL (fun a (H : False) => False_ind _ H)) as CPW.
    assert (CUR : GzUngetcSkipS.cur SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep q tp
                    LB LBL1 lo B p ra0 sv0 sv1 sv2 m1 d1 g1 f sf st1 d1 m1 LBL1 fc1 g1).
    { split; [split|].
      - exact (GzLoopAccP.acc_init DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS BMAPIN
                 (Z_to_bv 64 (q - 32)) tp LB LBL1 lo B p (fun _ => False) m1 d1 g1 st1 fc1 CPW HLL).
      - split; [exact Hrep1|]. split; [exact HIH1|]. split; [exact HINV|]. split; [exact LOW|].
        split; [reflexivity|]. split; [exact SUM1|].
        split; [exact (conj FD (conj SWd ERR1))|]. split; [exact FR1| exact MI1].
      - pose proof (GzReadSkipW.psiL_range g1). split; [lia|]. split; [exact SKP|].
        exists []. exact (GzReadSkipNx.skip_nx_entry f sf g1 (ZHooksS.gs0 d1) (conj Rh Rm) Rw SWd Rcp Rea FD HF HSF). }
     
    set (KL := ug_skx q p c tp LB LBL1 lo B ra0 sv0 sv1 sv2 m1 d1 g1 gp s3 s4 s5 s6 s7 s8 s9 s10 s11).
    assert (H0 : implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => GzReadM.gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h)
                        (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk sf f g1)
                     d1) st1 KL
                   (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 c) (Z_to_bv 64 p)
                          (Z_to_bv 64 (gz_skip g1)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
                          t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 196)) fc1 None m1 (seg_rom DPSImg.psegsS))).
    { refine (GzUngetcSkipP.loop_all SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S
                rclientS bmapS gz_defrep gz_infrep GZFETCH_DEPTH_S GZERROR_STACK_S GZ_RHEAP_BELOW GZ_SCHED_FRAME
                GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS
                GZ_SCHED_DSTATE GZ_TSYS_BELOW FDH FIH DNN f q lo B p tp LB LBL1 ra0 sv0 sv1 sv2 m1 d1 g1 st1 ra00
                fc1 gp (Z_to_bv 64 c) (Z_to_bv 64 p) s3 s4 s5 s6 s7 s8 s9 s10 s11 KL HPREL Q64 PLO Hs1 _ _ Hrep1
                HIH1 HF FETCHT EOFT MSGK _ sf st1 d1 m1 LBL1 fc1 g1 ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F CUR).
      -  
        intros st' d' m' LBL' fc' g' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' SP SK0.
        apply evt_done. unfold KL, ug_skx. left.
        exists m', LBL', fc', ra', t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'.
        exact (conj SP (conj SK0 (conj eq_refl eq_refl))).
      -  
        intros st' d' m' LBL' fc' g'' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' SP HV HE HA.
        apply evt_done. unfold KL, ug_skx. right. left.
        exists m', LBL', fc', g'', ra', t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'.
        exact (conj SP (conj HV (conj HE (conj HA (conj eq_refl (conj eq_refl eq_refl)))))).
      -  
        intros st' d' m' m'' LBL' fc' g' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' SP HV MU WM MI ST.
        unfold KL, ug_skx. right. right.
        exists m', m'', LBL', fc', t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'.
        exact (conj SP (conj HV (conj eq_refl (conj MU (conj WM (conj MI (conj ST eq_refl))))))). }
     
    unfold GzUngetcRunS.ug_after_ac. rewrite EM.
    pose proof (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ RSK) as RLD.
    assert (HAN1 : 0 <= DState.d_alloc_n d1) by lia.
    pose proof (GzFetchTurnP.gf_leaves DPSImg.psegsS _ _ 6 _ _ d1 st1 _ _ RLD SWd HAN1
                  ltac:(intro; cbv beta; clear - TKB; lia) H0) as H1.
    pose proof (GzLiftSeqP.gzl_implM_leaves DPSImg.psegsS _
                  (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => GzReadM.gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h)
                        (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk sf f g1))
                  d1 st1 _ _ _ H1
                  (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 _ d1 (rcE, gE) ghE EE)) as H2.
    pose proof (GzFetchTurnP.gf_leaves_blk DPSImg.psegsS _ _ 6 _ _ d1 st1 _ _ RLD SWd HAN1
                  ltac:(intro; cbv beta; clear - TKB; lia) ND1
                  ltac:(intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 IDS1) y Hy)) H2) as H3.
    refine (GzLiftSeqP.gzl_seq raw_malloc raw_free DPSImg.psegsS _ _ ZHooksD.G0
              (fun hk => GzReadM.gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h)
                           (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk sf f g1)
              (fun r hk => GzUngetcRunS.ug_tail c r hk) d1 6 6 1 1 (gz_blks g1) _ (fun a => gz_blks (snd a))
              (fun _ _ _ => True) st1 _ _ _ SWd RSK _ _ H3 _).
    + intros r kept (I1 & _ & _). exact (GzUngetcRunS.ug_tail_runL c r I1).
    + intros r. exact (GzUngetcRunS.ug_tail_lfr c r).
    + intros [rcF gF] dF stF msF Q1H.
      destruct Q1H as (((QC & S2 & C2 & A2 & _) & (EA1 & ES2 & EC2 & ET2 & EY2 & EE2)) & FRL & DRL & (kept & (RK & GR))).
      cbn [fst snd] in *. injection EA1 as EA1 EG1. subst rcE gE.
      destruct RK as (I1 & PK & SELF).
      pose proof (SZE HSZ) as SZF.
      unfold KL, ug_skx in QC.
      destruct QC as [(m' & LBL' & fc' & ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4'
                        & t5' & t6' & F' & SP & SK0 & ER & EMS)
                     |[(m' & LBL' & fc' & g'' & ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3'
                         & t4' & t5' & t6' & F' & SP & HV & HE & HA & EG & ER & EMS)
                      |(m' & m'' & LBL' & fc' & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5'
                         & t6' & F' & SP & HV & ER & MU & WM & MI'' & ST'' & EMS)]];
        subst msF rcF.
      *  
        pose proof SP as (LA & REPX & HEAPX & INVX & LOWX & PSX & F2SX & FRX & TX).
        pose proof (ug_acc_after q p lo B tp LB LBL LBL1 LBL' m m1 m' d d1 dF g g1 gF st1 stF fc1 fc' kept Q64
                      HAQ ACC1 HEAP0 HIDS Hrep1 HIH1 LA HEAPX FRL DRL PK GR SELF) as ACCF.
        pose proof LA as (((MIX & STX & _) & _) & _).
        rewrite USPK in STX.
        exact (ug_tail_all m_pre m m' st d LB LBL tp fc lo B q p c g stF dF LBL' fc' gF ra' gp t0' t1' t2' (Z_to_bv 64 c)
                 (Z_to_bv 64 p) a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5'
                 t6' ra0 sv0 sv1 sv2 F' Q64 PRE MUp WMp ACCF REPX HEAPX INVX FRX STX MIX eq_refl Hc0 Hs1 (proj1 Hp) MIm FRm
                 STm HEAP0 REP0 HDE ltac:(clear - TX TKB; lia) LOWX (conj (proj1 F2SX) (proj1 (proj2 F2SX))) SZF).
      *  
        subst gF.
        pose proof SP as (LA & REPX & HEAPX & INVX & LOWX & PSX & F2SX & FRX & TX).
        pose proof (ug_acc_after q p lo B tp LB LBL LBL1 LBL' m m1 m' d d1 dF g g1 g'' st1 stF fc1 fc' kept Q64
                      HAQ ACC1 HEAP0 HIDS Hrep1 HIH1 LA HEAPX FRL DRL PK GR SELF) as ACCF.
        pose proof LA as (((MIX & STX & _) & _) & _).
        rewrite USPK in STX.
        exact (ug_skip_eof m_pre m m' st d LB LBL tp fc lo B q p c g stF dF LBL' fc' g'' ra' gp t0' t1' t2' a0' a1' a2' a3'
                 a4' a5' a6' a7' (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' ra0 sv0 sv1 sv2 F' Q64 PRE
                 MUp WMp ACCF REPX HEAPX INVX FRX STX MIX Hc0 (proj1 Hp) HV HE HA SZF).
      *  
        pose proof SP as (LA & REPX & HEAPX & INVX & LOWX & PSX & F2SX & FRX & TX).
        pose proof (ug_acc_after q p lo B tp LB LBL LBL1 LBL' m m1 m' d d1 dF g g1 gF st1 stF fc1 fc' kept Q64
                      HAQ ACC1 HEAP0 HIDS Hrep1 HIH1 LA HEAPX FRL DRL PK GR SELF) as ACCF.
        pose proof LA as (((_ & _ & _ & RHX & _) & _) & _).
        apply (GzErrNullP.zliftS_run_eq _ (fun _ => ZIface.sret (-1, gF))).
        { unfold GzUngetcRunS.ug_tail. reflexivity. }
        apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free DPSImg.psegsS _ ZHooksD.G0 (-1, gF) dF stF _ _)).
        apply evt_done.
        pose proof (ug_rep_frame m' m'' stF (LB ++ LBL') _ lo q p gF REPX HEAPX RHX HATOP LOQ MU WM) as Hrep''.
        pose proof INVX as (RhX & RwX & _ & RcX & _ & R0X & _).
        destruct (ug_finish m_pre m m' m'' st d LB LBL ra0 tp fc lo B q p g stF dF LBL' fc' gF gF (fun _ => False) (-1)
                    Q64 PRE MUp WMp ACCF REPX HEAPX (fun a H => match H with end)
                    (fun x H1 _ => GzRdOpsNrUP.munch1_word m' m'' (q - 32) q x MU ltac:(lia)) WM MI'' ST'' Hrep'' RhX RwX
                    RcX R0X) as (PC & PK2 & PH).
        unfold GzUngetcCaseP.ug_post. cbv beta iota.
        exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m'', LBL'.
        split; [reflexivity|]. exact (conj PC (conj PK2 PH)).
  Qed.

   
  #[local] Lemma ug_from80 : forall (sf f : nat) (q p c : Z) (tp : word) (LB LBL : list block) (lo B : Z) (ra0 sv0 sv1 sv2 : word)
      (m_pre m : mem) (st : PState) (d : DS) (g : gzst) (fc : bv 32) (st1 : PState) (d1 : DS) (m1 : mem)
      (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    ug_run q p c tp LB LBL lo B ra0 sv0 sv1 sv2 m_pre m st d g fc st1 d1 m1 LBL1 fc1 g1 -> 0 < gz_size g1 ->
    (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g1 <= sf)%nat ->
    implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzUngetcRunS.ug_after_ac sf f c g1) d1)
      st1 (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 c) (Z_to_bv 64 p) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 128)) fc1 None m1 (seg_rom DPSImg.psegsS)).
  Proof.
    intros sf f q p c tp LB LBL lo B ra0 sv0 sv1 sv2 m_pre m st d g fc st1 d1 m1 LBL1 fc1 g1 ra gp t0 t1 t2 a0 a1 a2 a3
      a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F RUN HSZ HF HSF.
    destruct (Z.eq_dec (gz_skip g1) 0) as [HSK|HSK]; [| exact (ug_skip sf f q p c tp LB LBL lo B ra0 sv0 sv1 sv2 m_pre m
      st d g fc st1 d1 m1 LBL1 fc1 g1 ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
      RUN HSK HSZ HF HSF)].
    pose proof RUN as (Q64 & PRE & MUp & WMp & MIm & FRm & STm & HEAP0 & REP0 & ACC1 & Hrep1 & HIH1 & HINV & LOW & FOK
                       & FR1 & ST1 & MI1 & Hc0 & Hp & TKB & _ & _).
    apply (ug_from80_noskip sf f m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2
             (Z_to_bv 64 c) (Z_to_bv 64 p) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1
             sv2 F Q64 PRE MUp WMp ACC1 Hrep1 HIH1 HINV FR1 ST1 MI1 eq_refl Hc0); [| lia | exact LOW | exact FOK | lia
             | exact HSK | exact HSZ | exact MIm | exact FRm | exact STm | exact HEAP0 | exact REP0].
    rewrite unsigned_lit by lia. reflexivity.
  Qed.

  #[local] Lemma invw_of : forall g1, GzUngetcInvP.INV g1 -> GzReadSkipW.INVW g1.
  Proof. intros g1 (Rh & Rw & MO & _). exact (conj (conj Rh MO) Rw). Qed.

  #[local] Lemma sfuel_skip : forall g g', gz_skip g' = gz_skip g ->
    GzRdSFuel.GZ_RD_SFUEL g' = GzRdSFuel.GZ_RD_SFUEL g.
  Proof. intros g g' E. unfold GzRdSFuel.GZ_RD_SFUEL. rewrite E. reflexivity. Qed.

  #[local] Lemma size_err_m : forall g e msg a, gz_size (gz_error_m g e msg a) = gz_size g.
  Proof. intros g e msg a. unfold gz_error_m. destruct msg; [destruct (e =? ZIface.Z_MEM_ERROR); [|destruct a]|];
    reflexivity. Qed.

   
  #[local] Lemma ug_from68 : forall (sf f : nat) (q p c : Z) (tp : word) (LB LBL : list block) (lo B : Z) (ra0 sv0 sv1 sv2 : word)
      (m_pre m : mem) (st : PState) (d : DS) (g : gzst) (fc : bv 32) (st1 : PState) (d1 : DS) (m1 : mem)
      (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    ug_run q p c tp LB LBL lo B ra0 sv0 sv1 sv2 m_pre m st d g fc st1 d1 m1 LBL1 fc1 g1 -> 0 < gz_size g1 ->
    (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g1 <= sf)%nat ->
    implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
        (fun hk => ZIface.sbind (GzUngetcRunS.ug_ac g1 hk) (fun g2 => GzUngetcRunS.ug_after_ac sf f c g2 hk)) d1)
      st1 (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 c) (Z_to_bv 64 p) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 104)) fc1 None m1 (seg_rom DPSImg.psegsS)).
  Proof.
    intros sf f q p c tp LB LBL lo B ra0 sv0 sv1 sv2 m_pre m st d g fc st1 d1 m1 LBL1 fc1 g1 ra gp t0 t1 t2 a0 a1 a2 a3
      a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F RUN HSZ HF HSF.
    pose proof RUN as (Q64 & PRE & MUp & WMp & MIm & FRm & STm & HEAP0 & REP0 & ACC1 & Hrep1 & HIH1 & HINV & LOW & FOK
                       & FR1 & ST1 & MI1 & Hc0 & Hp & TKB & SUM1 & ERR1).
    pose proof HINV as (Rh & _).
    pose proof Rh as (Hm & _).
    assert (Hs1 : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by lia; reflexivity).
    destruct (Z.eq_dec (gz_again g1) 0) as [HAG|HAG].
    -  
      apply (GzErrNullP.zliftS_run_eq _ (GzUngetcRunS.ug_after_ac sf f c g1)).
      { unfold GzUngetcRunS.ug_ac. rewrite HAG. reflexivity. }
      pose proof Hrep1 as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
      destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & _ & Hc & L1 & L2 & L3 & L4 & _).
      pose (Pc := fun ms' : machine_state => exists a0' : word,
        ms' = MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 c) (Z_to_bv 64 p) a0' a1 a2 a3 a4 a5 a6 a7 s2 s3
                      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 128)) fc1 None m1
                 (seg_rom DPSImg.psegsS)).
      apply (implM_evt DPSImg.psegsS _ st1 _ Pc).
      + apply (GzRdOpsRdUP.gzungetc_noagain_machine ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 c) (Z_to_bv 64 p)
                 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc1 m1 p g1 pa ma ia oa nx st0 jk hw
                 ef rs fn ni no ao pad1 pad2 zr1 zr2 Pc Hs1 Hm Hc L1 L2 L3 L4 HAG).
        intros a0'. apply evt_done. exists a0'. reflexivity.
      + intros ms' (a0' & ->).
        exact (ug_from80 sf f q p c tp LB LBL lo B ra0 sv0 sv1 sv2 m_pre m st d g fc st1 d1 m1 LBL1 fc1 g1 ra gp t0 t1 t2
                 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F RUN HSZ HF HSF).
    -  
      pose proof (proj2 FOK) as SW.
      pose proof HINV as (_ & _ & MO & _).
      destruct (GzErrorRun.gz_error_none_runL ZHooksD.G0 g1 ZIface.Z_OK (gz_blks g1) MO (Permutation_refl _)
                  (ZHooksS.gs0 d1) SW) as (gr & gh3 & es3 & E3 & _).
      assert (E3' : GzUngetcRunS.ug_ac g1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d1) = Prog.MRet (gr, gh3)).
      { unfold GzUngetcRunS.ug_ac. pose proof HAG as HAG'. apply Z.eqb_neq in HAG'. rewrite HAG'. exact E3. }
      pose proof (ug_err_none_errno d1 g1 ZIface.Z_OK gr gh3 E3) as EN3.
      assert (H0 : implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzUngetcRunS.ug_ac g1) d1) st1
                     (fun r s ms => - 2 ^ 31 <= DslZlibS.zt_errno (DState.d_t (snd r)) < 2 ^ 31 ->
                        implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                                               (GzUngetcRunS.ug_after_ac sf f c (fst r)) (snd r)) s
                          (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
                          ms)
                     (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 c) (Z_to_bv 64 p) a0 a1 a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 104)) fc1 None
                         m1 (seg_rom DPSImg.psegsS))).
      { apply (GzErrNullP.zliftS_run_eq _ (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_OK None)).
        { unfold GzUngetcRunS.ug_ac. apply Z.eqb_neq in HAG. rewrite HAG. reflexivity. }
        apply (again_err_acc ra0 ra gp tp t0 t1 t2 sv0 sv1 sv2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                 t5 t6 F fc fc1 m_pre m m1 st st1 d d1 LB LBL LBL1 p c q lo B g g1 _ PRE MUp WMp MIm FRm STm HEAP0 REP0
                 ACC1 Hrep1 HIH1 HINV LOW FOK FR1 ST1 MI1 HDE ltac:(lia) HAG).
        intros g2 d2 st2 m2 LBL2 a0' a1' a2' a3' a4' a5' a6' a7' t0' t1' t2' t3' t4' t5' t6' F' fc' ACC2 REP2 HEAP2
          INV2 LOW2 FOK2 (alloc & EG2) AL2 FR2 ST2 MI2.
        apply evt_done. cbn [fst snd]. intros ERR2.
        assert (SK2 : gz_skip g2 = gz_skip g1) by (rewrite EG2; apply GzReadFuelSPf.gz_error_m_skip).
        assert (PS2 : gz_pos g2 = gz_pos g1) by (rewrite EG2; apply pos_err_m).
        apply (ug_from80 sf f q p c tp LB LBL lo B ra0 sv0 sv1 sv2 m_pre m st d g fc st2 d2 m2 LBL2 fc' g2
                 (Z_to_bv 64 (AddrPS.f_gzungetc + 128)) gp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7
                 s8 s9 s10 s11 t3' t4' t5' t6' F'); [| rewrite EG2, size_err_m; exact HSZ | exact HF
                 | rewrite (sfuel_skip g1 g2 SK2); exact HSF].
        assert (TK2 : DState.d_alloc_n d2 + 15 < 2 ^ 31) by lia.
        assert (SUM2 : gz_pos g2 + gz_skip g2 <= GzBoundS.GZ_BND) by (rewrite PS2, SK2; exact SUM1).
        unfold ug_run.
        exact (conj Q64 (conj PRE (conj MUp (conj WMp (conj MIm (conj FRm (conj STm (conj HEAP0 (conj REP0 (conj ACC2
                 (conj REP2 (conj HEAP2 (conj INV2 (conj LOW2 (conj FOK2 (conj FR2 (conj ST2 (conj MI2 (conj Hc0 (conj Hp
                 (conj TK2 (conj SUM2 ERR2)))))))))))))))))))))). }
      pose proof (GzLiftSeqP.gzl_implM_leaves DPSImg.psegsS _
                    (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzUngetcRunS.ug_ac g1)) d1 st1 _ _ _ H0
                    (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 _ d1 gr gh3 E3')) as H1.
      refine (GzLiftSeqP.gzl_seq raw_malloc raw_free DPSImg.psegsS _ _ ZHooksD.G0 (GzUngetcRunS.ug_ac g1)
                (fun g2 hk => GzUngetcRunS.ug_after_ac sf f c g2 hk) d1 1 1 7 7 (gz_blks g1)
                (fun g2 kept => Permutation (gz_blks g2) kept /\ GzReadSkipW.INVW g2) (fun g2 => gz_blks g2)
                (fun _ _ _ => True) st1 _ _ _ SW (GzUngetcRunS.ug_ac_runL g1 (invw_of g1 HINV)) _ _ H1 _).
      + intros g2 kept [_ HI2]. exact (GzUngetcRunS.ug_after_ac_runL sf f c g2 HI2).
      + intros g2. exact (GzUngetcRunS.ug_after_ac_lfr sf f c g2).
      + intros g2 d2 sx2 ms2 (HK & (_ & _ & _ & _ & _ & EE2)). cbn [fst snd] in HK, EE2.
        apply HK. rewrite EE2, EN3. exact ERR1.
  Qed.

   
  #[local] Lemma ug_from48 : forall (sf f : nat) (q p c : Z) (tp : word) (LB LBL : list block) (lo B : Z) (ra0 sv0 sv1 sv2 : word)
      (m_pre m : mem) (st : PState) (d : DS) (g : gzst) (fc : bv 32) (st1 : PState) (d1 : DS) (m1 : mem)
      (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    ug_run q p c tp LB LBL lo B ra0 sv0 sv1 sv2 m_pre m st d g fc st1 d1 m1 LBL1 fc1 g1 ->
    (gz_size g1 = 0 -> GzReadM.gz_serious g1 = true) ->
    (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g1 <= sf)%nat ->
    implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzUngetcRunS.ug_rest sf f c g1) d1)
      st1 (ug_post p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 c) (Z_to_bv 64 p) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 72)) fc1 None m1 (seg_rom DPSImg.psegsS)).
  Proof.
    intros sf f q p c tp LB LBL lo B ra0 sv0 sv1 sv2 m_pre m st d g fc st1 d1 m1 LBL1 fc1 g1 ra gp t0 t1 t2 a0 a1 a2 a3
      a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F RUN HLK HF HSF.
    pose proof RUN as (Q64 & PRE & MUp & WMp & MIm & FRm & STm & HEAP0 & REP0 & ACC1 & Hrep1 & HIH1 & HINV & LOW & FOK
                       & FR1 & ST1 & MI1 & Hc0 & Hp & TKB & _ & _).
    pose proof HINV as (Rh & _).
    pose proof Rh as (Hm & _).
    assert (Hs1 : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by lia; reflexivity).
    destruct (GzReadM.gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0)) eqn:ES.
    -  
      apply (GzErrNullP.zliftS_run_eq _ (fun _ => ZIface.sret (-1, g1))).
      { unfold GzUngetcRunS.ug_rest. rewrite ES. reflexivity. }
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free DPSImg.psegsS _ ZHooksD.G0 (-1, g1) d1 st1 _ _)).
      exact (ug_refuse48 m_pre m m1 st d LB LBL tp fc lo B q p g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 (Z_to_bv 64 c)
               (Z_to_bv 64 p) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE
               MUp WMp ACC1 Hrep1 HIH1 HINV FR1 ST1 MI1 Hs1 ES).
    -  
      apply (GzErrNullP.zliftS_run_eq _
               (fun hk => ZIface.sbind (GzUngetcRunS.ug_ac g1 hk) (fun g2 => GzUngetcRunS.ug_after_ac sf f c g2 hk))).
      { unfold GzUngetcRunS.ug_rest. rewrite ES. reflexivity. }
      pose proof Hrep1 as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
      destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & _ & Hc & L1 & L2 & L3 & L4 & Hrg & _).
      destruct Hrg as (_ & _ & _ & _ & Rsz & _ & _ & _ & _ & Rag & _ & _ & _ & _ & _ & _ & _ & _ & Rer & _).
      unfold gz_s32, gz_u32 in Rsz, Rer, Rag.
      assert (HSZ : 0 < gz_size g1).
      { destruct (Z.eq_dec (gz_size g1) 0) as [E|E]; [|lia].
        pose proof HINV as (_ & _ & _ & _ & _ & I0 & _). destruct (I0 E) as [_ A0].
        rewrite (HLK E), A0, E in ES. cbn in ES. discriminate ES. }
      assert (HNS : ~ (gz_err g1 <> 0 /\ gz_err g1 <> -5 /\ gz_again g1 = 0 /\ gz_size g1 = 0)).
      { intros (N0 & N5 & A0 & S0). rewrite A0, S0 in ES. cbn [Z.eqb andb] in ES.
        rewrite (GzUngetcCaseP.ug_serious_of g1 N0 N5) in ES. discriminate ES. }
      pose (Pc := fun ms' : machine_state => exists a0' a1' : word,
        ms' = MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 c) (Z_to_bv 64 p) a0' a1' a2 a3 a4 a5 a6 a7 s2
                      s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 104)) fc1 None m1
                 (seg_rom DPSImg.psegsS)).
      apply (implM_evt DPSImg.psegsS _ st1 _ Pc).
      + apply (GzRdOpsRdUP.gzungetc_pass68_machine ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 c) (Z_to_bv 64 p)
                 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc1 m1 p g1 pa ma ia oa nx st0 jk hw
                 ef rs fn ni no ao pad1 pad2 zr1 zr2 Pc Hs1 Hm Hc L1 L2 L3 L4 Rer Rag
                 ltac:(pose proof (GzUngetcCaseP.ug_size_bound g1 Rh); lia) HNS).
        intros a0' a1'. apply evt_done. exists a0', a1'. reflexivity.
      + intros ms' (a0' & a1' & ->).
        exact (ug_from68 sf f q p c tp LB LBL lo B ra0 sv0 sv1 sv2 m_pre m st d g fc st1 d1 m1 LBL1 fc1 g1 ra gp t0 t1 t2
                 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F RUN HSZ HF HSF).
  Qed.

  

  #[local] Lemma nolook_size : forall g, GzReadM.gz_rhinv g -> (gz_size g = 0 -> gz_how g = LOOK /\ gz_again g = 0) ->
    ((gz_how g =? LOOK) && (gz_have g =? 0)) = false -> 0 < gz_size g.
  Proof.
    intros g (_ & _ & Hbuf & H0 & Hn & _) S0 EL.
    destruct (Z.eq_dec (gz_size g) 0) as [E|E].
    - exfalso. destruct (S0 E) as [HL _].
      assert (HV : gz_have g = 0).
      { destruct (Z.eq_dec (gz_have g) 0) as [V|V]; [exact V|].
        destruct (Hn ltac:(lia)) as (N0 & N1). rewrite E in N1. lia. }
      rewrite HL, HV, !Z.eqb_refl in EL. cbn in EL. discriminate EL.
    - destruct Hbuf as [(E0 & _)|(P0 & _)]; [contradiction | exact P0].
  Qed.

  

  #[local] Lemma ug_entry_nolook : forall (sf f : nat) (p c : Z) (g : gzst) (d : DS) (st : PState) (LB LBL : list block)
      (m : mem) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
    a0 = GzReadP.wz c -> bv_unsigned a1 = p -> 0 < p -> -2147483648 <= c < 2147483648 ->
    (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GzRdOpsP.GZUNGETC_TICKS_W m st d LB LBL ra sp tp fc lo B ->
    GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzUngetcInvP.INV g -> GzBoundS.gz_bndU g -> GzRdOpsP.rd_file_ok g d ->
    ((gz_how g =? LOOK) && (gz_have g =? 0)) = false ->
    implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzUngetcRunS.ug_rest sf f c g) d) st
      (ug_post p g d LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (GzReadP.wz AddrPS.f_gzungetc) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros sf f p c g d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 F fc lo B Ha0 Ha1 Hp Hc0 HF HSF Hpre Hrep HIH HINV BND FOKd EL.
    pose proof HINV as (Rh & _ & _ & _ & _ & R0 & _).
    pose proof Rh as (Hm & _).
    pose proof (nolook_size g Rh R0 EL) as HSZ.
    pose proof BND as (LOW & SUMg).
    assert (FOK : GzUngetcErrP.ue_file_ok g d) by exact (conj (proj1 FOKd) (proj1 (proj2 FOKd))).
    pose proof (proj2 (proj2 FOKd)) as ERR0.
    assert (SUM0 : gz_pos g + gz_skip g <= GzBoundS.GZ_BND).
    { pose proof (GzUngetcCaseP.ug_have_bound g Rh) as HB0. unfold GzBoundS.gz_sum in SUMg. clear - SUMg HB0. lia. }
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & L1 & L2 & L3 & L4 & Hrg & _).
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & _ & _ & _ & HSYSP & _ & _ & HATOP & _).
    destruct HSYSP as (_ & HSTK & HLOD & HMI & _ & _).
    destruct Hxpre as (_ & HSP16 & HRA & _ & _ & _ & _ & _ & _ & HAT & _).
    assert (HPB : p + 248 <= ATOP).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk). lia. }
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    pose proof (bv_unsigned_in_range _ a1) as A1R. unfold bv_modulus in A1R. cbn in A1R.
    set (q := bv_unsigned sp) in *.
    assert (Esp : sp = Z_to_bv 64 q) by (subst q; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Esp in Hpre |- *.
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    destruct Hrg as (Rhow & _). unfold gz_s32, gz_u32 in Rhow.
    pose (Pc := fun ms' : machine_state => exists (m1 : mem) (a0' a1' : word),
      ms' = MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 a0 a1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                    s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzungetc + 72)) fc None m1 (seg_rom DPSImg.psegsS)
      /\ munch [(q - 32, q)] m m1 /\ Frame.wmono DPSImg.psegsS m m1 /\ mem_inv DPSImg.psegsS m1
      /\ stk DPSImg.psegsS m1 lo (q - 32) /\ rw_cells DPSImg.psegsS m1 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    apply (implM_evt DPSImg.psegsS _ st _ Pc).
    - apply (GzRdOpsRdUP.gzungetc_entry48_machine ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Pc Ha1 Hp Hm Hc
               L1 L2 L3 L4).
      { pose proof Rh as (_ & Hhow & _). destruct Hhow as [E|[E|E]]; rewrite E; unfold LOOK, COPY, GZIP; lia. }
      { pose proof (GzUngetcCaseP.ug_have_bound g Rh). lia. }
      { intros [E1 E2]. apply Bool.andb_false_iff in EL as [EL|EL]; apply Z.eqb_neq in EL; contradiction. }
      { exact HSTK. }
      { lia. } { lia. } { lia. } { exact HMI. }
      intros m1 a0' a1' MU1 WM1 MI1 ST1 FR1. apply evt_done.
      exists m1, a0', a1'. exact (conj eq_refl (conj MU1 (conj WM1 (conj MI1 (conj ST1 FR1))))).
    - intros ms' (m1 & a0' & a1' & -> & MU1 & WM1 & MI1 & ST1 & FR1).
      assert (Ea1 : a1 = Z_to_bv 64 p) by (rewrite <- Ha1; symmetry; apply Z_to_bv_bv_unsigned).
      subst a0. rewrite Ea1.
      assert (USPK : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32) by (rewrite unsigned_lit by lia; reflexivity).
      assert (S16 : (q - 32) mod 16 = 0).
      { rewrite <- (Z.mod_add (q - 32) 2 16) by lia. replace (q - 32 + 2 * 16) with q by lia. exact HSP16. }
      assert (TW : 0 <= GzRdOpsP.GZUNGETC_TICKS_W) by (vm_compute; discriminate).
      assert (MU' : munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m m1) by (rewrite USP; exact MU1).
      assert (CPK : @GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S 0 0 m1 st
                      d LB LBL ra (Z_to_bv 64 (q - 32)) tp fc lo B).
      { pose proof (GzWalkKitP.gzk_cpre_lower DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS
                      prelro0S GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZUNGETC_DEPTH_S
                      GzRdOpsP.GZUNGETC_TICKS_W 32 0 0 m m1 st d LB LBL ra ra (Z_to_bv 64 q) tp fc lo B
                      ltac:(lia) ltac:(lia) ltac:(lia) TW Hpre (fun x H => GzErrNullP.munch1w m m1 _ _ x MU' H)
                      (GzErrNullP.magree1 _ _ _ _ MU' WM1) WM1 MI1) as CL.
        rewrite USP in CL. exact (CL ST1 S16 HRA). }
      assert (ACC0 : ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m1 d g st d m1 LBL fc g).
      { apply (GzLoopAccP.acc_init DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS BMAPIN);
          [| exact HL].
        exact (GzDpostSeqP.gz_call_post_frame DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                 RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
                 0 0 m1 st d LB LBL ra (Z_to_bv 64 (q - 32)) tp fc lo B (q - 32) m1 _ CPK
                 ltac:(rewrite USPK; lia) (Frame.munch_refl _ _) (Frame.wmono_refl _ _) MI1
                 ltac:(rewrite USPK; exact ST1)). }
      pose proof (ug_rep_frame m m1 st (LB ++ LBL) _ lo q p g Hrep HIH HR HATOP ltac:(lia) MU1 WM1) as REP1.
      assert (TK : DState.d_alloc_n d + 15 < 2 ^ 31) by (unfold GzRdOpsP.GZUNGETC_TICKS_W in HAT; lia).
      assert (HP64 : 0 < p < 2 ^ 64) by lia.
      assert (Q64 : 0 <= q < 2 ^ 64) by lia.
      assert (HLK : gz_size g = 0 -> GzReadM.gz_serious g = true) by (intros E; exfalso; lia).
      apply (ug_from48 sf f q p c tp LB LBL lo B ra s0 s1 s2 m m1 st d g fc st d m1 LBL fc g ra gp t0 t1 t2 a0' a1' a2 a3
               a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F); [| exact HLK | exact HF | exact HSF].
      unfold ug_run.
      exact (conj Q64 (conj Hpre (conj MU1 (conj WM1 (conj MI1 (conj FR1 (conj ST1 (conj HIH (conj Hrep (conj ACC0
               (conj REP1 (conj HIH (conj HINV (conj LOW (conj FOK (conj FR1 (conj ST1 (conj MI1 (conj Hc0 (conj HP64
               (conj TK (conj SUM0 ERR0)))))))))))))))))))))).
  Qed.

  

  #[local] Lemma ug_entry_look : forall (sf f : nat) (p c : Z) (g : gzst) (d : DS) (st : PState) (LB LBL : list block)
      (m : mem) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
    a0 = GzReadP.wz c -> bv_unsigned a1 = p -> 0 < p -> -2147483648 <= c < 2147483648 ->
    (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    @GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GzRdOpsP.GZUNGETC_TICKS_W m st d LB LBL ra sp tp fc lo B ->
    GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzUngetcInvP.INV g -> GzBoundS.gz_bndU g -> GzRdOpsP.rd_file_ok g d ->
    ((gz_how g =? LOOK) && (gz_have g =? 0)) = true ->
    implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
        (fun hk => ZIface.sbind (GzUngetcRunS.ug_head g hk) (fun g1 => GzUngetcRunS.ug_rest sf f c g1 hk)) d) st
      (ug_post p g d LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (GzReadP.wz AddrPS.f_gzungetc) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros sf f p c g d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 F fc lo B Ha0 Ha1 Hp Hc0 HF HSF Hpre Hrep HIH HINV BND FOK EL.
    pose proof HINV as (Rh & Rw & Rm & Rcp & Rea & R0 & Rrg).
    pose proof Rh as (Hm & _).
    apply andb_true_iff in EL as [EL1 EL2]. apply Z.eqb_eq in EL1. apply Z.eqb_eq in EL2.
    pose proof FOK as (FD & SWd & ERd).
     
    assert (RIE : GzReadRun.gz_rinvE g) by exact (conj (conj Rh EL2) Rm).
    pose proof (GzReadSzPf.gz_look_runSZ g RIE Rw R0) as RSZ.
    destruct (RSZ (ZHooksS.gs0 d) SWd) as ([rcE gE] & ghE & esE & EE & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
     
    apply (GzErrNullP.zliftS_run_eq _ (fun hk => ZIface.sbind (GzReadFuel.rd_look StrError.strerror_m hk g)
                                                  (fun r => GzUngetcRunS.ug_rest sf f c (snd r) hk))).
    { unfold GzUngetcRunS.ug_head. rewrite EL1, EL2, !Z.eqb_refl. cbn [andb].
      cbv [ZIface.sbind ZIface.sret]. rewrite EE. cbn [Prog.mbind fst snd]. reflexivity. }
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & L1 & L2 & L3 & L4 & Hrg & _).
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & _ & _ & HSYSP & _ & _ & HATOP & _).
    destruct HSYSP as (_ & HSTK & HLOD & HMI & _ & _).
    destruct Hxpre as (_ & HSP16 & HRA & _ & _ & _ & _ & _ & HAN & HAT & _ & HIDS).
    assert (HPB : p + 248 <= ATOP).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk). lia. }
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    pose proof (bv_unsigned_in_range _ a1) as A1R. unfold bv_modulus in A1R. cbn in A1R.
    set (q := bv_unsigned sp) in *.
    assert (Esp : sp = Z_to_bv 64 q) by (subst q; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Esp in Hpre |- *.
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose (Pc := fun ms' : machine_state => exists (m1 : mem) (a1' : word),
      ms' = MS (mkR (Z_to_bv 64 (AddrPS.f_gzungetc + 72)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 a0 a1 a1 a1' a2 a3 a4 a5 a6
                    a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrPS.f_gz_look) fc None m1
                 (seg_rom DPSImg.psegsS)
      /\ munch [(q - 32, q)] m m1 /\ Frame.wmono DPSImg.psegsS m m1 /\ mem_inv DPSImg.psegsS m1
      /\ stk DPSImg.psegsS m1 lo (q - 32) /\ rw_cells DPSImg.psegsS m1 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    apply (implM_evt DPSImg.psegsS _ st _ Pc).
    -  
      apply (GzRdOpsRdUP.gzungetc_look_call_machine ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Pc Ha1 Hp Hm
               Hc L1 L2 L3 L4 EL1 EL2).
      { exact HSTK. } { lia. } { lia. } { lia. } { exact HMI. }
      intros m1 a1' MU1 WM1 MI1 ST1 FR1. apply evt_done.
      exists m1, a1'. exact (conj eq_refl (conj MU1 (conj WM1 (conj MI1 (conj ST1 FR1))))).
    - intros ms' (m1 & a1' & -> & MU1 & WM1 & MI1 & ST1 & FR1).
      assert (Ea1 : a1 = Z_to_bv 64 p) by (rewrite <- Ha1; symmetry; apply Z_to_bv_bv_unsigned).
      subst a0. rewrite Ea1.
      assert (USPK : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32) by (rewrite unsigned_lit by lia; reflexivity).
      assert (UP : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by lia; reflexivity).
      assert (S16 : (q - 32) mod 16 = 0).
      { rewrite <- (Z.mod_add (q - 32) 2 16) by lia. replace (q - 32 + 2 * 16) with q by lia. exact HSP16. }
      assert (TW : 0 <= GzRdOpsP.GZUNGETC_TICKS_W) by (vm_compute; discriminate).
      assert (MU' : munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m m1) by (rewrite USP; exact MU1).
      assert (ST' : stk DPSImg.psegsS m1 lo (bv_unsigned (Z_to_bv 64 q) - 32)) by (rewrite USP; exact ST1).
      assert (FR' : rw_cells DPSImg.psegsS m1 (bv_unsigned (Z_to_bv 64 q) - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
        by (rewrite USP; exact FR1).
       
      assert (CP0 : GzCallP.gz_call_post DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                      (Z_to_bv 64 q) tp LB LBL (fun _ => False) lo m st d m1 LBL fc B).
      { exact (GzWalkKitFrameP.gzk_post_push DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                 prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                 GZUNGETC_DEPTH_S GzRdOpsP.GZUNGETC_TICKS_W 32 m st d LB LBL ra (Z_to_bv 64 q) tp fc lo B m1
                 [C8 s2; C8 s1; C8 s0; C8 ra] ltac:(lia) Hpre MU' WM1 MI1 ST' FR' eq_refl). }
       
      assert (CPK : @GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S 0 0 m1 st
                      d LB LBL ra (Z_to_bv 64 (q - 32)) tp fc lo B).
      { pose proof (GzWalkKitP.gzk_cpre_lower DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS
                      prelro0S GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZUNGETC_DEPTH_S
                      GzRdOpsP.GZUNGETC_TICKS_W 32 0 0 m m1 st d LB LBL ra ra (Z_to_bv 64 q) tp fc lo B
                      ltac:(lia) ltac:(lia) ltac:(lia) TW Hpre (fun x H => GzErrNullP.munch1w m m1 _ _ x MU' H)
                      (GzErrNullP.magree1 _ _ _ _ MU' WM1) WM1 MI1) as CL.
        rewrite USP in CL. exact (CL ST1 S16 HRA). }
      assert (ACC0 : ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m1 d g st d m1 LBL fc g).
      { apply (GzLoopAccP.acc_init DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS BMAPIN);
          [| exact HL].
        exact (GzDpostSeqP.gz_call_post_frame DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                 RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
                 0 0 m1 st d LB LBL ra (Z_to_bv 64 (q - 32)) tp fc lo B (q - 32) m1 _ CPK
                 ltac:(rewrite USPK; lia) (Frame.munch_refl _ _) (Frame.wmono_refl _ _) MI1
                 ltac:(rewrite USPK; exact ST1)). }
       
      assert (HPRE : @GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                       GZLOOK_DEPTH_S GzReadP.GZLOOK_TICKS_S m1 st d LB LBL (Z_to_bv 64 (AddrPS.f_gzungetc + 72))
                       (Z_to_bv 64 (q - 32)) tp fc lo B).
      { replace (q - 32) with (bv_unsigned (Z_to_bv 64 q) - 32) by lia.
        eapply GzWalkKitFrameP.gzk_pre_kt with (GZ_PRELRO_FRAME := GZ_PRELRO_FRAME) (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES)
          (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RHEAP_TLS0 := GZ_RHEAP_TLS0)
          (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
          (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (TLSB0 := TLSB0) (STACK := GZUNGETC_DEPTH_S)
          (TICKS := GzRdOpsP.GZUNGETC_TICKS_W) (k := 32).
        - lia.
        - reflexivity.
        - exact HDL0.
        - lia.
        - exact Hpre.
        - exact CP0.
        - intros a [].
        - reflexivity.
        - reflexivity.
        - lia.
        - unfold GzReadP.GZLOOK_TICKS_S. clear - HAT. unfold GzRdOpsP.GZUNGETC_TICKS_W in HAT. lia.
        - exact ST'.
        - vm_compute. reflexivity. }
       
      pose proof (ug_rep_frame m m1 st (LB ++ LBL) _ lo q p g Hrep HIH HR HATOP ltac:(lia) MU1 WM1) as REPm1.
       
      pose proof Rw as (RWB & WQ & UI).
      assert (HPL : GzReadM.gz_rinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g
                    /\ GzReadRun.gz_rdWB g /\ gz_how g = LOOK
                    /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP).
      { destruct BND as (LOWg & SUMg).
        assert (SUMS : GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP).
        { unfold GzBoundS.GZ_STEP. clear - SUMg. lia. }
        exact (conj (conj Rh EL2) (conj WQ (conj UI (conj Rm (conj RWB (conj EL1 (conj LOWg SUMS))))))). }
      pose proof (HLOOK p g a1' a2) as HL0.
      unfold GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH in HL0.
      pose proof (HL0 d st LB LBL m1 (Z_to_bv 64 (AddrPS.f_gzungetc + 72)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2
                    (GzReadP.wz c) (Z_to_bv 64 p) (Z_to_bv 64 p) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                    t5 t6 F fc lo B (conj UP (conj eq_refl eq_refl)) HPRE REPm1 HIH HPL FOK I
                    (fun a H => False_ind _ H) (fun a H => False_ind _ H)) as H0.
      clear HL0.
      pose proof (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ RSZ) as RLD.
      pose proof (GzFetchTurnP.gf_leaves DPSImg.psegsS _ _ 4 _ _ d st _ _ RLD SWd HAN
                    ltac:(intro; cbv beta; clear - HAT; unfold GzRdOpsP.GZUNGETC_TICKS_W in HAT; lia) H0) as H1.
      pose proof (GzLiftSeqP.gzl_implM_leaves DPSImg.psegsS _
                    (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g))
                    d st _ _ _ H1
                    (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 _ d (rcE, gE) ghE EE)) as H2.
      pose proof (GzFetchTurnP.gf_leaves_blk DPSImg.psegsS _ _ 4 _ _ d st _ _ RLD SWd HAN
                    ltac:(intro; cbv beta; clear - HAT; unfold GzRdOpsP.GZUNGETC_TICKS_W in HAT; lia) HND
                    ltac:(intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 HIDS) y Hy)) H2) as H3.
       
      refine (GzLiftSeqP.gzl_seq raw_malloc raw_free DPSImg.psegsS _ _ ZHooksD.G0
                (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g)
                (fun r hk => GzUngetcRunS.ug_rest sf f c (snd r) hk) d 4 4 8 8 (gz_blks g) _ (fun a => gz_blks (snd a))
                (fun _ _ _ => True) st _ _ _ SWd RSZ _ _ H3 _).
      + intros [rc1 g1] kept (((I1 & _ & _) & W1) & _ & _ & _). cbn [snd] in *.
        exact (GzUngetcRunS.ug_rest_runL sf f c g1 (conj I1 W1)).
      + intros [rc1 g1]. exact (GzUngetcRunS.ug_rest_lfr sf f c g1).
      + intros [rcF g1] d2 st2 ms2 Q1H.
        destruct Q1H as (((QC & S2 & C2 & A2 & _) & (EA1 & ES2 & EC2 & ET2 & EY2 & EE2)) & FRL & DRL & (kept & (RK & GR))).
        cbn [fst snd] in *. injection EA1 as EA1 EG1. subst rcE gE.
        cbv beta iota in QC.
        destruct QC as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                        & EMS & CP2 & LK2 & HEAP2 & DP2 & (HP2 & MK2 & MO2 & RWB2)).
        cbn [fst snd] in *. subst ms2.
        destruct HP2 as ((REP1 & RH1) & WQ1 & UI1 & CP1).
        destruct RK as (((I1 & PK & SELF) & W1) & SZ1 & _ & HLK1). cbn [snd] in PK, SELF, SZ1, HLK1.
         
        pose proof (GzGrowS_proof.look_FR _ (ZHooksS.hooksS ZHooksD.G0) g (ZHooksS.gs0 d) (rcF, g1) ghE EE) as (Pq & Sq).
        cbn [snd] in Pq, Sq.
        assert (NCP : gz_how g <> COPY) by (rewrite EL1; unfold LOOK, COPY; lia).
        pose proof (GzEAKeepLoad.gz_look_ea StrError.strerror_m (ZHooksS.hooksS ZHooksD.G0) g (ZHooksS.gs0 d) (rcF, g1)
                      ghE NCP Rea EE) as EA1. cbn [snd] in EA1.
        assert (RG1 : gz_ranges g1).
        { pose proof REP1 as REP1'. unfold GzReadP.rep, GzStateP.gzrep in REP1'.
          destruct REP1' as (pa' & ma' & ia' & oa' & nx' & stx & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & pad1'
                             & pad2' & zr1' & zr2' & _ & _ & _ & _ & _ & _ & RG1 & _).
          exact RG1. }
        assert (INV1 : GzUngetcInvP.INV g1).
        { split; [exact RH1|]. split; [exact (conj RWB2 (conj WQ1 UI1))|]. split; [exact MO2|]. split; [exact CP1|].
          split; [exact EA1|]. split; [exact SZ1 | exact RG1]. }
        pose proof RH1 as (_ & _ & _ & HH1 & _). cbn [snd] in HH1.
        assert (LOW1 : GzBoundS.gz_lowU g1).
        { destruct BND as ((LS & LP) & _). unfold GzBoundS.gz_lowU. rewrite EL2 in LP. rewrite Pq, Sq. clear - LS LP HH1.
          lia. }
        assert (FOK1 : GzUngetcErrP.ue_file_ok g1 d2) by exact (conj (proj1 DP2) (proj1 (proj2 DP2))).
        pose proof (proj2 (proj2 DP2)) as ERR1.
        assert (SUM1 : gz_pos g1 + gz_skip g1 <= GzBoundS.GZ_BND).
        { destruct BND as (_ & SUMg). unfold GzBoundS.gz_sum in SUMg. rewrite EL2 in SUMg. rewrite Pq, Sq.
          clear - SUMg. lia. }
         
        assert (FPB : forall a, GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a ->
                                GzCallP.gz_in_blks (LB ++ LBL) a /\ a < bv_unsigned (Z_to_bv 64 (q - 32))).
        { intros a Ha. split; [exact (GzUngetcErrP.ue_fp_in_blks gz_defrep gz_infrep m _ p g _ a Hrep HIH Ha)|].
          destruct (@GzUngetcErrP.ue_fp_below rc RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st _ m m _ p g a HR Hrep HIH Ha)
            as ((_ & LA) & _).
          rewrite USPK. clear - LA HLOD HATOP HD32. lia. }
        pose proof (GzLoopTurnP.acc_turn DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS bmapS
                      GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP GZ_RHEAP_DISJ
                      UNKEPT NAMED LOOKUP (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m1 d g st d m1 LBL fc g
                      (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) st2 d2 m' LBL' fc' g1
                      kept ACC0 HIH HIDS CP2
                      (fun a H => match H with or_introl H1 => or_introl H1 | or_intror H2 => False_ind _ H2 end)
                      (fun a H => False_ind _ H) LK2 HEAP2 MK2 FPB FRL DRL PK GR SELF S2 C2 (proj1 A2)) as ACC1.
         
        pose proof (@GzUngetcSkipKitP.frame_kept rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                      rclientS GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_RHEAP_BELOW GZ_SCHED_BELOW GZ_TSYS_BELOW GZLOOK_DEPTH_S
                      GzReadP.GZLOOK_TICKS_S m1 st d LB LBL (Z_to_bv 64 (AddrPS.f_gzungetc + 72)) (Z_to_bv 64 (q - 32)) tp fc
                      lo B q _ st2 d2 m' LBL' fc' s2 s1 s0 ra HPRE USPK HDL0 CP2
                      (fun a H => match H with or_introl H1 => proj1 (FPB a H1) | or_intror H2 => False_ind _ H2 end) FR1)
          as FR2.
        pose proof CP2 as ((MI2 & ST2 & _) & _). rewrite USPK in ST2.
        assert (RP : ret_pc (Z_to_bv 64 (AddrPS.f_gzungetc + 72)) = Z_to_bv 64 (AddrPS.f_gzungetc + 72)).
        { apply ret_pc_even; [split|]; vm_compute; first [discriminate | reflexivity]. }
        rewrite RP.
        assert (TK : DState.d_alloc_n d2 + 15 < 2 ^ 31)
          by (clear - HAT A2; unfold GzRdOpsP.GZUNGETC_TICKS_W in HAT; lia).
        assert (HP64 : 0 < p < 2 ^ 64) by (clear - Hp A1R Ha1; lia).
        assert (Q64 : 0 <= q < 2 ^ 64) by (clear - SPR; lia).
        apply (ug_from48 sf f q p c tp LB LBL lo B ra s0 s1 s2 m m1 st d g fc st2 d2 m' LBL' fc' g1
                 (Z_to_bv 64 (AddrPS.f_gzungetc + 72)) gp t0' t1' t2' (GzReadP.wz rcF) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6
                 s7 s8 s9 s10 s11 t3' t4' t5' t6' F'); [| exact HLK1 | exact HF | rewrite (sfuel_skip g g1 Sq); exact HSF].
        unfold ug_run.
        exact (conj Q64 (conj Hpre (conj MU1 (conj WM1 (conj MI1 (conj FR1 (conj ST1 (conj HIH (conj Hrep (conj ACC1
                 (conj REP1 (conj HEAP2 (conj INV1 (conj LOW1 (conj FOK1 (conj FR2 (conj ST2 (conj MI2 (conj Hc0 (conj HP64
                 (conj TK (conj SUM1 ERR1)))))))))))))))))))))).
  Qed.
  

  Theorem gzungetc_top :
    @GzRdOpsP.gzungetc_stmtWRK rc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
      prelro0S bmapS gz_defrep gz_infrep AddrPS.f_gzungetc GZUNGETC_DEPTH_S.
  Proof.
    intros p g c f sf Hc HF HSF.
    unfold GzRdOpsP.rdo_contractKD, GzRdOpsP.rdo_contractXD.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc lo B (Ha0 & Ha1 & Hp) Hpre Hrep HIH (Rh & Rw & Rm & Rcp & Rea & R0 & BND) FOK _ _.
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & _ & _ & _ & _ & _ & RG & _).
    assert (HINV : GzUngetcInvP.INV g) by exact (conj Rh (conj Rw (conj Rm (conj Rcp (conj Rea (conj R0 RG)))))).
    pose proof Rh as (HM & _).
    apply (GzErrNullP.zliftS_run_eq _
             (fun hk => ZIface.sbind (GzUngetcRunS.ug_head g hk) (fun g1 => GzUngetcRunS.ug_rest sf f c g1 hk))).
    { cbv beta. rewrite (GzUngetcRunS.ug_model_eq sf f c g _ HM). reflexivity. }
    destruct ((gz_how g =? LOOK) && (gz_have g =? 0)) eqn:EL.
    - exact (ug_entry_look sf f p c g d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6 F fc lo B Ha0 Ha1 Hp Hc HF HSF Hpre Hrep HIH HINV BND FOK EL).
    - apply (GzErrNullP.zliftS_run_eq _ (GzUngetcRunS.ug_rest sf f c g)).
      { unfold GzUngetcRunS.ug_head. rewrite EL. reflexivity. }
      exact (ug_entry_nolook sf f p c g d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B Ha0 Ha1 Hp Hc HF HSF Hpre Hrep HIH HINV BND FOK EL).
  Qed.
End TopG.
