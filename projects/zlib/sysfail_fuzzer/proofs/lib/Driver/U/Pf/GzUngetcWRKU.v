(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzRdOpsM GzBoundS GzRunFacts GzUngetcRunS GzRdSFuel GzReadCP0 GzReadRunPd GzReadTurnKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzDpostSeqP ZliftSKitP GzRclientLaws GzLoopAccP
  GzBmapLawsP GzRdOpsP GzReadPW2 GzGrantLaws.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzOpenSU GzHandleSU GzRdOpsSU GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzRdOpsNrSU GzUngetcWalkU GzUngetcCaseU GzUngetcErrU GzUngetcCallU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SB := AddrUS.d_fabsent.

Local Ltac to_evtP :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

Section WU.
  Context {rc : runConstT}.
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
  Variables (GZERROR_STACK_S GZUNGETC_DEPTH_SU : Z).
  Hypothesis GZERROR_STACK_NN : 0 <= GZERROR_STACK_S.
  Hypothesis HDE : GZERROR_STACK_S + 32 <= GZUNGETC_DEPTH_SU.
  Hypothesis HD32 : 32 <= GZUNGETC_DEPTH_SU.
  Hypothesis ERRD : @GzOpenSU.gz_error_spec_sU_stmtD rc DUSImg.psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp
                      rauxv_okS str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep
                      GZERROR_STACK_S.
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc DUSImg.psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc DUSImg.psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME DUSImg.psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc DUSImg.psegsUS prelro0S.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES SB RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc DUSImg.psegsUS rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT DUSImg.psegsUS rpresS rclientS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT SB sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS0 : GzCallP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS SB RHEAP sched_fp RATPS.
  Hypothesis GZ_RAUXV_TSYS : GzCallP.GZ_RAUXV_TSYS DUSImg.psegsUS SB RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RHEAP_TSYS : GzCallP.GZ_RHEAP_TSYS DUSImg.psegsUS SB RHEAP RATPS.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc DUSImg.psegsUS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GzCallP.GZ_SCHED_APART_TSYS SB sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GzCallP.GZ_TSYS_BELOW rc SB RATPS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME DUSImg.psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME DUSImg.psegsUS gz_infrep.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr DUSImg.psegsUS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZ_RHEAP_NOT_RO : forall (st : PState) (LB : list block) (m : mem) (k : block) (a : Z),
    RHEAP st LB m -> In k LB -> blk_addr k <= a < blk_addr k + blk_size k ->
    Mem.ro_addr DUSImg.psegsUS (Z_to_bv 64 a) = false.
  Hypothesis GZ_RPRES_NONCLIENT : GzRclientLaws.GZ_RPRES_NONCLIENT rpresS rclientS.
  Hypothesis GZ_RCLIENT_HEAP : GzRclientLaws.GZ_RCLIENT_HEAP RHEAP rclientS.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
   
  Hypothesis GZ_RHEAP_HSTORE : @GzCallP.GZ_RHEAP_HSTORE rc DUSImg.psegsUS RHEAP.
  Hypothesis GZ_RAUXV_HSTORE : @GzCallP.GZ_RAUXV_HSTORE rc DUSImg.psegsUS RHEAP rauxv_okS.
  Hypothesis GZ_RHEAP_DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis GZ_RHEAP_POS : GzCallP.GZ_RHEAP_POS RHEAP.
   
  Hypothesis UNKEPT : GzGrantLaws.GZ_GRANT_UNKEPT RHEAP lbl_relS bmapS.
  Hypothesis NAMED : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
  Variables GZSKIP_DEPTH_SU GZLOOK_DEPTH_SU : Z.
  Hypothesis GZSKIP_DEPTH_NN : 0 <= GZSKIP_DEPTH_SU.
  Hypothesis GZLOOK_DEPTH_NN : 0 <= GZLOOK_DEPTH_SU.
  Hypothesis HDSK : GZSKIP_DEPTH_SU + 32 <= GZUNGETC_DEPTH_SU.
  Hypothesis HDLK : GZLOOK_DEPTH_SU + 32 <= GZUNGETC_DEPTH_SU.
  Hypothesis HGSKIP : @GzReadSUW.gz_skip_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                        rclientS bmapS gz_defrep gz_infrep GZSKIP_DEPTH_SU.
  Hypothesis HGLOOK : @GzReadSUW.gz_look_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                        rclientS bmapS gz_defrep gz_infrep GZLOOK_DEPTH_SU.

   
  Local Notation SKIPACC := (@GzUngetcCallU.ungetc_skip_accU rc SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZERROR_STACK_S GZUNGETC_DEPTH_SU GzRdOpsP.GZUNGETC_TICKS_W
    GZERROR_STACK_NN ERRD GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME
    GZ_PRELRO_RPRES GZ_RPRES_STK GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_TLS_CLIENT GZ_RHEAP_TLS0
    TLSB0 GZ_RCLIENT_ABOVE BMAP_IN GZ_HEAP_APART_XSYS GZ_RAUXV_TSYS GZ_RHEAP_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS
    GZ_SCHED_DSTATE GZ_TSYS_BELOW FDH FIH GZ_STR_OUT_RO GZ_RHEAP_NOT_RO GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP
    LOOKUP GZ_RHEAP_DISJ UNKEPT NAMED GZSKIP_DEPTH_SU GZLOOK_DEPTH_SU GZSKIP_DEPTH_NN GZLOOK_DEPTH_NN
    (@eq_refl Z AddrUS.d_fabsent) HGSKIP HGLOOK).
  Local Notation LOOKACC := (@GzUngetcCallU.ungetc_look_accU rc SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZERROR_STACK_S GZUNGETC_DEPTH_SU GzRdOpsP.GZUNGETC_TICKS_W
    GZERROR_STACK_NN ERRD GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME
    GZ_PRELRO_RPRES GZ_RPRES_STK GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_TLS_CLIENT GZ_RHEAP_TLS0
    TLSB0 GZ_RCLIENT_ABOVE BMAP_IN GZ_HEAP_APART_XSYS GZ_RAUXV_TSYS GZ_RHEAP_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS
    GZ_SCHED_DSTATE GZ_TSYS_BELOW FDH FIH GZ_STR_OUT_RO GZ_RHEAP_NOT_RO GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP
    LOOKUP GZ_RHEAP_DISJ UNKEPT NAMED GZSKIP_DEPTH_SU GZLOOK_DEPTH_SU GZSKIP_DEPTH_NN GZLOOK_DEPTH_NN
    (@eq_refl Z AddrUS.d_fabsent) HGSKIP HGLOOK).

   
  Local Notation SKP tp f sf d1 g1 :=
    (GzReadPW2.rd_f2s g1 d1 /\ errno_addr tp mod 4 = 0 /\ (GzReadM.GZ_RD_FUEL <= f)%nat
     /\ (GzRdSFuel.GZ_RD_SFUEL g1 <= sf)%nat /\ GzBoundS.gz_sum g1 <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
     /\ DState.d_alloc_n d1 + GzReadSUW.GZSKIP_TICKS_WU + 1 < 2 ^ 31).

  Local Notation ug_postU := (GzUngetcCaseU.ug_post RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
                                gz_infrep).
  Local Notation ACC := (GzLoopAccP.acc DUSImg.psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS).

   
  Definition ug_tail_m (c : Z) (g3 : gzst) (hk : ZHooksS.gzhooks ZHooksS.zgS) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
    if gz_have g3 =? 0 then ZIface.sret (c, GzRdOpsM.gz_push_empty c g3)
    else if gz_have g3 =? 2 * gz_size g3 then
      if GzReadM.gz_serious g3 then ZIface.sret (-1, g3)
      else ZIface.sbind (GzErrorS.gz_error_h hk g3 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room))
             (fun g4 => ZIface.sret (-1, g4))
    else ZIface.sret (c, GzRdOpsM.gz_push c (if gz_next g3 =? 0 then GzRdOpsM.gz_slide g3 else g3)).

   
  Lemma ug_tail_all_U : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word)
      (fc : bv 32) (lo B q p c : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_SU
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m -> mem_inv DUSImg.psegsUS m ->
    rw_cells DUSImg.psegsUS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DUSImg.psegsUS m lo (q - 32) ->
    GzHandleSU.gz_ptrU p ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 -> GzBoundS.gz_lowU g1 -> GzUngetcErrU.ue_file_ok g1 d1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    mem_inv DUSImg.psegsUS m1 ->
    DState.d_alloc_n d1 + 1 < 2 ^ 31 -> 0 <= c < 2^31 -> 0 < gz_size g1 ->
    implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (ug_tail_m c g1) d1) st1
      (ug_postU p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrUS.f_gzungetc + 176)) fc1 None m1 (seg_rom DUSImg.psegsUS)).
  Proof.
    intros m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5
      s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp MI0 FR0 ST0 HPU HIH0 Hrep0 ACC1 Hrep1 HIH1 HINV
      HLOW HFOK FR ST MI TKB Hcr Hsz.
    pose proof (GzUngetcInvP.inv_facts g1 HINV) as (HH0 & HNX & _).
    pose proof HINV as (Hrh & _).
    pose proof Hrh as (Hm & _).
    unfold ug_tail_m.
    destruct (Z.eq_dec (gz_have g1) 0) as [H0|H0].
    { rewrite (proj2 (Z.eqb_eq _ _) H0).
      apply GzRdOpsNrSU.nr_implMU with (r := (c, GzRdOpsM.gz_push_empty c g1)); [reflexivity|].
      eapply GzUngetcCaseU.ug_tail_pushe_U; eassumption. }
    rewrite (proj2 (Z.eqb_neq _ _) H0).
    destruct (Z.eq_dec (gz_have g1) (2 * gz_size g1)) as [HF|HF].
    { rewrite (proj2 (Z.eqb_eq _ _) HF).
      destruct (GzReadM.gz_serious g1) eqn:ES.
      - apply GzRdOpsNrSU.nr_implMU with (r := (-1, g1)); [reflexivity|].
        eapply GzUngetcCaseU.ug_tail_full_serious_U; eassumption.
      - assert (HE : gz_err g1 = 0 \/ gz_err g1 = -5).
        { destruct (Z.eq_dec (gz_err g1) 0) as [E0|E0]; [left; exact E0|].
          destruct (Z.eq_dec (gz_err g1) (-5)) as [E5|E5]; [right; exact E5|].
          rewrite (GzUngetcCaseU.ug_serious_of g1 E0 E5) in ES. discriminate. }
        pose proof Hrep1 as Hrep0'. unfold GzReadP.rep, gzrep in Hrep0'.
        destruct Hrep0' as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1
                            & zr2 & _ & Hcl & L1' & L2 & L3 & L4 & _).
        pose proof (GzUngetcCaseU.ug_size_bound g1 Hrh) as SZB.
        to_evtP.
        eapply GzUngetcWalkU.gzungetc_haveF_U; [exact Hm | clear - Hsz SZB; lia | exact HF | exact Hcl | exact L1'
          | exact L2 | exact L3 | exact L4 |].
        intros a0x a1x a3x. apply evt_done.
        change (ug_postU p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
          with (GzUngetcErrU.ug_post SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep gz_infrep
                  p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B).
        eapply (GzUngetcErrU.ungetc_room_err_accU' SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS
                  prelro0S rclientS bmapS gz_defrep gz_infrep GZERROR_STACK_S GZUNGETC_DEPTH_SU GzRdOpsP.GZUNGETC_TICKS_W
                  GZERROR_STACK_NN ERRD GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
                  GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RPRES_STK GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_TRANS
                  GZ_RPRES_WEAKEN GZ_TLS_CLIENT GZ_RHEAP_TLS0 TLSB0 GZ_RCLIENT_ABOVE BMAP_IN GZ_HEAP_APART_XSYS
                  GZ_RAUXV_TSYS GZ_RHEAP_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW FDH FIH
                  GZ_STR_OUT_RO GZ_RHEAP_NOT_RO GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP); eassumption. }
    rewrite (proj2 (Z.eqb_neq _ _) HF).
    assert (HHV : 0 < gz_have g1 < 2 * gz_size g1).
    { destruct (HNX ltac:(clear - HH0 H0; lia)) as (NX0 & NXH). clear - HH0 H0 HF NX0 NXH. lia. }
    destruct (Z.eq_dec (gz_next g1) 0) as [N0|N0].
    - rewrite (proj2 (Z.eqb_eq _ _) N0).
      apply GzRdOpsNrSU.nr_implMU with (r := (c, GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g1))); [reflexivity|].
      eapply GzUngetcCaseU.ug_tail_slide_U; eassumption.
    - rewrite (proj2 (Z.eqb_neq _ _) N0).
      apply GzRdOpsNrSU.nr_implMU with (r := (c, GzRdOpsM.gz_push c g1)); [reflexivity|].
      eapply GzUngetcCaseU.ug_tail_push_U; eassumption.
  Qed.

   
  Lemma ug_after_U : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word)
      (fc : bv 32) (lo B q p c : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (r : Z * gzst)
      (skipped : bool)
      (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_SU
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m -> mem_inv DUSImg.psegsUS m ->
    rw_cells DUSImg.psegsUS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DUSImg.psegsUS m lo (q - 32) ->
    GzHandleSU.gz_ptrU p ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 (snd r) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p (snd r) ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) (snd r) (LB ++ LBL1) ->
    GzUngetcInvP.INV (snd r) -> GzBoundS.gz_lowU (snd r) -> GzUngetcErrU.ue_file_ok (snd r) d1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    mem_inv DUSImg.psegsUS m1 ->
    DState.d_alloc_n d1 + 1 < 2 ^ 31 -> - 2^31 <= c < 2^31 -> 0 < gz_size (snd r) ->
    (fst r = 0 \/ fst r = -1) -> (skipped = false -> fst r = 0) ->
    implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzUngetcRunS.ug_tail c r) d1) st1
      (ug_postU p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c)
               (if skipped then Z_to_bv 64 (fst r) else a0) a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrUS.f_gzungetc + (if skipped then 156 else 172))) fc1 None m1 (seg_rom DUSImg.psegsUS)).
  Proof.
    intros m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 [rv g3] skipped ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6
      a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp MI0 FR0 ST0 HPU HIH0 Hrep0 ACC1 Hrep1
      HIH1 HINV HLOW HFOK FR ST MI TKB Hcr Hsz Hrc Hns.
    cbn [fst snd] in *.
    unfold GzUngetcRunS.ug_tail. cbn [fst snd].
    assert (RET : forall v pc a0' a1',
      (pc = 468) ->
      evt DUSImg.psegsUS
        (ug_postU p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B ((v, g3), d1) st1)
        (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0' a1' a2 a3 a4 a5 a6 a7
                 (GzReadP.wz v) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (AddrUS.f_gzungetc + pc)) fc1 None m1 (seg_rom DUSImg.psegsUS))).
    { intros v pc a0' a1' ->.
      eapply GzUngetcCaseU.ug_ret_same_U; eassumption. }
    destruct skipped.
    -  
      destruct (Z.eq_dec rv (-1)) as [R1|R1].
      + rewrite (proj2 (Z.eqb_eq _ _) R1).
        apply GzRdOpsNrSU.nr_implMU with (r := (-1, g3)); [reflexivity|].
        apply (GzUngetcWalkU.gzungetc_after_skip_U ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc1 m1 p c rv); [lia | lia | | ].
        * intros _ a1'. exact (RET (-1) 468 (Z_to_bv 64 rv) a1' eq_refl).
        * intros _ E. exfalso. exact (E R1).
      + rewrite (proj2 (Z.eqb_neq _ _) R1).
        destruct (Z.ltb_spec c 0) as [CN|CP].
        * apply GzRdOpsNrSU.nr_implMU with (r := (-1, g3)); [reflexivity|].
          apply (GzUngetcWalkU.gzungetc_after_skip_U ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
                   (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc1 m1 p c rv); [lia | lia | | ].
          -- intros _ a1'. exact (RET (-1) 468 (Z_to_bv 64 rv) a1' eq_refl).
          -- intros E _. exfalso. lia.
        * change (implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (ug_tail_m c g3) d1) st1
                    (ug_postU p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
                    (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) (GzReadP.wz rv) a1 a2
                             a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (AddrUS.f_gzungetc + 156)) fc1 None m1 (seg_rom DUSImg.psegsUS))).
          to_evtP.
          apply (GzUngetcWalkU.gzungetc_after_skip_U ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
                   (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc1 m1 p c rv); [lia | lia | | ].
          -- intros [E|E]; [lia | exact (False_ind _ (R1 E))].
          -- intros _ _. apply evt_done.
             eapply ug_tail_all_U; try eassumption; lia.
    -  
      pose proof (Hns eq_refl) as R0. subst rv.
      rewrite (proj2 (Z.eqb_neq 0 (-1)) ltac:(lia)).
      destruct (Z.ltb_spec c 0) as [CN|CP].
      + apply GzRdOpsNrSU.nr_implMU with (r := (-1, g3)); [reflexivity|].
        apply (GzUngetcWalkU.gzungetc_noskip_U ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc1 m1 p c); [lia | |].
        * intros _. exact (RET (-1) 468 a0 a1 eq_refl).
        * intros E. exfalso. lia.
      + change (implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (ug_tail_m c g3) d1) st1
                  (ug_postU p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
                  (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6
                           a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (AddrUS.f_gzungetc + 172)) fc1 None m1 (seg_rom DUSImg.psegsUS))).
        to_evtP.
        apply (GzUngetcWalkU.gzungetc_noskip_U ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc1 m1 p c); [lia | |].
        * intros E. exfalso. lia.
        * intros _. apply evt_done.
          eapply ug_tail_all_U; try eassumption; lia.
  Qed.

  Lemma ug_invw : forall g, GzUngetcInvP.INV g -> GzReadSkipW.INVW g.
  Proof using. intros g (RH & W & M & _). exact (conj (conj RH M) W). Qed.

   
  Lemma ug_seq_k : forall (A Bt : Type) (m1 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
      (m2 : A -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS Bt) (d : DS) (n1 j1 n2 j2 : Z) (own1 : list N)
      (R1 : A -> list N -> Prop) (own2 : A -> list N) (R2 : A -> Bt -> list N -> Prop) (s : PState)
      (Q : Bt * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    GzRunFacts.gz_runL n1 j1 ZHooksD.G0 m1 own1 R1 ->
    (forall a1 kept, R1 a1 kept -> GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (m2 a1) (own2 a1) (R2 a1)) ->
    (forall a1, GzRunFacts.gz_lfr ZHooksD.G0 (m2 a1)) ->
    implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) s
      (fun r s1 ms1 => implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 (fst r)) (snd r)) s1 Q
                         ms1) ms ->
    implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk))
                            d) s Q ms.
  Proof using.
    intros A Bt m1 m2 d n1 j1 n2 j2 own1 R1 own2 R2 s Q ms SW RL1 RL2 LF H1.
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free DUSImg.psegsUS A Bt ZHooksD.G0 m1 m2 d n1 j1 n2 j2 own1 R1 own2 R2 s
              _ Q ms SW RL1 RL2 LF H1).
    intros a1 d1 s1 ms1 H. exact H.
  Qed.

   
  Lemma ug_seq_kE : forall (A Bt : Type) (m1 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
      (m2 : A -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS Bt) (d : DS) (n1 j1 n2 j2 : Z) (own1 : list N)
      (R1 : A -> list N -> Prop) (own2 : A -> list N) (R2 : A -> Bt -> list N -> Prop) (s : PState)
      (Q : Bt * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    GzRunFacts.gz_runL n1 j1 ZHooksD.G0 m1 own1 R1 ->
    (forall a1 kept, R1 a1 kept -> GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (m2 a1) (own2 a1) (R2 a1)) ->
    (forall a1, GzRunFacts.gz_lfr ZHooksD.G0 (m2 a1)) ->
    implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) s
      (fun r s1 ms1 => (exists gh gh', m1 (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (fst r, gh')) ->
                       implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 (fst r)) (snd r)) s1 Q
                         ms1) ms ->
    implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk))
                            d) s Q ms.
  Proof using.
    intros A Bt m1 m2 d n1 j1 n2 j2 own1 R1 own2 R2 s Q ms SW RL1 RL2 LF H1.
    destruct (RL1 (ZHooksS.gs0 d) SW) as (a1 & g1 & es1 & E1 & L1 & S1 & C1 & _ & _ & _ & _ & _ & SW1 & HR1).
    destruct g1 as [t1 sc1 cf1 sy1 er1 lg1].
    cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log ZHooksS.gs_sys ZHooksS.gs0] in S1, C1, L1, SW1. subst sc1 cf1.
    destruct (RL2 a1 _ HR1 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 []) SW1)
      as (a2 & g2 & es2 & E2 & L2 & S2 & C2 & _).
    destruct g2 as [t2 sc2 cf2 sy2 er2 lg2].
    cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log] in S2, C2, L2. subst sc2 cf2.
    eapply (@ZliftSKitP.zliftS_seq PState bptr raw_malloc raw_free DUSImg.psegsUS A Bt ZHooksD.G0 m1 m2 d a1 t1 sy1 er1
              lg1 a2 t2 sy2 er2 lg2 s _ Q ms E1); [| exact H1 |].
    - intros l. pose proof (LF a1 _ _ _ E2 l) as E. unfold GzRunFacts.gs_app, ZHooksS.gs_with in E.
      cbn [ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log app] in E.
      exact E.
    - intros d1 s1 ms1 HQ. apply HQ. exact (ex_intro _ _ (ex_intro _ _ E1)).
  Qed.

   
  Lemma ug_err_keep : forall g1 alloc,
    gz_skip (gz_error_m g1 ZIface.Z_OK None alloc) = gz_skip g1
    /\ GzBoundS.gz_sum (gz_error_m g1 ZIface.Z_OK None alloc) = GzBoundS.gz_sum g1.
  Proof using. intros g1 alloc. destruct alloc; split; reflexivity. Qed.

   
  #[local] Strategy expand [GzRdSFuel.GZ_RD_SFUEL].
  Lemma ug_sfuel_keep : forall g1 g2 sf, gz_skip g2 = gz_skip g1 ->
    (GzRdSFuel.GZ_RD_SFUEL g1 <= sf)%nat -> (GzRdSFuel.GZ_RD_SFUEL g2 <= sf)%nat.
  Proof using. intros g1 g2 sf E H. unfold GzRdSFuel.GZ_RD_SFUEL in *. rewrite E. exact H. Qed.

   
  Lemma ug_head_pos : forall garb g gh g1 gh', GzUngetcRunS.ug_head g (ZHooksS.hooksS garb) gh = Prog.MRet (g1, gh') ->
    gz_pos g1 = gz_pos g.
  Proof using.
    intros garb g gh g1 gh' H. unfold GzUngetcRunS.ug_head in H.
    destruct ((gz_how g =? LOOK) && (gz_have g =? 0)).
    - apply GzReadCP0.sbind_mret in H as (r & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
      exact (GzReadTurnKeep.look_pos StrError.strerror_m garb g gh r gh1 E1).
    - apply GzReadCP0.sret_mret in H as (-> & _). reflexivity.
  Qed.

   
  Lemma ug_from140_U : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word)
      (fc : bv 32) (lo B q p c : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g2 : gzst)
      (sf f : nat)
      (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_SU
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m -> mem_inv DUSImg.psegsUS m ->
    rw_cells DUSImg.psegsUS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DUSImg.psegsUS m lo (q - 32) ->
    GzHandleSU.gz_ptrU p ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g2 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g2 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g2 (LB ++ LBL1) ->
    GzUngetcInvP.INV g2 -> GzBoundS.gz_lowU g2 -> GzUngetcErrU.ue_file_ok g2 d1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    mem_inv DUSImg.psegsUS m1 ->
    DState.d_alloc_n d1 + 1 < 2 ^ 31 -> - 2^31 <= c < 2^31 -> 0 < gz_size g2 -> SKP tp f sf d1 g2 ->
    implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzUngetcRunS.ug_after_ac sf f c g2) d1) st1
      (ug_postU p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) fc1 None m1 (seg_rom DUSImg.psegsUS)).
  Proof.
    intros m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g2 sf f ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp MI0 FR0 ST0 HPU HIH0 Hrep0 ACC1 Hrep1
      HIH1 HINV HLOW HFOK FR ST MI TKB Hcr Hsz SKF.
    pose proof HINV as (Hrh & _).
    pose proof Hrh as (Hm & _).
    pose proof Hrep1 as Hrep0'. unfold GzReadP.rep, gzrep in Hrep0'.
    destruct Hrep0' as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1
                        & zr2 & _ & Hcl & L1' & L2 & L3 & L4 & _).
    destruct (Z.eq_dec (gz_skip g2) 0) as [K0|K0].
    - unfold GzUngetcRunS.ug_after_ac, GzUngetcRunS.ug_skp. rewrite K0. cbn [Z.eqb negb].
      change (implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzUngetcRunS.ug_tail c (0, g2)) d1)
                st1 (ug_postU p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
                (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) fc1 None m1 (seg_rom DUSImg.psegsUS))).
      to_evtP.
      eapply GzUngetcWalkU.gzungetc_skip_none_U; [exact Hm | exact K0 | exact Hcl | exact L1' | exact L2 | exact L3
        | exact L4 |].
      intros a0'. apply evt_done.
      exact (ug_after_U m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 (0, g2) false ra gp t0 t1 t2 a0' a1 a2
               a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp MI0 FR0 ST0 HPU
               HIH0 Hrep0 ACC1 Hrep1 HIH1 HINV HLOW HFOK FR ST MI TKB Hcr Hsz (or_introl eq_refl) (fun _ => eq_refl)).
    -  
      destruct SKF as (RF2 & EA4 & HFU & HSF & HSUM & TKS).
      pose proof HLOW as (SK0 & PH0).
      assert (BS : GzBoundS.GZ_BND + GzBoundS.GZ_STEP < 2 ^ 64) by (vm_compute; reflexivity).
      assert (SKR : 0 < gz_skip g2 < 2 ^ 64).
      { unfold GzBoundS.gz_sum in HSUM. clear - HSUM SK0 PH0 K0 BS. lia. }
      assert (SK1 : 0 < gz_skip g2) by (clear - SKR; lia).
      assert (TKS1 : DState.d_alloc_n d1 + GzReadSUW.GZSKIP_TICKS_WU < 2 ^ 31) by (clear - TKS; lia).
      pose proof RF2 as RF2'. unfold GzReadPW2.rd_f2s in RF2'. destruct RF2' as (_ & SW1 & _).
      unfold GzUngetcRunS.ug_after_ac.
      eapply (ug_seq_k (Z * gzst) (Z * gzst) (GzUngetcRunS.ug_skp sf f g2) (fun r => GzUngetcRunS.ug_tail c r) d1 6 6
                1 1 (gz_blks g2) _ (fun r => gz_blks (snd r)) (fun _ _ _ => True) st1 _ _ SW1
                (GzUngetcRunS.ug_skp_runL sf f g2 (ug_invw g2 HINV))).
      + intros r kept (HI3 & _). exact (GzUngetcRunS.ug_tail_runL c r HI3).
      + intros r. exact (GzUngetcRunS.ug_tail_lfr c r).
      + unfold GzUngetcRunS.ug_skp. rewrite (proj2 (Z.eqb_neq _ _) K0). cbn [negb].
        to_evtP.
        eapply GzUngetcWalkU.gzungetc_skip_take_U; [exact Hm | exact SKR | exact Hcl | exact L1' | exact L2 | exact L3
          | exact L4 |].
        intros a0'. apply evt_done.
        eapply SKIPACC; try eassumption.
        intros r d2 st2 m2 LBL2 a1' a2' a3' a4' a5' a6' a7' t0' t1' t2' t3' t4' t5' t6' F' fc' ACC2 Hrep2 HIH2 HINV2
          HLOW2 RF3 HRC TK3 HSZ3 FR2 ST2 MI2.
        apply evt_done.
        assert (HS3 : 0 < gz_size (snd r)) by exact (HSZ3 Hsz).
        assert (TK4 : DState.d_alloc_n d2 + 1 < 2 ^ 31) by (clear - TK3 TKS; lia).
        assert (HFOK3 : GzUngetcErrU.ue_file_ok (snd r) d2).
        { unfold GzReadPW2.rd_f2s in RF3. destruct RF3 as (R1 & R2 & _). exact (conj R1 R2). }
        assert (NS : true = false -> fst r = 0) by discriminate.
        exact (ug_after_U m_pre m m2 st d LB LBL tp fc lo B q p c g st2 d2 LBL2 fc' r true
                 (Z_to_bv 64 (AddrUS.f_gzungetc + 156)) gp t0' t1' t2' a1' a1' a2' a3' a4' a5' a6' a7' s3 s4 s5 s6 s7 s8
                 s9 s10 s11 t3' t4' t5' t6' ra0 sv0 sv1 sv2 F' Q64 PRE MUp WMp MI0 FR0 ST0 HPU HIH0 Hrep0 ACC2 Hrep2
                 HIH2 HINV2 HLOW2 HFOK3 FR2 ST2 MI2 TK4 Hcr HS3 HRC NS).
  Qed.

   
  Lemma ug_acc_start_U : forall (m_pre m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra tp : word)
      (fc : bv 32) (lo B q p : Z) (g : gzst),
    0 <= q < 2^64 ->
    @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_SU
      GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m -> mem_inv DUSImg.psegsUS m ->
    stk DUSImg.psegsUS m lo (q - 32) ->
    ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st d m LBL fc g.
  Proof using HD32 GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
    GZ_PRELRO_FRAME TLSB0 BMAP_IN.
    intros m_pre m st d LB LBL ra tp fc lo B q p g Q64 PRE MU WM MI ST.
    clear HDE HDSK HDLK GZERROR_STACK_NN GZSKIP_DEPTH_NN GZLOOK_DEPTH_NN.
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof PRE as PRE0.
    destruct PRE0 as ((_ & HLREL & _ & _ & _ & (_ & HSTK & HLOD & HMI & _ & _) & _ & _ & HATOP & _)
                      & (_ & HSP16 & HRA & _ & _ & _ & _ & _ & _ & _ & _ & _)).
    rewrite USP in HSTK, HLOD, HSP16.
    pose proof (@ATOP_lo rc) as HA0.
    assert (USPK : bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32) by (rewrite unsigned_lit by lia; reflexivity).
    assert (S16 : (q - 32) mod 16 = 0).
    { rewrite <- (Z.mod_add (q - 32) 2 16) by lia. replace (q - 32 + 2 * 16) with q by lia. exact HSP16. }
    assert (TW : 0 <= GzRdOpsP.GZUNGETC_TICKS_W) by (vm_compute; discriminate).
    assert (MU' : Frame.munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m_pre m)
      by (rewrite USP; exact MU).
    assert (CPK : @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S 0 0 m st
                    d LB LBL ra (Z_to_bv 64 (q - 32)) tp fc lo B).
    { pose proof (@GzWalkKitP.gzk_cpre_lower rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS
                    prelro0S GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZUNGETC_DEPTH_SU
                    GzRdOpsP.GZUNGETC_TICKS_W 32 0 0 m_pre m st d LB LBL ra ra (Z_to_bv 64 q) tp fc lo B
                    ltac:(lia) ltac:(lia) ltac:(lia) TW PRE (fun x H => GzErrorNullU.munch1w m_pre m _ _ x MU' H)
                    (GzErrorNullU.magree1 _ _ _ _ MU' WM) WM MI) as CL.
      rewrite USP in CL. exact (CL ST S16 HRA). }
    eapply GzLoopAccP.acc_init; [exact BMAP_IN | | exact HLREL].
    exact (GzDpostSeqP.gz_call_post_frame DUSImg.psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
             0 0 m st d LB LBL ra (Z_to_bv 64 (q - 32)) tp fc lo B (q - 32) m _ CPK
             ltac:(rewrite USPK; lia) (Frame.munch_refl _ _) (Frame.wmono_refl _ _) MI
             ltac:(rewrite USPK; exact ST)).
  Qed.

   
  Local Notation RUN m_pre m st d LB LBL tp fc lo B q p g st1 d1 m1 LBL1 fc1 g1 ra0 sv0 sv1 sv2 :=
    (0 <= q < 2^64 /\
     @GzCallP.gz_call_pre rc DUSImg.psegsUS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_SU
       GzRdOpsP.GZUNGETC_TICKS_W m_pre st d LB LBL ra0 (Z_to_bv 64 q) tp fc lo B /\
     Frame.munch [(q - 32, q)] m_pre m /\ Frame.wmono DUSImg.psegsUS m_pre m /\ mem_inv DUSImg.psegsUS m /\
     rw_cells DUSImg.psegsUS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] /\ stk DUSImg.psegsUS m lo (q - 32) /\
     GzHandleSU.gz_ptrU p /\
     gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) /\
     GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g /\
     ACC (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 /\
     GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 /\
     gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) /\
     GzUngetcInvP.INV g1 /\ GzBoundS.gz_lowU g1 /\ GzUngetcErrU.ue_file_ok g1 d1 /\
     rw_cells DUSImg.psegsUS m1 (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] /\ stk DUSImg.psegsUS m1 lo (q - 32) /\
     mem_inv DUSImg.psegsUS m1 /\ DState.d_alloc_n d1 + 1 < 2 ^ 31).

   
  Lemma ug_from116_U : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word)
      (fc : bv 32) (lo B q p c : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (sf f : nat)
      (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    RUN m_pre m st d LB LBL tp fc lo B q p g st1 d1 m1 LBL1 fc1 g1 ra0 sv0 sv1 sv2 ->
    - 2^31 <= c < 2^31 -> 0 < gz_size g1 -> SKP tp f sf d1 g1 ->
    implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                            (fun hk => ZIface.sbind (GzUngetcRunS.ug_ac g1 hk)
                                         (fun g2 => GzUngetcRunS.ug_after_ac sf f c g2 hk)) d1) st1
      (ug_postU p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrUS.f_gzungetc + 116)) fc1 None m1 (seg_rom DUSImg.psegsUS)).
  Proof.
    intros m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 sf f ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F
      (Q64 & PRE & MUp & WMp & MI0 & FR0 & ST0 & HPU & HIH0 & Hrep0 & ACC1 & Hrep1 & HIH1 & HINV & HLOW & HFOK & FR & ST
       & MI & TKB) Hcr Hsz SKF.
    pose proof HINV as (Hrh & _).
    pose proof Hrh as (Hm & _).
    pose proof Hrep1 as Hrep0'. unfold GzReadP.rep, gzrep in Hrep0'.
    destruct Hrep0' as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1
                        & zr2 & _ & Hcl & L1' & L2 & L3 & L4 & _).
    destruct (Z.eq_dec (gz_again g1) 0) as [A0|A0].
    - unfold GzUngetcRunS.ug_ac. rewrite A0. cbn [Z.eqb negb].
      change (implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzUngetcRunS.ug_after_ac sf f c g1)
                d1) st1 (ug_postU p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
                (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 116)) fc1 None m1 (seg_rom DUSImg.psegsUS))).
      to_evtP.
      eapply GzUngetcWalkU.gzungetc_again0_U; [exact Hm | exact A0 | exact Hcl | exact L1' | exact L2 | exact L3
        | exact L4 |].
      intros a0'. apply evt_done.
      exact (ug_from140_U m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 sf f ra gp t0 t1 t2 a0' a1 a2 a3
               a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F Q64 PRE MUp WMp MI0 FR0 ST0 HPU HIH0
               Hrep0 ACC1 Hrep1 HIH1 HINV HLOW HFOK FR ST MI TKB Hcr Hsz SKF).
    - pose proof HFOK as HFOK'. unfold GzUngetcErrU.ue_file_ok in HFOK'. destruct HFOK' as (_ & SW1).
      eapply (ug_seq_k gzst (Z * gzst) (GzUngetcRunS.ug_ac g1) (fun g2 => GzUngetcRunS.ug_after_ac sf f c g2) d1 1 1 7 7
                (gz_blks g1) _ (fun g2 => gz_blks g2) (fun _ _ _ => True) st1 _ _ SW1
                (GzUngetcRunS.ug_ac_runL g1 (ug_invw g1 HINV))).
      + intros g2 kept (_ & HI2). exact (GzUngetcRunS.ug_after_ac_runL sf f c g2 HI2).
      + intros g2. exact (GzUngetcRunS.ug_after_ac_lfr sf f c g2).
      + unfold GzUngetcRunS.ug_ac. rewrite (proj2 (Z.eqb_neq _ _) A0). cbn [negb].
        eapply (GzUngetcErrU.ungetc_again_err_accU2' SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out
                  RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZERROR_STACK_S GZUNGETC_DEPTH_SU
                  GzRdOpsP.GZUNGETC_TICKS_W GZERROR_STACK_NN ERRD GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME
                  GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RPRES_STK GZ_RPRES_CLIENT
                  GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_TLS_CLIENT GZ_RHEAP_TLS0 TLSB0 GZ_RCLIENT_ABOVE
                  BMAP_IN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP LOOKUP); try eassumption.
        intros g2 d2 st2 m2 LBL2 a0' a1' a2' a3' a4' a5' a6' a7' t0' t1' t2' t3' t4' t5' t6' F' fc' ACC2 Hrep2 HIH2
          HINV2 HLOW2 HFOK2 (alloc & Eg2) HAN HEN FR2 ST2 MI2.
        assert (SZ2 : gz_size g2 = gz_size g1) by (rewrite Eg2; destruct alloc; reflexivity).
        assert (TK2 : DState.d_alloc_n d2 + 1 < 2 ^ 31) by (rewrite HAN; exact TKB).
        assert (HS2 : 0 < gz_size g2) by (rewrite SZ2; exact Hsz).
        assert (SKP2 : SKP tp f sf d2 g2).
        { destruct SKF as (RF1 & EA4 & HFU & HSF & HSUM & TKS).
          destruct (ug_err_keep g1 alloc) as (EK & ES). rewrite <- Eg2 in EK, ES.
          unfold GzReadPW2.rd_f2s in RF1. destruct RF1 as (_ & _ & ER1).
          pose proof HFOK2 as HFOK2'. unfold GzUngetcErrU.ue_file_ok in HFOK2'. destruct HFOK2' as (F1 & F2).
          split; [unfold GzReadPW2.rd_f2s; split; [exact F1 | split; [exact F2 | rewrite HEN; exact ER1]] |].
          split; [exact EA4 |]. split; [exact HFU |].
          split; [exact (ug_sfuel_keep g1 g2 sf EK HSF) |].
          split; [rewrite ES; exact HSUM |].
          rewrite HAN. exact TKS. }
        apply evt_done.
        exact (ug_from140_U m_pre m m2 st d LB LBL tp fc lo B q p c g st2 d2 LBL2 fc' g2 sf f
                 (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) gp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s3 s4 s5 s6 s7 s8
                 s9 s10 s11 t3' t4' t5' t6' ra0 sv0 sv1 sv2 F' Q64 PRE MUp WMp MI0 FR0 ST0 HPU HIH0 Hrep0 ACC2 Hrep2
                 HIH2 HINV2 HLOW2 HFOK2 FR2 ST2 MI2 TK2 Hcr HS2 SKP2).
  Qed.

  

  Lemma ug_from84_U : forall (m_pre m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (tp : word)
      (fc : bv 32) (lo B q p c : Z) (g : gzst) (st1 : PState) (d1 : DS) (LBL1 : list block) (fc1 : bv 32) (g1 : gzst)
      (sf f : nat)
      (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 : word)
      (F : bvmap 5 word),
    RUN m_pre m st d LB LBL tp fc lo B q p g st1 d1 m1 LBL1 fc1 g1 ra0 sv0 sv1 sv2 ->
    - 2^31 <= c < 2^31 -> (gz_size g1 = 0 -> GzReadM.gz_serious g1 = true) -> SKP tp f sf d1 g1 ->
    implM DUSImg.psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzUngetcRunS.ug_rest sf f c g1) d1) st1
      (ug_postU p g d LB LBL m_pre ra0 (Z_to_bv 64 q) gp tp sv0 sv1 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrUS.f_gzungetc + 84)) fc1 None m1 (seg_rom DUSImg.psegsUS)).
  Proof.
    intros m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 sf f ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3
      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F HR Hcr HS0 SKF.
    pose proof HR as (Q64 & PRE & MUp & WMp & MI0 & FR0 & ST0 & HPU & HIH0 & Hrep0 & ACC1 & Hrep1 & HIH1 & HINV & HLOW
                      & HFOK & FR & ST & MI & TKB).
    pose proof HINV as (Hrh & _ & _ & _ & _ & Hsz0 & Hrg).
    pose proof Hrh as Hrh0.
    destruct Hrh0 as (Hm & _ & _ & _ & _ & _ & _ & _ & Hag01 & _).
    pose proof (GzUngetcCaseU.ug_size_bound g1 Hrh) as SZB.
    pose proof Hrg as Hrg0.
    destruct Hrg0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rer & _).
    unfold gz_s32 in Rer.
    pose proof Hrep1 as Hrep0'. unfold GzReadP.rep, gzrep in Hrep0'.
    destruct Hrep0' as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1
                        & zr2 & _ & Hcl & L1' & L2 & L3 & L4 & _).
    unfold GzUngetcRunS.ug_rest.
    destruct (GzReadM.gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0)) eqn:EA.
    - apply andb_prop in EA as [EA Ez]. apply andb_prop in EA as [Es Eg].
      apply Z.eqb_eq in Eg. apply Z.eqb_eq in Ez.
      destruct (GzUngetcCaseU.ug_serious_ne g1 Es) as [N0 N5].
      apply GzRdOpsNrSU.nr_implMU with (r := (-1, g1)); [reflexivity|].
      eapply GzUngetcWalkU.gzungetc_early_U; [exact Hm | exact Rer | exact N0 | exact N5 | exact Eg | exact Ez
        | exact Hcl | exact L1' | exact L2 | exact L3 | exact L4 |].
      intros a0' a1'.
      eapply GzUngetcCaseU.ug_ret_same_U; eassumption.
    - assert (Hsz : 0 < gz_size g1).
      { pose proof (GzUngetcInvP.inv_facts g1 HINV) as (_ & _ & _ & BF & _).
        destruct BF as [(Z0 & _) | (P0 & _)]; [|exact P0].
        pose proof (HS0 Z0) as Es. destruct (Hsz0 Z0) as [_ Ag].
        rewrite Es, Ag, Z0 in EA. discriminate EA. }
      to_evtP.
      eapply GzUngetcWalkU.gzungetc_errpass_U; [exact Hm | exact Rer | exact Hag01 | clear - SZB Hsz; lia | exact EA
        | exact Hcl | exact L1' | exact L2 | exact L3 | exact L4 |].
      intros a0' a1'. apply evt_done.
      exact (ug_from116_U m_pre m m1 st d LB LBL tp fc lo B q p c g st1 d1 LBL1 fc1 g1 sf f ra gp t0 t1 t2 a0' a1' a2 a3
               a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra0 sv0 sv1 sv2 F HR Hcr Hsz SKF).
  Qed.

   
  Theorem gzungetc_W2_U :
    @GzRdOpsSU.gzungetc_stmtW2_U rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep
      gz_infrep GZUNGETC_DEPTH_SU.
  Proof.
    intros p g c f sf Hc Hf Hsf.
    unfold GzRdOpsP.rdo_contractKD, GzRdOpsP.rdo_contractXD.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep Hin Hh Hdp Hxp _.
    destruct Hargs as (Ea0 & Ea1).
    destruct Hh as (HPU & Hrh & Hrdw & Hmsg & Hrbuf & Hcopy & Hea & Hsz0h & Hbnd).
    pose proof Hrh as Hrh0. destruct Hrh0 as (Hm & _).
    apply (GzErrorNullU.zliftS_run_eq _
             (fun hk => ZIface.sbind (GzUngetcRunS.ug_head g hk) (fun g1 => GzUngetcRunS.ug_rest sf f c g1 hk))).
    { rewrite GzUngetcRunS.ug_model_eq by exact Hm. reflexivity. }
    subst a0.
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hcl & L1 & L2 & L3 & L4 & Hrg & _).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (q := bv_unsigned sp) in *.
    assert (Esp : sp = Z_to_bv 64 q) by (subst q; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Esp in Hpre |- *.
    assert (Q64 : 0 <= q < 2^64) by (clear - SPR; cbn in SPR; lia).
    clearbody q. clear Esp.
    assert (USP : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof Hpre as PRE0.
    destruct PRE0 as ((HR & _ & _ & _ & _ & (_ & HSTK & HLOD & HMI & _ & _) & _ & _ & HATOP & _) & XPRE).
    rewrite USP in HSTK, HLOD.
    pose proof (@ATOP_lo rc) as HA0.
    pose proof Hs as (kS & LkS & AkS & SkS).
    pose proof Hin as (HNDb & HINb & HIDb).
    destruct (HINb (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (kS' & LkS' & IkS).
    rewrite LkS in LkS'. injection LkS' as <-.
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m kS HR IkS) as (BS0 & BS1 & BS2).
    assert (HINV : GzUngetcInvP.INV g)
      by exact (conj Hrh (conj Hrdw (conj Hmsg (conj Hcopy (conj Hea (conj Hsz0h Hrg)))))).
    assert (HFOK : GzUngetcErrU.ue_file_ok g d) by exact (conj (proj1 Hdp) (proj1 (proj2 Hdp))).
    destruct XPRE as (_ & _ & _ & _ & _ & _ & _ & _ & HAN0 & HAT & _).
    assert (TKB : DState.d_alloc_n d + 1 < 2 ^ 31).
    { assert (T1 : 1 <= GzRdOpsP.GZUNGETC_TICKS_W) by (vm_compute; discriminate). clear - HAT T1. lia. }
    pose proof (proj1 Hbnd) as HLOW.
    pose proof Hrh as Hrh1. destruct Hrh1 as (_ & Hhow & _).
    assert (HHR : - 2^31 <= gz_how g < 2^31)
      by (destruct Hhow as [H|[H|H]]; rewrite H; unfold LOOK, COPY, GZIP; lia).
    pose proof (GzUngetcCaseU.ug_have_bound g Hrh) as HHB.
    assert (PL : p + 248 <= lo) by (clear - AkS SkS BS2 HATOP; lia).
    assert (LQ : lo <= q - 32) by (clear - HLOD HD32; lia).
    assert (EA0 : errno_addr tp mod 4 = 0) by exact Hxp.
    assert (RF0 : GzReadPW2.rd_f2s g d) by exact Hdp.
    pose proof Hdp as Hdp'. unfold GzRdOpsP.rd_file_ok in Hdp'. destruct Hdp' as (_ & SW0 & _).
    assert (STP : 131072 <= GzBoundS.GZ_STEP) by (vm_compute; discriminate).
    assert (SKP0 : SKP tp f sf d g).
    { split; [exact RF0 |]. split; [exact EA0 |]. split; [exact Hf |]. split; [exact Hsf |].
      split; [pose proof (proj2 Hbnd) as SB0; clear - SB0 STP; lia |].
      assert (T : GzReadSUW.GZSKIP_TICKS_WU + 1 <= GzRdOpsP.GZUNGETC_TICKS_W) by (vm_compute; discriminate).
      clear - HAT T. lia. }
    destruct ((gz_how g =? LOOK) && (gz_have g =? 0)) eqn:EL.
    -  
      pose proof EL as EL0. apply andb_prop in EL0 as [EL1 EL2]. apply Z.eqb_eq in EL1. apply Z.eqb_eq in EL2.
      eapply (ug_seq_kE gzst (Z * gzst) (GzUngetcRunS.ug_head g) (fun g1 => GzUngetcRunS.ug_rest sf f c g1) d 4 4 8 8
                (gz_blks g) _ (fun g1 => gz_blks g1) (fun _ _ _ => True) st _ _ SW0
                (GzUngetcRunS.ug_head_runL g (ug_invw g HINV))).
      + intros g1 kept (_ & HI1). exact (GzUngetcRunS.ug_rest_runL sf f c g1 HI1).
      + intros g1. exact (GzUngetcRunS.ug_rest_lfr sf f c g1).
      + apply (GzErrorNullU.zliftS_run_eq _
                 (fun hk => ZIface.sbind (GzReadFuel.rd_look StrError.strerror_m hk g) (fun r => ZIface.sret (snd r)))).
        { unfold GzUngetcRunS.ug_head. rewrite EL. reflexivity. }
        eapply (ug_seq_k (Z * gzst) gzst (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g)
                  (fun r _ => ZIface.sret (snd r)) d 4 4 0 0 (gz_blks g) (GzReadRun.rrelW g) (fun _ => gz_blks g)
                  (fun _ _ _ => True) st _ _ SW0 (GzReadRunPd.gz_look_runW g (conj (conj Hrh EL2) Hmsg) Hrdw)).
        * intros r kept _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
        * intros r. apply GzRunFacts.gz_lfr_ret.
        * to_evtP.
          apply (GzUngetcWalkU.gzungetc_prefix_U ra gp tp t0 t1 t2 s0 s1 (GzReadP.wz c) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                   s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
                   zr2 _ Ea1 HPU Hm Hcl L1 L2 L3 L4 HSTK LQ Q64 PL HMI).
          intros m1 a0' a1' MU WM MI1 ST1 FR1 Hc1.
          eapply GzUngetcWalkU.gzungetc_look_take_U; [exact Hm | exact EL1 | exact EL2 | exact Hc1 | exact L1 | exact L2
            | exact L3 | exact L4 |].
          intros a0z. apply evt_done.
          pose proof (ug_acc_start_U m m1 st d LB LBL ra tp fc lo B q p g Q64 Hpre MU WM MI1 ST1) as ACC1.
          pose proof (GzUngetcCaseU.ug_rep_frame RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH m m1 st (LB ++ LBL) _ lo
                        q p g Hrep Hin HR HATOP LQ MU WM) as Hrep1.
          assert (HSUM0 : GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP)
            by exact (proj1 (proj2 (proj2 (proj2 (proj2 SKP0))))).
          assert (TKL : DState.d_alloc_n d + GzReadP.GZLOOK_TICKS_S < 2 ^ 31).
          { assert (T : GzReadP.GZLOOK_TICKS_S <= GzRdOpsP.GZUNGETC_TICKS_W) by (vm_compute; discriminate).
            clear - HAT T. lia. }
          eapply LOOKACC; try eassumption.
          intros r d2 st2 m2 LBL2 a1z a2z a3z a4z a5z a6z a7z t0z t1z t2z t3z t4z t5z t6z F' fc' ACC2 Hrep2 HIH2 HINV2
            HLOW2 RF2 TK2 HSZ2 FR2 ST2 MI2.
          apply evt_done.
          apply GzRdOpsNrSU.nr_implMU with (r := snd r); [reflexivity|].
          apply evt_done.
          intros (gh & gh' & EH). cbn [fst snd] in EH.
          pose proof (GzUngetcRunS.ug_head_skip ZHooksD.G0 g gh (snd r) gh' EH) as EK.
          pose proof (ug_head_pos ZHooksD.G0 g gh (snd r) gh' EH) as EP.
          pose proof HINV2 as (Hrh2 & _).
          pose proof (GzUngetcCaseU.ug_have_bound (snd r) Hrh2) as HB2.
          assert (SKP2 : SKP tp f sf d2 (snd r)).
          { split; [exact RF2 |]. split; [exact EA0 |]. split; [exact Hf |].
            split; [exact (ug_sfuel_keep g (snd r) sf EK Hsf) |].
            split.
            - pose proof (proj2 Hbnd) as SB0. unfold GzBoundS.gz_sum in SB0 |- *. rewrite EP, EK. rewrite EL2 in SB0.
              clear - SB0 HB2 STP. lia.
            - assert (T : GzReadP.GZLOOK_TICKS_S + GzReadSUW.GZSKIP_TICKS_WU + 1 <= GzRdOpsP.GZUNGETC_TICKS_W)
                by (vm_compute; discriminate).
              clear - TK2 HAT T. lia. }
          assert (TK3 : DState.d_alloc_n d2 + 1 < 2 ^ 31).
          { assert (T0 : 0 <= GzReadSUW.GZSKIP_TICKS_WU) by (vm_compute; discriminate).
            destruct SKP2 as (_ & _ & _ & _ & _ & T3). clear - T3 T0. lia. }
          assert (HFOK2 : GzUngetcErrU.ue_file_ok (snd r) d2).
          { pose proof RF2 as RF2'. unfold GzReadPW2.rd_f2s in RF2'. destruct RF2' as (R1 & R2 & _).
            exact (conj R1 R2). }
          exact (ug_from84_U m m1 m2 st d LB LBL tp fc lo B q p c g st2 d2 LBL2 fc' (snd r) sf f
                   (Z_to_bv 64 (AddrUS.f_gzungetc + 84)) gp t0z t1z t2z (GzReadP.wz (fst r)) a1z a2z a3z a4z a5z a6z a7z
                   s3 s4 s5 s6 s7 s8 s9 s10 s11 t3z t4z t5z t6z ra s0 s1 s2 F'
                   (conj Q64 (conj Hpre (conj MU (conj WM (conj MI1 (conj FR1 (conj ST1 (conj HPU (conj Hin (conj Hrep
                    (conj ACC2 (conj Hrep2 (conj HIH2 (conj HINV2 (conj HLOW2 (conj HFOK2 (conj FR2 (conj ST2 (conj MI2
                     TK3)))))))))))))))))))
                   Hc HSZ2 SKP2).
    - apply (GzErrorNullU.zliftS_run_eq _ (GzUngetcRunS.ug_rest sf f c g)).
      { unfold GzUngetcRunS.ug_head. rewrite EL. reflexivity. }
      to_evtP.
      apply (GzUngetcWalkU.gzungetc_prefix_U ra gp tp t0 t1 t2 s0 s1 (GzReadP.wz c) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _
               Ea1 HPU Hm Hcl L1 L2 L3 L4 HSTK LQ Q64 PL HMI).
      intros m1 a0' a1' MU WM MI1 ST1 FR1 Hc1.
      assert (HOR : gz_how g <> LOOK \/ gz_have g <> 0).
      { apply andb_false_iff in EL as [E|E]; apply Z.eqb_neq in E; [left|right]; exact E. }
      eapply GzUngetcWalkU.gzungetc_look_skip_U; [exact Hm | exact HHR | clear - HHB; lia | exact HOR | exact Hc1
        | exact L1 | exact L2 | exact L3 | exact L4 |].
      intros a0z. apply evt_done.
      pose proof (ug_acc_start_U m m1 st d LB LBL ra tp fc lo B q p g Q64 Hpre MU WM MI1 ST1) as ACC1.
      pose proof (GzUngetcCaseU.ug_rep_frame RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH m m1 st (LB ++ LBL) _ lo q p
                    g Hrep Hin HR HATOP LQ MU WM) as Hrep1.
      assert (HS0 : gz_size g = 0 -> GzReadM.gz_serious g = true).
      { intros Z0. exfalso. destruct (Hsz0h Z0) as [HL _].
        pose proof (GzUngetcInvP.inv_facts g HINV) as (HH0 & HNX & _).
        destruct HOR as [HO|HO]; [exact (HO HL)|].
        assert (HP : 0 < gz_have g) by (clear - HH0 HO; lia).
        destruct (HNX HP) as (NX0 & NXH). rewrite Z0 in NXH. clear - NX0 NXH HP. lia. }
      exact (ug_from84_U m m1 m1 st d LB LBL tp fc lo B q p c g st d LBL fc g sf f ra gp t0 t1 t2 a0z a1' a2 a3 a4 a5
               a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra s0 s1 s2 F
               (conj Q64 (conj Hpre (conj MU (conj WM (conj MI1 (conj FR1 (conj ST1 (conj HPU (conj Hin (conj Hrep
                (conj ACC1 (conj Hrep1 (conj Hin (conj HINV (conj HLOW (conj HFOK (conj FR1 (conj ST1 (conj MI1
                 TKB)))))))))))))))))))
               Hc HS0 SKP0).
  Qed.
End WU.
