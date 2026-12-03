(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP GzCallP DPSImg GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteDS GzWriteAtSc GzRheapSsp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWordLawS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDpostSeqP GzBmapLawsP GzRpresFreshP GzCstoreP GzRheapApart.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzMsgRoKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzVprintfS GzOpenS GzVacateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_bytes2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzVprintfPhases.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzVprintfPfHead GzVprintfPfPrintf GzVprintfPfTail GzVprintfArgsP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzVprintfPfP.
  Context {rc : runConstT}.

   
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
  Variable GZERROR_STACK_S : Z.
  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

   
  Lemma gzv_phases_okP :
    gzv_head_stmt SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS
      gz_defrep gz_infrep gz_rhinv GZERROR_STACK_S ->
    gzv_printf_stmt SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS
      gz_defrep gz_infrep gz_rhinv GZERROR_STACK_S ->
    gzv_tail_stmt SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS
      gz_defrep gz_infrep gz_rhinv GZERROR_STACK_S ->
    GzVprintfS.gzvprintf_stmtP psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS
      prelro0S rclientS gz_defrep gz_infrep gz_rhinv GZERROR_STACK_S.
  Proof using.
    intros HD PR TL. unfold GzVprintfS.gzvprintf_stmtP.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL p g lo B A VA fmt slots args ps r canary.
    intros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24.
    assert (PRE : gzv_pre SYS_B RHEAP lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS
                    gz_defrep gz_infrep gz_rhinv GZERROR_STACK_S ra sp tp a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots
                    args ps r canary).
    { unfold gzv_pre. repeat (split; [assumption|]). assumption. }
    apply (HD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g lo B A VA fmt slots args ps r canary PRE).
    intros. eapply PR; [exact PRE | eassumption | eassumption | eassumption |].
    intros. eapply TL; [exact PRE | eassumption | eassumption | eassumption | eassumption | eassumption].
  Qed.

   
  Hypothesis RHB : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis SCF : GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis SCB : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis RHH : GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP.
  Hypothesis RXH : GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS.
  Hypothesis PRH : GzCallP.GZ_PRELRO_HSTORE psegsS RHEAP prelro0S.
  Hypothesis APX : GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis RPX : GzCallP.GZ_RPRES_X psegsS rpresS.
  Hypothesis RPC : GzCallP.GZ_RPRES_CLIENT psegsS rpresS rclientS.
  Hypothesis RCA : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis TLC : GzCallP.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis RHT : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis BMI : GzCallP.BMAP_IN bmapS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis RHF : GzCallP.GZ_RHEAP_FRAME psegsS RHEAP.
  Hypothesis RPS : GzCallP.GZ_RPRES_STK psegsS rpresS.
  Hypothesis RXF : GzCallP.GZ_RAUXV_FRAME psegsS rauxv_okS.
  Hypothesis SHF : GzDpostSeqP.GZ_RPRES_SHIFT rpresS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsS gz_infrep.
  Hypothesis RTR : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis RWK : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis RLS : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis RRS : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis RCB : GzCstoreP.GZ_RCLIENT_BLK rclientS.
  Hypothesis BMK : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis RND : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis RDJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis RPO : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis RIM : GzRheapApart.GZ_RHEAP_IMG AddrPS.img_lo AddrPS.img_hi RHEAP.
  Hypothesis PRR : GzCallP.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis RPB : GzCallP.GZ_RPRES_BLK psegsS rpresS.
  Hypothesis NRO : GzMsgRoKitP.RHEAP_NOT_RO psegsS RHEAP.
  Hypothesis RCF : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
  Hypothesis FPK : forall (st' : PState) (d d' : DS) (LB LBL LBL' : list block) (m' : mem) (p : Z) (gc g2 : gzst)
                     (X : Z -> Prop),
    RHEAP st' (LB ++ LBL') m' ->
    lbl_relS (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
    lbl_relS (DState.d_blocks d') LBL' -> List.NoDup (map fst (DState.d_blocks d')) ->
    (forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)) ->
    gz_bkeep d d' LBL X ->
    gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d) ->
    gz_self g2 = gz_self gc ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
    forall a, gzfp (Lof d' LBL') p g2 a -> gzfp (Lof d LBL) p gc a \/ X a \/ ~ gz_in_blks (LB ++ LBL) a.

   
  Hypothesis HVSN : GzVprintfPfPrintf.vsn9_stmt.
  Hypothesis HGERR : @GzOpenS.gz_error_spec_s_stmtD rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis HVAC : @GzVacateS.gz_vacate_stmtP rc psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
                      RATPS prelro0S gz_defrep gz_infrep.
  

  Hypothesis RHI : GZ_RHINV_FRAME psegsS gz_rhinv.
  Hypothesis GZ_RHEAP_SSP0 : GzRheapSsp.GZ_RHEAP_SSP RHEAP.
  Hypothesis HINIT : @GzWriteDS.gz_init_stmtD rc psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
    RATPS prelro0S gz_defrep gz_infrep.
  Hypothesis HZERO : @GzWriteDS.gz_zero_stmtD rc psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
    RATPS prelro0S gz_defrep gz_infrep.
  Hypothesis HCOMP : GzWriteAtSc.zcomp_at5S_c psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS
    prelro0S rclientS gz_defrep gz_infrep GZCOMP_STACK_S GZCOMP_TICKS_S.
  Hypothesis RWD : GzWordLawS.GZ_RHEAP_WORD psegsS RHEAP.
  Hypothesis SWD : GzWordLawS.GZ_STATIC_WORD psegsS RHEAP rclientS.
  Hypothesis TSB : @GzCallP.GZ_TSYS_BELOW rc SYS_B RATPS.

  Theorem gzvprintf_okP : GzVprintfS.gzvprintf_stmtP psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
                            str_out RATPS prelro0S rclientS gz_defrep gz_infrep gz_rhinv GZERROR_STACK_S.
  Proof.
    apply gzv_phases_okP.
    - apply GzVprintfPfHead.gzv_head_ok; assumption.
    - apply GzVprintfPfPrintf.gzv_printf_ok;
        first [ assumption
              | exact (GzVprintfArgsP.gpa_args_okd SYS_B sched_fp rclientS)
              | exact (GzVprintfArgsP.gpa_args_munch SYS_B sched_fp rclientS)
              | exact Printf_bytes2.printf_pieces2_bytes
              | exact Printf_bytes2.printf_pieces2_r_max ].
    - apply GzVprintfPfTail.gzv_tail_ok; assumption.
  Qed.
End GzVprintfPfP.
