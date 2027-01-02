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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDpostSeqP GzBmapLawsP GzRpresFreshP GzCstoreP GzRheapApart GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzMsgRoKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWordLawS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzVprintfSU GzOpenSU GzVacateSU GzWriteDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzWriteSUc GzWriteAtSU GzWriteAtSUc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_bytes2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzVprintfPhasesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzSspLawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzVprintfPfHeadU GzVprintfPfPrintfU GzVprintfPfTailU GzVprintfArgsU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzVprintfPfU.
  Context {rc : runConstT}.

   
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

   
  Lemma gzv_phases_okU :
    gzv_head_stmtU RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS gz_defrep
      gz_infrep gz_rhinv ->
    gzv_printf_stmtU RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS gz_defrep
      gz_infrep gz_rhinv ->
    gzv_tail_stmtU RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS gz_defrep
      gz_infrep gz_rhinv ->
    GzVprintfSU.gzvprintf_stmtU RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS
      gz_defrep gz_infrep gz_rhinv.
  Proof using.
    intros HEAD PRT TAIL. unfold GzVprintfSU.gzvprintf_stmtU.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
      p g lo B A VA fmt slots args ps r canary H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
      H22 H23 H24 H25 H26.
    assert (PRE : gzv_preU RHEAP lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS gz_defrep
                    gz_infrep gz_rhinv ra sp tp a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps r canary).
    { unfold gzv_preU.
      exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
               (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21 (conj H22 (conj H23
               (conj H24 (conj H25 H26))))))))))))))))))))))))). }
    apply (HEAD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d
             LB LBL p g lo B A VA fmt slots args ps r canary PRE).
    intros rax u0 u1 u2 c0 c1 c3 c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 MID ERRA C0.
    apply (PRT ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B A VA fmt slots args ps
             r canary rax u0 u1 u2 c0 c1 c3 c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 PRE MID ERRA C0).
    intros rax' v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 x1 x2 x3 v3 v4 v5 v6 F2 fc2 m2 st2 d2 LBL2 g2 MID2 E0 R0 RS Q.
    exact (TAIL ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B A VA fmt slots args ps
             r canary rax' v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 x1 x2 x3 v3 v4 v5 v6 F2 fc2 m2 st2 d2 LBL2 g2 PRE MID2 E0 R0 RS Q).
  Qed.
End GzVprintfPfU.



Section GzVprintfPfUTop.
  Context {rc : runConstT}.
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
  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

   
  Hypothesis RHB : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis SCF : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis SCB : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis RHH : GzCallP.GZ_RHEAP_HSTORE psegsUS RHEAP.
  Hypothesis RXH : GzCallP.GZ_RAUXV_HSTORE psegsUS RHEAP rauxv_okS.
  Hypothesis PRH : GzCallP.GZ_PRELRO_HSTORE psegsUS RHEAP prelro0S.
  Hypothesis APX : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis RPX : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis RPC : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis RCA : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis TLC : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis RHT : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis BMI : GzCallP.BMAP_IN bmapS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis RHF : GzCallP.GZ_RHEAP_FRAME psegsUS RHEAP.
  Hypothesis RPS : GzCallP.GZ_RPRES_STK psegsUS rpresS.
  Hypothesis RXF : GzCallP.GZ_RAUXV_FRAME psegsUS rauxv_okS.
  Hypothesis SHF : GzDpostSeqP.GZ_RPRES_SHIFT rpresS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis RTR : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis RWK : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis RLS : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis RRS : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis RCB : GzCstoreP.GZ_RCLIENT_BLK rclientS.
  Hypothesis BMK : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis RND : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis RDJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis RPO : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis RIM : GzRheapApart.GZ_RHEAP_IMG AddrUS.img_lo AddrUS.img_hi RHEAP.
  Hypothesis PRR : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis RPB : GzCallP.GZ_RPRES_BLK psegsUS rpresS.
  Hypothesis NRO : GzMsgRoKitP.RHEAP_NOT_RO psegsUS RHEAP.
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

   
  Hypothesis HVSN : GzVprintfPfPrintfU.vsn9_stmtU.
  Hypothesis HGERR : @GzOpenSU.gz_error_spec_sU_stmtD rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep GzWriteDSU.GZERROR_DEPTH_U.
  Hypothesis HVAC : @GzVacateSU.gz_vacate_stmtU rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS
                      prelro0S gz_defrep gz_infrep.
   
  Hypothesis HINIT : @GzWriteSUc.gz_init_stmtU rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       gz_defrep gz_infrep.
  Hypothesis HZERO : @GzWriteAtSU.zzero_at5U rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       gz_defrep gz_infrep GzWriteDSU.GZZERO_DEPTH_U 15.
  Hypothesis HCOMP : @GzWriteAtSUc.zcomp_at5U_c rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       rclientS gz_defrep gz_infrep GzWriteDSU.GZCOMP_DEPTH_U GzWriteDS.GZCOMP_TICKS_D.
  

  Hypothesis RHIF : GzStateP.GZ_RHINV_FRAME psegsUS gz_rhinv.
  Hypothesis SSPU : GzSspLawU.GZ_RHEAP_SSPU RHEAP.
  Hypothesis RWD : GzWordLawS.GZ_RHEAP_WORD psegsUS RHEAP.
  Hypothesis SWD : @GzWordLawS.GZ_STATIC_WORD rc psegsUS RHEAP rclientS.

  Theorem gzvprintf_okU : GzVprintfSU.gzvprintf_stmtU RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS
                            prelro0S rclientS gz_defrep gz_infrep gz_rhinv.
  Proof.
    apply gzv_phases_okU.
    - apply GzVprintfPfHeadU.gzv_head_okU; first [assumption | exact Printf_bytes2.printf_pieces2_bytes].
    - apply GzVprintfPfPrintfU.gzv_printf_okU;
        first [ assumption
              | exact (GzVprintfArgsU.ga_args_okd sched_fp rclientS)
              | exact (GzVprintfArgsU.ga_args_munch sched_fp rclientS)
              | exact Printf_bytes2.printf_pieces2_bytes
              | exact Printf_bytes2.printf_pieces2_r_max ].
    - apply GzVprintfPfTailU.gzv_tail_okU; assumption.
  Qed.
End GzVprintfPfUTop.
