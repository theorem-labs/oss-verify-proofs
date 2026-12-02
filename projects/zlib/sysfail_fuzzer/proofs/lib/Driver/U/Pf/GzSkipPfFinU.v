(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Exec Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require Import RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Port Require Import RehostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzBoundS GzRunFacts GzReadSkipNx GzRdSFuel GzEAKeepLoad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzLoopAccP GzDpostSeqP GzBmapLawsP
  GzRclientLaws GzGrantLaws GzReadRunW2Pf GzOpenS GzRheapRoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzReadSUW GzRocDSU GzWriteDSU GzOpenSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzSkipInvU GzSkipHaveU GzSkipStepU GzSkipLoopIndU GzSkipTopU GzSkipEofU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz := (Z_to_bv 64).

Section GzSkipFin.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variable GZFETCH_DEPTH_SU : Z.
  Hypothesis HDF : 0 <= GZFETCH_DEPTH_SU.
   
  Hypothesis FETCH : @GzReadSUW.gz_fetch_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       rclientS bmapS gz_defrep gz_infrep GZFETCH_DEPTH_SU.
   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsUS RHEAP.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsUS RHEAP rauxv_okS.
  Hypothesis GZ_PRELRO_HSTORE : GzCallP.GZ_PRELRO_HSTORE psegsUS RHEAP prelro0S.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_X : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_POS : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis GZ_RHEAP_DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_NONCLIENT : GzRclientLaws.GZ_RPRES_NONCLIENT rpresS rclientS.
  Hypothesis GZ_RCLIENT_HEAP : GzRclientLaws.GZ_RCLIENT_HEAP RHEAP rclientS.
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis UNKEPT : GzGrantLaws.GZ_GRANT_UNKEPT RHEAP lbl_relS bmapS.
  Hypothesis NAMED : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NOT_RO : GzRheapRoP.GZ_RHEAP_NOT_RO psegsUS RHEAP.
   
  Hypothesis GZERR_D : @GzOpenSU.gz_error_spec_sU_stmtD rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS (fun _ _ => True) RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep
    GzWriteDSU.GZERROR_DEPTH_U.

  #[local] Abbreviation DKS := (Z.max GZFETCH_DEPTH_SU GzWriteDSU.GZERROR_DEPTH_U).
  #[local] Abbreviation TSK := GzReadSUW.GZSKIP_TICKS_WU.

  Theorem gz_skip_walkSUW2 :
    @GzReadSUW.gz_skip_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
      gz_defrep gz_infrep (GzRocDSU.GZSKIP_FRAME_U + Z.max GZFETCH_DEPTH_SU GzWriteDSU.GZERROR_DEPTH_U).
  Proof using HDF FETCH GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW FDH FIH
    GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_PRELRO_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_X GZ_RPRES_CLIENT GZ_TLS_CLIENT
    GZ_RHEAP_POS GZ_RHEAP_DISJ GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_RHEAP_TLS GZ_RPRES_TRANS GZ_RPRES_WEAKEN
    GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BMAP_IN BKEEP NODUP UNKEPT NAMED LOOKUP
    GZ_RHEAP_NOT_RO GZERR_D.
    assert (EOF_ARM : @GzSkipLoopIndU.skl_eof_stmt rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                        bmapS gz_defrep gz_infrep)
      by (eapply GzSkipEofU.gz_skip_eof_armU; eassumption).
    apply (@GzSkipTopU.gz_skip_walkSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
             bmapS gz_defrep gz_infrep GZFETCH_DEPTH_SU HDF GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME
             GZ_SCHED_FRAME GZ_SCHED_BELOW FDH FIH GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_PRELRO_HSTORE GZ_HEAP_APART_XSYS
             GZ_RPRES_X GZ_RPRES_CLIENT GZ_TLS_CLIENT GZ_RHEAP_TLS GZ_RPRES_TRANS GZ_RPRES_WEAKEN BMAP_IN LOOKUP).
    intros LB LBL0 d0 mp p g0 ra sp gp tp s0 s1 lo B f ENTRY.
    unfold GzSkipTopU.skl_entry in ENTRY.
    destruct ENTRY as (IDS0 & G0OLD & LOSP & DKF & DKE & DF0 & ALLOC0 & FUEL & PPTR & RAE & TPE & FRX).
    pose proof PPTR as (_ & P8).
    assert (DK0 : 0 <= DKS) by (clear - DF0; lia).
    assert (D0A : DState.d_alloc_n d0 + 6 < 2 ^ 31)
      by (clear - ALLOC0; unfold GzReadSUW.GZSKIP_TICKS_WU in ALLOC0; lia).
    assert (SKT : 6 + GzReadPW2.GZFETCH_TICKS_W <= TSK /\ 6 + GzOpenS.GZERROR_TICKS <= TSK).
    { split; [exact GzReadSUW.GZSKIP_TICKS_WU_ok|].
      unfold GzOpenS.GZERROR_TICKS, GzReadSUW.GZSKIP_TICKS_WU. lia. }
    exact (@GzSkipLoopIndU.skl_loop rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
             gz_defrep gz_infrep GZFETCH_DEPTH_SU FETCH GZ_RHEAP_BELOW GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE LOOKUP
             LB LBL0 d0 mp p g0 ra sp gp tp s0 s1 lo B f DKS TSK
             (@GzSkipHaveU.skl_more rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
                gz_defrep gz_infrep GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
                GZ_SCHED_BELOW FDH FIH GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_X GZ_RPRES_CLIENT
                GZ_TLS_CLIENT GZ_RHEAP_POS GZ_RHEAP_TLS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_PRELRO_RPRES
                LB LBL0 d0 mp p g0 ra sp gp tp s0 s1 lo B f DKS TSK DK0 D0A P8)
             (@GzSkipHaveU.skl_done rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
                gz_defrep gz_infrep GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
                GZ_SCHED_BELOW FDH FIH GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_HEAP_APART_XSYS GZ_RPRES_X GZ_RHEAP_POS
                GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST
                LB LBL0 d0 mp p g0 ra sp gp tp s0 s1 lo B f DKS TSK DK0 D0A P8)
             (@GzSkipStepU.skl_step rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
                gz_defrep gz_infrep GZ_RHEAP_BELOW GZ_RPRES_CLIENT GZ_TLS_CLIENT GZ_PRELRO_RPRES GZ_RHEAP_DISJ
                GZ_RHEAP_TLS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP
                UNKEPT NAMED LOOKUP LB LBL0 d0 mp p g0 sp tp lo B DKS IDS0 G0OLD LOSP)
             EOF_ARM DKF DKE DF0 ALLOC0 SKT FUEL LOSP PPTR RAE TPE FRX).
  Qed.
End GzSkipFin.
