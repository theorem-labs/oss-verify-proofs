(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzPut_m GzWriteRun GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP AddrPS GzPutStmtPS GzDpostSeqP GzOpenS GzWriteS GzBmapLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteDS GzWriteSc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_put_ps G_put_psB G_put_psN.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section PutPsC.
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
  Variables (GZERROR_STACK_S STRLEN_STACK_S : Z).
  Hypothesis HERRD : @GzOpenS.gz_error_spec_s_stmtD rc DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis HWR : @GzWriteSc.gz_write_stmtPc rc DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep
    sched_fp rauxv_okS RATPS prelro0S rclientS gz_defrep gz_infrep.
  Hypothesis HWRUN : GzWriteRun.gz_write_run_pb_stmt.
  Hypothesis HLFR : GzWriteRun.gz_write_lfr_stmt.
  Hypothesis STRLEN : strlen_spec_r2.strlen_spec_r2_stmt.
  Hypothesis GE0 : 0 <= GZERROR_STACK_S.
  Hypothesis L1 : GzCallP.GZ_RHEAP_FRAME DPSImg.psegsS RHEAP.
  Hypothesis L2 : GzCallP.GZ_RHEAP_BELOW RHEAP.
  Hypothesis RPS : GzCallP.GZ_RPRES_STK DPSImg.psegsS rpresS.
  Hypothesis L4 : GzCallP.GZ_RAUXV_FRAME DPSImg.psegsS rauxv_okS.
  Hypothesis L5 : GzCallP.GZ_SCHED_FRAME DPSImg.psegsS sched_rep sched_fp.
  Hypothesis L6 : GzCallP.GZ_SCHED_BELOW sched_fp.
  Hypothesis PRF : GzCallP.GZ_PRELRO_FRAME DPSImg.psegsS prelro0S.
  Hypothesis TLSB : @GzDpostSeqP.GZ_TLS_BELOW rc RATPS.
  Hypothesis HST : GzCallP.GZ_RHEAP_HSTORE DPSImg.psegsS RHEAP.
  Hypothesis RPX : GzCallP.GZ_RPRES_X DPSImg.psegsS rpresS.
  Hypothesis AHS : GzCallP.GZ_RAUXV_HSTORE DPSImg.psegsS RHEAP rauxv_okS.
  Hypothesis TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis WEAK : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis HAX : GzCallP.GZ_HEAP_APART_XSYS AddrPS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis RBLK : GzCallP.GZ_RPRES_BLK DPSImg.psegsS rpresS.
  Hypothesis RCLI : GzCallP.GZ_RPRES_CLIENT DPSImg.psegsS rpresS rclientS.
  Hypothesis RCAB : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis RCMONO : GzCallP.GZ_RCLIENT_MONO rclientS.
  Hypothesis RCSPLIT : GzCallP.GZ_RCLIENT_SPLIT rclientS.
  Hypothesis HPR : GzCallP.GZ_PRELRO_RPRES AddrPS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis HTLS : GzCallP.GZ_TLS_CLIENT AddrPS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis TLSH : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis RD8 : forall (s0 : PState) (L0 : list block) (m0 : mem) (b0 : block) (x : Z),
    RHEAP s0 L0 m0 -> In b0 L0 -> blk_addr b0 <= x <= blk_addr b0 + blk_size b0 ->
    exists bs, bytes_at DPSImg.psegsS m0 x bs
               /\ x + Z.of_nat (length bs) = blk_addr b0 + blk_size b0 + (- (blk_addr b0 + blk_size b0)) mod 8.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis BIN : GzCallP.BMAP_IN bmapS.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME DPSImg.psegsS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME DPSImg.psegsS gz_infrep.

  Theorem gzputs_proof : @GzPutStmtPS.gzputs_stmtPS rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS
    prelro0S rclientS bmapS gz_defrep gz_infrep GZERROR_STACK_S STRLEN_STACK_S.
  Proof.
    unfold GzPutStmtPS.gzputs_stmtPS.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
      p s g str lo B Ha0 P0 Ha1 S0 Hrep Hheap Hw Hr PBI HBA HBLK HSTR HAK HS63 HRO Hpre.
    remember (bv_unsigned sp) as SP eqn:ESP.
    assert (SPR : 0 <= SP < 2^64)
      by (rewrite ESP; pose proof (bv_unsigned_in_range 64 sp) as RG; unfold bv_modulus in RG; cbn [Z.of_nat] in RG; lia).
    assert (SPE : sp = wz SP) by (rewrite ESP; symmetry; apply Z_to_bv_bv_unsigned).
    subst sp.
    assert (WS0 : 0 <= GzWriteS.GZWRITE_STACK_S) by (vm_compute; discriminate).
    assert (TE0 : 0 <= GzOpenS.GZERROR_TICKS) by (vm_compute; discriminate).
    assert (TW0 : 0 <= GzWriteDS.GZWRITE_TICKS_D) by (vm_compute; discriminate).
    assert (WDS : GzWriteDS.GZWRITE_DEPTH_P <= GzWriteS.GZWRITE_STACK_S) by (vm_compute; discriminate).
    destruct (GzPut_m.gz_guard_w g) eqn:HG.
    - destruct (Z_lt_dec (GzWrite_m.zlen str) (2^31)) as [LR | LB2].
      + eapply G_put_ps.gzputs_len
          with (D := GzPutStmtPS.GZPUTS_STACK_S GZERROR_STACK_S STRLEN_STACK_S)
               (TICKS := GzPutStmtPS.GZPUTS_TICKS_S) (SP := SP).
        all: try eassumption.
        all: first [ unfold GzPutStmtPS.GZPUTS_STACK_S; clear - GE0 WS0 WDS; lia
                   | unfold GzPutStmtPS.GZPUTS_TICKS_S; clear - TE0 TW0; lia ].
      + eapply G_put_psB.gzputs_lenB
          with (D := GzPutStmtPS.GZPUTS_STACK_S GZERROR_STACK_S STRLEN_STACK_S)
               (TICKS := GzPutStmtPS.GZPUTS_TICKS_S) (SP := SP).
        all: try eassumption.
        all: first [ unfold GzPutStmtPS.GZPUTS_STACK_S; clear - GE0 WS0 WDS; lia
                   | unfold GzPutStmtPS.GZPUTS_TICKS_S; clear - TE0 TW0; lia
                   | clear - LB2; lia ].
    - eapply G_put_psN.gzputs_nr
        with (D := GzPutStmtPS.GZPUTS_STACK_S GZERROR_STACK_S STRLEN_STACK_S)
             (TICKS := GzPutStmtPS.GZPUTS_TICKS_S) (SP := SP).
      all: try eassumption.
      unfold GzPutStmtPS.GZPUTS_STACK_S. clear - GE0 WS0. lia.
  Qed.
End PutPsC.
