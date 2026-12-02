(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzPut_m GzWriteRun GzWrite_m GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP AddrPS GzPutStmtPS GzDpostSeqP GzOpenS GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzRpresFreshP GzWriteDS GzWriteSc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_gzrep_fields G_put_nr G_putc_model G_putc_froute G_putc_sroute.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_zero_call G_putc_zroute G_putc_eroute.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section PutcC.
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
  Variable GZERROR_STACK_S : Z.
  Hypothesis HERRD : @GzOpenS.gz_error_spec_s_stmtD rc DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis HWR : @GzWriteSc.gz_write_stmtPc rc DPSImg.psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep
    sched_fp rauxv_okS RATPS prelro0S rclientS gz_defrep gz_infrep.
  Hypothesis HZR : @G_zero_call.gz_zero_at rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
    gz_defrep gz_infrep GzWriteS.GZZERO_STACK_S 15.
  Hypothesis NFF : GzCompRunPf.DLOOP_FUEL.
  Hypothesis HWRUN : GzWriteRun.gz_write_run_pb_stmt.
  Hypothesis HLFR : GzWriteRun.gz_write_lfr_stmt.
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
  Hypothesis DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis HPR : GzCallP.GZ_PRELRO_RPRES AddrPS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis HTLS : GzCallP.GZ_TLS_CLIENT AddrPS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis TLSH : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis BIN : GzCallP.BMAP_IN bmapS.
  Hypothesis RPRES_REFL : forall LB sp X m, rpresS LB sp X m m.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME DPSImg.psegsS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME DPSImg.psegsS gz_infrep.
  Hypothesis RRS : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis RCF : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
  Hypothesis FPK : forall (st' : PState) (d0 d' : DS) (LB0 LBL0 LBL' : list block) (m' : mem) (p0 : Z) (gc g' : gzst)
      (X : Z -> Prop),
    RHEAP st' (LB0 ++ LBL') m' ->
    lbl_relS (DState.d_blocks d0) LBL0 -> List.NoDup (map fst (DState.d_blocks d0)) ->
    lbl_relS (DState.d_blocks d') LBL' -> List.NoDup (map fst (DState.d_blocks d')) ->
    (forall k, In k LBL0 -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)) ->
    GzCallP.gz_bkeep d0 d' LBL0 X ->
    GzCallP.gz_ids_ok (DState.d_blocks d0) (DState.d_alloc_n d0) ->
    gz_self g' = gz_self gc ->
    (forall b, In b (gz_blks g') -> In b (gz_blks gc) \/ DState.d_alloc_n d0 <= Z.of_N b) ->
    forall a, GzStateP.gzfp (bmapS (DState.d_blocks d') LBL') p0 g' a ->
      GzStateP.gzfp (bmapS (DState.d_blocks d0) LBL0) p0 gc a \/ X a \/ ~ GzCallP.gz_in_blks (LB0 ++ LBL0) a.

  Theorem gzputc_proof : @GzPutStmtPS.gzputc_stmtPS rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
    prelro0S bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Proof.
    unfold GzPutStmtPS.gzputc_stmtPS.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
      p c g lo B Ha0 P0 Ha1 CR HS63 Hrep Hheap Hw Hr PBI Hpre.
    subst a1.
    

    assert (SPR : 0 <= bv_unsigned sp < 2^64)
      by (pose proof (bv_unsigned_in_range 64 sp) as RG; unfold bv_modulus in RG; cbn [Z.of_nat] in RG; lia).
    assert (SPE : wz (bv_unsigned sp) = sp) by apply Z_to_bv_bv_unsigned.
    remember (bv_unsigned sp) as SP eqn:ESP in SPE, SPR, HS63.
    subst sp.
    clear ESP.
    assert (WS0 : 0 <= GzWriteS.GZWRITE_STACK_S) by (vm_compute; discriminate).
    assert (ZS0 : 0 <= GzWriteS.GZZERO_STACK_S) by (vm_compute; discriminate).
    assert (TE0 : 0 <= GzOpenS.GZERROR_TICKS) by (vm_compute; discriminate).
    assert (TW0 : 0 <= GzWriteDS.GZWRITE_TICKS_D) by (vm_compute; discriminate).
    assert (WDS : GzWriteDS.GZWRITE_DEPTH_P <= GzWriteS.GZWRITE_STACK_S) by (vm_compute; discriminate).
    assert (TZ0 : 0 <= GzWriteS.GZZERO_TICKS_S) by (vm_compute; discriminate).
    destruct (G_gzrep_fields.gzrep_wfields gz_defrep gz_infrep _ _ _ _ Hrep) as (CM & CS & CA & CK & CE & CI & CP & RG).
    unfold gz_ranges, gz_s32, gz_u32 in RG.
    destruct (GzPut_m.gz_guard_w g) eqn:HG.
    - destruct (Z.eq_dec (gz_skip g) 0) as [SK0 | SKN].
      + destruct (Z.eq_dec (gz_size g) 0) as [SZ0 | SZN].
        * eapply G_putc_sroute.gzputc_slow
            with (D := GzPutStmtPS.GZPUTC_STACK_S GZERROR_STACK_S) (TICKS := GzPutStmtPS.GZPUTC_TICKS_S) (SP := SP).
          all: try eassumption.
          all: first [ left; exact SZ0
                     | unfold GzPutStmtPS.GZPUTC_STACK_S; clear - GE0 WS0 ZS0 WDS; lia
                     | unfold GzPutStmtPS.GZPUTC_TICKS_S; clear - TE0 TW0 TZ0; lia
                     | lia ].
        * destruct (Z_lt_ge_dec (G_putc_model.putc_have g) (gz_size g)) as [ROOM | FULL].
          -- eapply G_putc_froute.gzputc_fast
               with (D := GzPutStmtPS.GZPUTC_STACK_S GZERROR_STACK_S) (TICKS := GzPutStmtPS.GZPUTC_TICKS_S) (SP := SP).
             all: try eassumption.
             all: first [ unfold GzPutStmtPS.GZPUTC_STACK_S; clear - GE0 WS0 ZS0 WDS; lia
                        | unfold GzPutStmtPS.GZPUTC_TICKS_S; clear - TE0 TW0 TZ0; lia
                        | lia ].
          -- assert (AVN : gz_avail_in g <> 0).
             { intros AZ. unfold G_putc_model.putc_have, G_putc_model.putc_ni in FULL. rewrite AZ in FULL.
               cbn in FULL. lia. }
             eapply G_putc_sroute.gzputc_slow
               with (D := GzPutStmtPS.GZPUTC_STACK_S GZERROR_STACK_S) (TICKS := GzPutStmtPS.GZPUTC_TICKS_S) (SP := SP).
             all: try eassumption.
             all: first [ right; split; [exact AVN | exact (Z.ge_le _ _ FULL)]
                        | unfold GzPutStmtPS.GZPUTC_STACK_S; clear - GE0 WS0 ZS0 WDS; lia
                        | unfold GzPutStmtPS.GZPUTC_TICKS_S; clear - TE0 TW0 TZ0; lia
                        | lia ].
      + eapply G_putc_zroute.gzputc_zero
          with (D := GzPutStmtPS.GZPUTC_STACK_S GZERROR_STACK_S) (TICKS := GzPutStmtPS.GZPUTC_TICKS_S) (SP := SP).
        all: try eassumption.
        all: first [ unfold GzPutStmtPS.GZPUTC_STACK_S; clear - GE0 WS0 ZS0 WDS; lia
                   | unfold GzPutStmtPS.GZPUTC_TICKS_S; clear - TE0 TW0 TZ0; lia
                   | lia ].
    - destruct (Z.eq_dec (gz_mode g) GZ_WRITE) as [HM | HM].
      + eapply G_putc_eroute.gzputc_err
          with (D := GzPutStmtPS.GZPUTC_STACK_S GZERROR_STACK_S) (TICKS := GzPutStmtPS.GZPUTC_TICKS_S) (SP := SP).
        all: try eassumption.
        all: first [ unfold GzPutStmtPS.GZPUTC_STACK_S; clear - GE0 WS0 ZS0 WDS; lia | lia ].
      + eapply G_put_nr.gzputc_nr_mode
          with (D := GzPutStmtPS.GZPUTC_STACK_S GZERROR_STACK_S) (TICKS := GzPutStmtPS.GZPUTC_TICKS_S).
        all: eassumption.
  Qed.
End PutcC.
