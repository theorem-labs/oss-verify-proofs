(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzPutCallsU.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzPut_m GzWriteRun GzWrite_m GzCompRunPf GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzOpenS GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzRpresFreshP GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzPutSUw GzOpenSU GzWriteSUc GzHandleSU GzWriteDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_gzrep_fieldsU G_put_nrU G_putc_frouteU G_putc_srouteU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_zero_callU G_putc_zrouteU G_putc_erouteU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model.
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
  Hypothesis HERRD : @GzOpenSU.gz_error_spec_sU_stmtD rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis HWR : @GzWriteSUc.gz_write_stmtU rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
    rclientS gz_defrep gz_infrep.
  Hypothesis HZR : @G_zero_callU.gz_zero_at rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
    gz_defrep gz_infrep GzWriteDSU.GZZERO_DEPTH_U 15.
  Hypothesis NFF : GzCompRunPf.DLOOP_FUEL.
  Hypothesis HWRUN : GzWriteRun.gz_write_run_pb_stmt.
  Hypothesis HLFR : GzWriteRun.gz_write_lfr_stmt.
  Hypothesis GE0 : 0 <= GZERROR_STACK_S.
  Hypothesis EDS : GZERROR_STACK_S <= GzWriteDSU.GZERROR_DEPTH_U.
  Hypothesis L1 : GzCallP.GZ_RHEAP_FRAME DUSImg.psegsUS RHEAP.
  Hypothesis L2 : GzCallP.GZ_RHEAP_BELOW RHEAP.
  Hypothesis RPS : GzCallP.GZ_RPRES_STK DUSImg.psegsUS rpresS.
  Hypothesis L4 : GzCallP.GZ_RAUXV_FRAME DUSImg.psegsUS rauxv_okS.
  Hypothesis L5 : GzCallP.GZ_SCHED_FRAME DUSImg.psegsUS sched_rep sched_fp.
  Hypothesis L6 : GzCallP.GZ_SCHED_BELOW sched_fp.
  Hypothesis PRF : GzCallP.GZ_PRELRO_FRAME DUSImg.psegsUS prelro0S.
  Hypothesis TLSB : @GzDpostSeqP.GZ_TLS_BELOW rc RATPS.
  Hypothesis HST : GzCallP.GZ_RHEAP_HSTORE DUSImg.psegsUS RHEAP.
  Hypothesis RPX : GzCallP.GZ_RPRES_X DUSImg.psegsUS rpresS.
  Hypothesis AHS : GzCallP.GZ_RAUXV_HSTORE DUSImg.psegsUS RHEAP rauxv_okS.
  Hypothesis TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis WEAK : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis HAX : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis RBLK : GzCallP.GZ_RPRES_BLK DUSImg.psegsUS rpresS.
  Hypothesis RCLI : GzCallP.GZ_RPRES_CLIENT DUSImg.psegsUS rpresS rclientS.
  Hypothesis RCAB : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis HPR : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis HTLS : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis TLSH : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis BIN : GzCallP.BMAP_IN bmapS.
  Hypothesis RPRES_REFL : forall LB sp X m, rpresS LB sp X m m.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME DUSImg.psegsUS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME DUSImg.psegsUS gz_infrep.
  Hypothesis RRS : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis RCF : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
  Hypothesis RPOS : GzCallP.GZ_RHEAP_POS RHEAP.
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

  Theorem gzputc_proofU : @GzPutCallsU.gzputc_stmtU rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
    prelro0S bmapS gz_defrep gz_infrep.
  Proof.
    unfold GzPutCallsU.gzputc_stmtU.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
      p c g lo B Ha0 P0 PTR Ha1 CR Hrep Hheap Hw Hr HLW PBI Hpre.
    assert (HS63 : bv_unsigned sp < 2^63).
    { destruct Hpre as ((_ & _ & _ & _ & Hsp & _) & _ & _ & _ & _ & HB & _). lia. }
    unfold GzHandleSU.gz_ptrU in PTR. destruct PTR as (_ & P8).
    subst a1.
     
    assert (SPR : 0 <= bv_unsigned sp < 2^64)
      by (pose proof (bv_unsigned_in_range 64 sp) as RG; unfold bv_modulus in RG; cbn [Z.of_nat] in RG; lia).
    assert (SPE : wz (bv_unsigned sp) = sp) by apply Z_to_bv_bv_unsigned.
    remember (bv_unsigned sp) as SP eqn:ESP in SPE, SPR, HS63.
    subst sp.
    clear ESP.
    change GzPutSUw.GZPUTC_FRAME_U with 32.
    assert (WS0 : 0 <= GzWriteDSU.GZWRITE_DEPTH_U) by (vm_compute; discriminate).
    assert (ZS0 : 0 <= GzWriteDSU.GZZERO_DEPTH_U) by (vm_compute; discriminate).
    assert (DU : GzPutSUw.GZPUTC_DEPTH_U
                 = 32 + Z.max GzWriteDSU.GZERROR_DEPTH_U (Z.max GzWriteDSU.GZZERO_DEPTH_U GzWriteDSU.GZWRITE_DEPTH_U))
      by reflexivity.
    assert (TU : GzPutCallsU.GZPUTC_TICKS_U = 41) by (vm_compute; reflexivity).
    assert (TE1 : GzOpenS.GZERROR_TICKS = 1) by reflexivity.
    assert (TW0 : GzWriteDS.GZWRITE_TICKS_D = 24) by reflexivity.
    assert (TZ0 : GzWriteS.GZZERO_TICKS_S = 8) by reflexivity.
    destruct (G_gzrep_fieldsU.gzrep_wfields gz_defrep gz_infrep _ _ _ _ Hrep) as (CM & CS & CA & CK & CE & CI & CP & RG).
    unfold gz_ranges, gz_s32, gz_u32 in RG.
    destruct (GzPut_m.gz_guard_w g) eqn:HG.
    - assert (HMW : gz_mode g = GZ_WRITE).
      { pose proof HG as HG1. unfold GzPut_m.gz_guard_w in HG1. apply andb_prop in HG1. destruct HG1 as (HM & _).
        apply Z.eqb_eq in HM. exact HM. }
      pose proof (HLW HMW) as LOW.
      destruct (Z.eq_dec (gz_skip g) 0) as [SK0 | SKN].
      + destruct (Z.eq_dec (gz_size g) 0) as [SZ0 | SZN].
        * eapply G_putc_srouteU.gzputc_slow
            with (D := GzPutSUw.GZPUTC_DEPTH_U) (TICKS := GzPutCallsU.GZPUTC_TICKS_U) (SP := SP).
          all: try eassumption.
          all: first [ left; exact SZ0
                     | rewrite DU; clear - GE0 EDS WS0 ZS0; lia
                     | rewrite TU, TE1, TW0; lia
                     | lia ].
        * destruct (Z_lt_ge_dec (G_putc_model.putc_have g) (gz_size g)) as [ROOM | FULL].
          -- eapply G_putc_frouteU.gzputc_fast
               with (D := GzPutSUw.GZPUTC_DEPTH_U) (TICKS := GzPutCallsU.GZPUTC_TICKS_U) (SP := SP).
             all: try eassumption.
             all: first [ rewrite DU; clear - GE0 EDS WS0 ZS0; lia
                        | rewrite TU, TE1; lia
                        | lia ].
          -- assert (AVN : gz_avail_in g <> 0).
             { intros AZ. unfold G_putc_model.putc_have, G_putc_model.putc_ni in FULL. rewrite AZ in FULL.
               cbn in FULL. lia. }
             eapply G_putc_srouteU.gzputc_slow
               with (D := GzPutSUw.GZPUTC_DEPTH_U) (TICKS := GzPutCallsU.GZPUTC_TICKS_U) (SP := SP).
             all: try eassumption.
             all: first [ right; split; [exact AVN | exact (Z.ge_le _ _ FULL)]
                        | rewrite DU; clear - GE0 EDS WS0 ZS0; lia
                        | rewrite TU, TE1, TW0; lia
                        | lia ].
      + eapply G_putc_zrouteU.gzputc_zero
          with (D := GzPutSUw.GZPUTC_DEPTH_U) (TICKS := GzPutCallsU.GZPUTC_TICKS_U) (SP := SP).
        all: try eassumption.
        all: first [ rewrite DU; clear - GE0 EDS WS0 ZS0; lia
                   | rewrite TU, TE1, TW0, TZ0; lia
                   | lia ].
    - destruct (Z.eq_dec (gz_mode g) GZ_WRITE) as [HM | HM].
      + eapply G_putc_erouteU.gzputc_err
          with (D := GzPutSUw.GZPUTC_DEPTH_U) (TICKS := GzPutCallsU.GZPUTC_TICKS_U) (SP := SP).
        all: try eassumption.
        all: first [ rewrite DU; clear - GE0 EDS WS0 ZS0; lia | lia ].
      + eapply G_put_nrU.gzputc_nr_mode
          with (D := GzPutSUw.GZPUTC_DEPTH_U) (TICKS := GzPutCallsU.GZPUTC_TICKS_U) (SP := SP).
        all: try eassumption.
        all: first [ rewrite DU; clear - GE0 EDS WS0 ZS0; lia | lia ].
  Qed.
End PutcC.
