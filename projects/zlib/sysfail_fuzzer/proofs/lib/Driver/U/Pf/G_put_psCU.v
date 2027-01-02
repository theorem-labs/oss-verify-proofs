(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzPutCallsU.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzPut_m GzWriteRun GzWrite_m GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzOpenS GzBmapLawsP GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzPutSUw GzOpenSU GzWriteSUc GzWriteDSU GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_put_psU G_put_psBU G_put_psNU.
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
  Variable GZERROR_STACK_S : Z.
  Hypothesis HERRD : @GzOpenSU.gz_error_spec_sU_stmtD rc DUSImg.psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis GE0 : 0 <= GZERROR_STACK_S.
  Hypothesis EDS : GZERROR_STACK_S <= GzWriteDSU.GZERROR_DEPTH_U.
  Hypothesis HWR : @GzWriteSUc.gz_write_stmtU rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
    rclientS gz_defrep gz_infrep.
  Hypothesis HWRUN : GzWriteRun.gz_write_run_pb_stmt.
  Hypothesis HLFR : GzWriteRun.gz_write_lfr_stmt.
  Hypothesis STRLEN : strlen_spec_r2.strlen_spec_r2_stmt.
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
  Hypothesis RCMONO : GzCallP.GZ_RCLIENT_MONO rclientS.
  Hypothesis RCSPLIT : GzCallP.GZ_RCLIENT_SPLIT rclientS.
  Hypothesis HPR : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis HTLS : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis TLSH : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis RD8 : forall (s0 : PState) (L0 : list block) (m0 : mem) (b0 : block) (x : Z),
    RHEAP s0 L0 m0 -> In b0 L0 -> blk_addr b0 <= x <= blk_addr b0 + blk_size b0 ->
    exists bs, bytes_at DUSImg.psegsUS m0 x bs
               /\ x + Z.of_nat (length bs) = blk_addr b0 + blk_size b0 + (- (blk_addr b0 + blk_size b0)) mod 8.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis BIN : GzCallP.BMAP_IN bmapS.
  Hypothesis FDH : GzStateP.GZ_DEFREP_HEAP_FRAME DUSImg.psegsUS gz_defrep.
  Hypothesis FIH : GzStateP.GZ_INFREP_HEAP_FRAME DUSImg.psegsUS gz_infrep.

  Theorem gzputs_proofU : @GzPutCallsU.gzputs_stmtU rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS
    prelro0S rclientS bmapS gz_defrep gz_infrep.
  Proof.
    unfold GzPutCallsU.gzputs_stmtU.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
      p s g str lo B Ha0 P0 PTR Ha1 S0 Hrep Hheap Hw Hr HLOW PBI HBA HBLK HSTR HAK S0b HS63 HRO Hpre.
    assert (P8 : p mod 8 = 0) by (unfold GzHandleSU.gz_ptrU in PTR; lia).
    remember (bv_unsigned sp) as SP eqn:ESP.
    assert (SPR : 0 <= SP < 2^64)
      by (rewrite ESP; pose proof (bv_unsigned_in_range 64 sp) as RG; unfold bv_modulus in RG; cbn [Z.of_nat] in RG; lia).
    assert (SPE : sp = wz SP) by (rewrite ESP; symmetry; apply Z_to_bv_bv_unsigned).
    subst sp.
    assert (TE0 : 0 <= GzOpenS.GZERROR_TICKS) by (vm_compute; discriminate).
    assert (TW0 : 0 <= GzWriteDS.GZWRITE_TICKS_D) by (vm_compute; discriminate).
    assert (WD0 : 0 <= GzWriteDSU.GZWRITE_DEPTH_U) by (vm_compute; discriminate).
    assert (DEP : 48 + Z.max GZERROR_STACK_S GzWriteDSU.GZWRITE_DEPTH_U <= GzPutSUw.GZPUTS_DEPTH_U).
    { unfold GzPutSUw.GZPUTS_DEPTH_U, GzPutSUw.GZPUTS_FRAME_U. clear - EDS GE0. lia. }
    assert (TKS : GzOpenS.GZERROR_TICKS + GzWriteDS.GZWRITE_TICKS_D <= GzPutCallsU.GZPUTS_TICKS_U).
    { apply Z.leb_le; vm_compute; reflexivity. }
    destruct (GzPut_m.gz_guard_w g) eqn:HG.
    - assert (HM : gz_mode g = GZ_WRITE).
      { unfold GzPut_m.gz_guard_w in HG. apply andb_prop in HG. destruct HG as (HM & _). apply Z.eqb_eq in HM. exact HM. }
      pose proof (HLOW HM) as LOW.
      destruct (Z_lt_dec (GzWrite_m.zlen str) (2^31)) as [LR | LB2].
      + eapply G_put_psU.gzputs_len
          with (D := GzPutSUw.GZPUTS_DEPTH_U) (TICKS := GzPutCallsU.GZPUTS_TICKS_U) (SP := SP).
        all: try eassumption.
      + eapply G_put_psBU.gzputs_lenB
          with (D := GzPutSUw.GZPUTS_DEPTH_U) (TICKS := GzPutCallsU.GZPUTS_TICKS_U) (SP := SP).
        all: try eassumption.
        all: first [ clear - LB2; lia | clear - TKS; lia ].
    - eapply G_put_psNU.gzputs_nr
        with (D := GzPutSUw.GZPUTS_DEPTH_U) (TICKS := GzPutCallsU.GZPUTS_TICKS_U) (SP := SP).
      all: try eassumption.
      all: clear - DEP GE0 WD0; lia.
  Qed.
End PutPsC.
