(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem RunConst FP Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzStateS GzWrite_m GzErrorS GzRunFacts
  GzWriteRun StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg GzWriteS GzOpenS TrampSysStmt TrampSysStmtS
  StrErrorStmt GzCallP GzStateP GzDpostSeqP ZliftSKitP GzDeflCallS GzBmapLawsP GzStrKeptRoP GzRheapGapP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP GzCompWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunCPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf GzWritePf GzRunS GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiSymLoU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import gz_comp_proofP gz_comp_dcallP gz_comp_rcallP.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section GzCompPaths_3.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis FDH : GSP.GZ_DEFREP_HEAP_FRAME DI.psegsS gz_defrep.
  Hypothesis FIH : GSP.GZ_INFREP_HEAP_FRAME DI.psegsS gz_infrep.
  Hypothesis GZ_RHEAP_FRAME : @GC.GZ_RHEAP_FRAME rc DI.psegsS RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GC.GZ_RAUXV_FRAME rc DI.psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GC.GZ_SCHED_FRAME DI.psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_RPRES_STK : @GC.GZ_RPRES_STK rc DI.psegsS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis BMAP_IN : GC.BMAP_IN bmapS.
  Hypothesis GZ_PRELRO_FRAME : @GC.GZ_PRELRO_FRAME rc DI.psegsS prelro0S.
  Hypothesis TLSB0 : @GC.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT DI.psegsS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GC.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis GZ_RPRES_BLK : GC.GZ_RPRES_BLK DI.psegsS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GC.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RHEAP_DISJ : @GC.GZ_RHEAP_DISJ RHEAP.
  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RHEAP_TSYS : GC.GZ_RHEAP_TSYS DI.psegsS SYS_B RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GC.GZ_RAUXV_TSYS DI.psegsS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : @GC.GZ_RPRES_X rc DI.psegsS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GC.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GC.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GC.GZ_TSYS_BELOW rc SYS_B RATPS.
  Hypothesis GZ_RHEAP_POS : GC.GZ_RHEAP_POS RHEAP.
  Hypothesis H_WRITE : TS.tramp_sys_write_stmt DI.psegsS SYS_B AP.f_tramp_sys_write.
  Hypothesis H_STRERR : SE.strerror_stmt.
  #[local] Abbreviation cpre := (@GC.gz_call_pre rc DI.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GC.gz_call_post DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  Variables CD CT : Z.
  Hypothesis CD_GE : 16480 <= CD.
  Hypothesis CT_GE : 1 <= CT.
  Variable str_out : Z -> Z -> Prop.
  Variable GZERROR_STACK_S : Z.
  Hypothesis GZERR_DEPTH : 0 <= GZERROR_STACK_S /\ GZERROR_STACK_S + 96 <= CD.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> LM.ro_addr DI.psegsS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZ_RHEAP_NOT_RO : forall (st : PState) (LB : list block) (m : mem) (a : Z),
    RHEAP st LB m -> GC.gz_in_blks LB a -> LM.ro_addr DI.psegsS (Z_to_bv 64 a) = false.
  Hypothesis GZ_BMAP_KEEP : GC.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis H_ERR : @GO.gz_error_spec_s_stmtD rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS AP.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis GZ_RCLIENT_IMG : forall (LB : list block) (sp a : Z), rclientS LB sp a ->
    sp <= a \/ (AP.img_lo < a < AP.img_hi) \/ GC.gz_in_blks LB a.
  Hypothesis H_DEFL : @GD.gz_deflate_stmtP rc gz_defrep.
  Hypothesis BR_DCALL_PRE : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q : Z),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) ->
    GS.gz_next_out g = GS.GpBuf q -> GS.gz_avail_out g = WM.zlen os - q ->
    exists ia NI kout j2,
      L b = Some kout /\ gz_defrep m L (p + 136) z ds
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zs_cursors m (p + 136) NI (GS.gz_avail_in g)
           (blk_addr kout + q) (GS.gz_avail_out g)
      /\ (GS.gz_avail_in g <> 0 -> NI = GSP.gz_ptr_val ia (GS.gz_next_in g))
      /\ rw_cells DI.psegsS m (blk_addr kout + q) [CB (Z.to_nat (GS.gz_avail_out g)) j2]
      /\ 0 <= q /\ WM.zlen os <= blk_size kout
      /\ (forall bi si, GS.gz_in g = Some (bi, si) -> exists ki, L bi = Some ki /\ blk_addr ki = ia).
  Hypothesis BR_DUPD : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (z' : ZIface.zstrm) (ds' : DeflateState.deflate_state) (o : list Z) (c : Z)
      (b : N) (os : list Z) (q : Z) (kout : block) (W : list (Z * Z)) (NI : Z) (junk' : list byte),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) ->
    GS.gz_next_out g = GS.GpBuf q -> GS.gz_avail_out g = WM.zlen os - q -> L b = Some kout ->
    0 <= c <= GS.gz_avail_in g -> WM.zlen o <= GS.gz_avail_out g -> Forall (fun x => 0 <= x < 256) o ->
    GS.gz_def_blks ds' = GS.gz_def_blks ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds' ->
    FR.munch W m m' -> FR.wmono DI.psegsS m m' -> (p + 248 <= AP.img_lo \/ AP.img_hi <= p) ->
    FR.disjoint_from W p 136 ->
    (forall k, L (GS.gz_path_blk g) = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bi si k, GS.gz_in g = Some (bi, si) -> L bi = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bm sm k, GS.gz_msg g = GS.GzMsg bm sm -> L bm = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    FR.disjoint_from W (blk_addr kout) q ->
    gz_defrep m' L (p + 136) z' ds' ->
    rw_cells DI.psegsS m' (p + 136) [C8 (wz NI)] ->
    rw_cells DI.psegsS m' (p + 144) [C4 (wz (GS.gz_avail_in g - c))] ->
    rw_cells DI.psegsS m' (p + 160) [C8 (wz (blk_addr kout + q + WM.zlen o))] ->
    rw_cells DI.psegsS m' (p + 168) [C4 (wz (GS.gz_avail_out g - WM.zlen o))] ->
    (GS.gz_avail_in g - c <> 0 -> exists bi si ki, GS.gz_in g = Some (bi, si) /\ L bi = Some ki
                                   /\ NI = GSP.gz_ptr_val (blk_addr ki) (WM.ptr_add (GS.gz_next_in g) c)) ->
    rw_cells DI.psegsS m' (blk_addr kout + q)
      [CB (length o) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes o);
       CB (Z.to_nat (GS.gz_avail_out g - WM.zlen o)) junk'] ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m' L p (comp_dupd g z' ds' o c).
  Hypothesis BR_DWIN : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst)
      (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (kout : block) (q ao lo sp : Z),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.gz_apart L g p -> GSP.blk_is L (GS.gz_self g) p 248 ->
    GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> L b = Some kout ->
    0 <= q -> 0 <= ao -> q + ao <= blk_size kout -> ATOP <= lo ->
    FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.strm_ivls L (p + 136) ds
                        ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) p 136
    /\ (forall k, L (GS.gz_path_blk g) = Some k ->
          FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.strm_ivls L (p + 136) ds
                              ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr k) (blk_size k))
    /\ (forall bi si k, GS.gz_in g = Some (bi, si) -> L bi = Some k ->
          FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.strm_ivls L (p + 136) ds
                              ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr k) (blk_size k))
    /\ (forall bm sm k, GS.gz_msg g = GS.GzMsg bm sm -> L bm = Some k ->
          FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.strm_ivls L (p + 136) ds
                              ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr k) (blk_size k))
    /\ FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.strm_ivls L (p + 136) ds
                           ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr kout) q.
  Hypothesis BR_STK : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst)
      (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (lo : Z) (sp : word),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.blk_is L (GS.gz_self g) p 248 -> GS.gz_strm g = GS.GzDef z ds ->
    ATOP <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.stk_apart L (p + 136) ds lo sp.
  Hypothesis BR_OUTP : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst)
      (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (kout : block) (q ao : Z),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.blk_is L (GS.gz_self g) p 248 ->
    GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> L b = Some kout ->
    0 <= q -> 0 <= ao -> q + ao <= blk_size kout ->
    forall a, blk_addr kout + q - 1 <= a < blk_addr kout + q + ao ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm (p + 136) a
      /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a.
  Hypothesis H_DRST : @GD.gz_deflateReset_stmtP rc gz_defrep.
  Hypothesis BR_DRST : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (z' : ZIface.zstrm) (ds' : DeflateState.deflate_state) (W : list (Z * Z))
      (ni ai no ao : Z),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> GS.gz_mode g = GS.GZ_WRITE -> GS.gz_strm g = GS.GzDef z ds ->
    GS.gz_def_blks ds' = GS.gz_def_blks ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds' ->
    FR.munch W m m' -> FR.wmono DI.psegsS m m' -> (p + 248 <= AP.img_lo \/ AP.img_hi <= p) ->
    FR.disjoint_from W p 136 ->
    (forall k, L (GS.gz_path_blk g) = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bi si k, GS.gz_in g = Some (bi, si) -> L bi = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bm sm k, GS.gz_msg g = GS.GzMsg bm sm -> L bm = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bo so k, GS.gz_out g = Some (bo, so) -> L bo = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zs_cursors m (p + 136) ni ai no ao ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zs_cursors m' (p + 136) ni ai no ao ->
    gz_defrep m' L (p + 136) z' ds' ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m' L p (GS.gz_set_strm (GS.GzDef z' ds') g).
  Hypothesis GZ_RHEAP_GAP : GzRheapGapP.GZ_RHEAP_GAP RHEAP.
  Hypothesis GZ_RHEAP_IMG : forall (st : PState) (LB : list block) (m : mem) (k : block), RHEAP st LB m -> In k LB ->
    blk_addr k + blk_size k <= AP.img_lo \/ AP.img_hi <= blk_addr k.
  Hypothesis GZ_PRELRO_IS : forall m : mem,
    prelro0S m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.prelro_cells0 m.
  Hypothesis GZ_RHEAP_IMG_S0 : forall (st : PState) (LB : list block) (m : mem) (k : block), RHEAP st LB m -> In k LB ->
    blk_addr k + blk_size k <= AP.img_lo \/ AP.img_hi < blk_addr k.
  Hypothesis GZ_RCLIENT_MONO : GC.GZ_RCLIENT_MONO rclientS.
  Local Notation comp_fields := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_fields gz_defrep gz_infrep).
  Local Notation comp_gzrep_wout := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_gzrep_wout gz_defrep gz_infrep FDH FIH).
  Local Notation comp_gzrep_bufr := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_gzrep_bufr gz_defrep gz_infrep FDH FIH).
  Local Notation comp_hstore := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_hstore rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW CD CT CD_GE).
  Local Notation comp_wloop := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_wloop rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK GZ_RPRES_WEAKEN GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RPRES_BLK GZ_HEAP_APART_XSYS GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW H_WRITE CD CT CD_GE CT_GE).
  Local Notation comp_gzfp_below_r := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_gzfp_below_r rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW).
  Local Notation comp_gzfp_listed_r := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_gzfp_listed_r gz_defrep gz_infrep).
  Local Notation comp_cbuf := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_cbuf).
  Local Notation comp_cin := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_cin SYS_B sched_fp rclientS).
  Local Notation comp_cin_pos := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_cin_pos SYS_B sched_fp rclientS).
  Local Notation comp_cin_eq := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_cin_eq SYS_B sched_fp rclientS).
  Local Notation comp_dcall_step2 := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_dcall_step2 rc SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS gz_defrep gz_infrep GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_HEAP_APART_XSYS GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW GZ_RHEAP_POS CD CT CD_GE CT_GE GZ_RHEAP_NODUP GZ_RCLIENT_IMG H_DEFL BR_DCALL_PRE BR_DUPD BR_DWIN BR_STK BR_OUTP GZ_RHEAP_GAP GZ_RHEAP_IMG GZ_PRELRO_IS GZ_RHEAP_IMG_S0 GZ_RCLIENT_MONO).
  Local Notation comp_cell104 := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_rcallP.comp_cell104 gz_defrep gz_infrep).
  Local Notation comp_wcells := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_rcallP.comp_wcells gz_defrep gz_infrep).
  Local Notation comp_inb := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_rcallP.comp_inb gz_defrep gz_infrep).
  Local Notation cpre_fc := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_rcallP.cpre_fc rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S).

  

  Lemma comp_dl_wout :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p ao : Z) (g : GS.gzst) (z : ZIface.zstrm)
           (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q : Z) (kout : block) (frame : list cell)
           (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 -> dk = ZK.zexit (ghost_of dk) d0 ->
      rw_cells DI.psegsS mk (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS mk lo (bv_unsigned sp + -96) ->
      GSP.gzrep DI.psegsS gz_defrep gz_infrep mk (Lof dk LBL) p g -> GSP.gz_in_heap (Lof dk LBL) g LBL ->
      GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_strm g = GS.GzDef z ds ->
      GS.gz_out g = Some (b, os) -> Lof dk LBL b = Some kout -> GS.gz_next_out g = GS.GpBuf q ->
      Forall (fun x => 0 <= x < 256) os -> GS.gz_avail_out g = ao -> -2^31 <= ao < 2^31 ->
      (forall (xn ag : Z) (gh' : ZH.zgS) (m3 : mem) (d3 : DS)
              (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31 : word),
         WM.wr_out (ZH.hooksS ZHooksD.G0) (S (Z.to_nat (wno g - wnx g))) g (ghost_of dk) =
           Prog.MRet ((true, GS.gz_set_next xn (GS.gz_set_again ag g)), gh') ->
         GS.gz_next g <= xn <= q ->
         gh' = ghost_of d3 -> d3 = ZK.zexit (ghost_of d3) d0 -> cpost sp tp LB LBL X lo m0 st0 d3 m3 LBL fc B ->
         DState.d_sched32 d3 = DState.d_sched32 d0 -> DState.d_cfg d3 = DState.d_cfg d0 ->
         DState.d_alloc_n d3 = DState.d_alloc_n d0 ->
         rw_cells DI.psegsS m3 (bv_unsigned sp + -96) frame -> stk DI.psegsS m3 lo (bv_unsigned sp + -96) ->
         FR.wmono DI.psegsS mk m3 ->
         GSP.gzrep DI.psegsS gz_defrep gz_infrep m3 (Lof dk LBL) p (GS.gz_set_next xn (GS.gz_set_again ag g)) ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
            ~ (p + 8 <= a < p + 16) -> m3 (wa a) = mk (wa a)) ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) x9 y10 (wz ao) y12 y13 y14 y15 y16
                                  y17 x18 y19 x20 (wz 2147483647) (wz 2147483648) x23 y24 y25 x26 x27 y28 y29 y30 y31)
                           F (wz CW.COMP_1c0) fc None m3 (seg_rom DI.psegsS))) ->
      (forall (k : Z) (gh' : ZH.zgS) (m2 : mem) (d2 : DS)
              (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         0 <= k < wno g - wnx g ->
         WM.wr_out (ZH.hooksS ZHooksD.G0) (S (Z.to_nat (wno g - wnx g))) g (ghost_of dk) =
           Prog.MRet ((false, GS.gz_set_next (wnx g + k) (GS.gz_set_again 0 g)), gh') ->
         gh' = ghost_of d2 -> d2 = ZK.zexit (ghost_of d2) d0 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc B ->
         DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
         DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
         rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> stk DI.psegsS m2 lo (bv_unsigned sp + -96) ->
         FR.wmono DI.psegsS mk m2 ->
         GSP.gzrep DI.psegsS gz_defrep gz_infrep m2 (Lof dk LBL) p (GS.gz_set_next (wnx g + k) (GS.gz_set_again 0 g)) ->
         rw_cells DI.psegsS m2 (p + 76) [C4 (wz 0)] ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
            ~ (p + 8 <= a < p + 16) -> m2 (wa a) = mk (wa a)) ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) x9 (wz (-1)) y11 y12 y13 y14 y15
                                  y16 y17 x18 (wz (bv_unsigned tp + -164)) x20 (wz 2147483647) (wz 2147483648) x23 x10
                                  (wz (blk_addr kout + wno g)) x26 x27 y28 y29 y30 y31)
                           F (wz CW.COMP_238) fc None m2 (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) x9 x10 (wz ao) x12 x13 x14 x15 x16
                               x17 x18 x19 x20 (wz 2147483647) (wz 2147483648) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz CW.COMP_154) fc None mk (seg_rom DI.psegsS)).
  Proof.
    intros Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p ao g z ds b os q kout frame mk dk F
           x1 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB DS DC DA DKE FR FRS STk REP GIH MD SZ DR ES EO LK EQ BO AOE AOR KOK KERR.
    assert (PRE : cpre CD CT m0 st0 d0 LB LBL ra sp tp fc lo B)
      by (eapply cpre_fc; [exact PRE0| exact RP]).
    pose proof PRE as ((HR0 & _ & _ & _ & HSPB & (SC0 & ST0 & LOD & MI0 & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof RP as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
    apply (cd_lower _ _ _ CD_GE) in LOD.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    set (L := Lof dk LBL) in *.
    destruct (comp_wcells mk L p g z ds b os q kout REP MD SZ DR ES EO LK EQ)
      as (C8 & C28 & _ & C76 & C160 & C168 & NXR & QOS & OSK & LWS & BYTm).
    destruct (comp_fields mk L p g REP) as (_ & _ & _ & RG). destruct RG as (_ & _ & _ & RFD & _).
    assert (WNO : wno g = q) by (unfold wno; rewrite EQ; reflexivity).
    assert (WNX : wnx g = GS.gz_next g) by reflexivity.
    pose proof GIH as (ND0 & HIN & INJ).
    assert (OBB : In b (GS.gz_blks g)).
    { pose proof (GSP.in_owned_out g b os EO) as H. unfold GSP.gz_owned in H.
      destruct (GS.gz_blks g); [destruct H| right; exact H]. }
    destruct (HIN b OBB) as (k' & Lk' & Ik'). rewrite LK in Lk'. injection Lk' as <-.
    assert (IKo : In kout (LB ++ LBL)) by (apply in_or_app; right; exact Ik').
    destruct (GZ_RHEAP_BELOW st0 (LB ++ LBL) mk kout RHk IKo) as (KA0 & KS0 & KAB).
    pose proof (GZ_RHEAP_POS st0 (LB ++ LBL) mk kout RHk IKo) as KPOS.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st0 mk L LB LBL p g p RHk REP GIH ltac:(left; clear; zlia)).
      assert (H1 := comp_gzfp_below_r st0 mk L LB LBL p g (p + 247) RHk REP GIH ltac:(left; clear; zlia)).
      clear - H0 H1. zlia. }
    pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao0 & pad1 & pad2 & zr1 & zr2
                       & BS & _ & _ & _ & _ & _ & _ & _ & _ & _ & APT).
    pose proof (APT b kout (GSP.in_owned_out g b os EO) LK) as KAP.
     
    assert (AGF : forall m' : mem,
              (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
                 ~ (p + 8 <= a < p + 16) -> m' (wa a) = mk (wa a)) ->
              forall a, GSP.gzfp L p g a -> ~ (p + 8 <= a < p + 16) -> ~ (p + 76 <= a < p + 80) ->
                m' (wa a) = mk (wa a)).
    { intros m' AG a Ha H8 H76.
      pose proof (comp_gzfp_below_r st0 mk L LB LBL p g a RHk REP GIH Ha) as Hb.
      apply AG; [first [clear - Hb HA1; lia| zlia]| exact (comp_gzfp_listed_r mk L LB LBL p g a REP GIH Ha)| exact H76|
                 exact H8]. }
    destruct (Z_lt_le_dec (wnx g) (wno g)) as [LT|GE].
    -  
      rewrite <- WNO in C160.
      assert (WB : 0 < blk_addr kout /\ 0 <= wnx g < wno g /\ blk_addr kout + wno g <= ATOP
                   /\ 0 <= blk_addr kout + GS.gz_next g /\ blk_addr kout + GS.gz_next g < blk_addr kout + wno g
                   /\ ATOP < 2^64 /\ 0 <= p /\ p + 248 <= ATOP) by first [clear - KA0 KS0 KAB KPOS NXR QOS OSK WNO WNX LT HA1 PB; lia| zlia].
      apply evt_wz_tp.
      apply (CW.comp_woG _ p (blk_addr kout + wno g) (blk_addr kout + GS.gz_next g) (bv_unsigned tp) mk F fc);
        [clear - WB; lia| clear - WB; lia| clear - WB; lia| clear - WB; lia| clear - WB; lia| clear - TPR TPRg; zlia|
         exact C160| exact C8|].
      apply evt_unwz_tp.
      eapply (comp_wloop (S (Z.to_nat (wno g - wnx g))) Q ra sp gp tp fc m0 st0 d0 LB LBL lo B X p (blk_addr kout)
                (GS.gz_fd g) ao frame F g mk dk (wz (GS.gz_again g)) (wz CW.COMP_16c) x5 x6 x7 x9
                (wz (bv_unsigned tp + -164)) (wz (blk_addr kout + GS.gz_next g)) x13 x14 x15 x16 x17 x18 x20 x23 x10 x26
                x27 x28 x29 x30 x31);
        [exact PRE| exact XIN| exact XSB| clear - WB; lia| clear - WB; lia| exact RFD| reflexivity| exact FRS| exact AOR|
         clear - WB; lia| clear - WB; lia| clear - WB; lia| | | | clear; lia|
         exact LWS| | exact RP| exact DS| exact DC| exact DA| exact DKE| exact FR| exact STk| exact C8| exact C160|
         exact C28| exact C76| rewrite <- AOE; exact C168| exact BYTm| | ].
      +  
        intros a Ha. rewrite HTP.
        apply (GZ_HEAP_APART_XSYS st0 (LB ++ LBL) mk a RHk). exists kout. split; [exact IKo|]. first [clear - Ha WB WNO QOS OSK; lia| zlia].
      + left. first [clear - WB HATOP; lia| zlia].
      + destruct KAP as [H|H]; [left| right]; first [clear - H NXR QOS OSK WNO WNX; lia| zlia].
      + unfold wsrc, WM.zfirst, WM.zskip. apply forall_firstn_keep, forall_skipn_keep. rewrite EO.
        cbn [WM.buf_bytes]. exact BO.
      +  
        intros gh' m3 d3 y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 WR GH DKE3 RP3 DS3 DC3 DA3 FR3 ST3 MI3
               WM3 C83 C1603 C1683 C763 AG3.
        assert (REP3 : GSP.gzrep DI.psegsS gz_defrep gz_infrep m3 L p (GS.gz_set_next (wno g) (GS.gz_set_again 0 g))).
        { apply (comp_gzrep_wout mk m3 L p (wno g) g b os q kout z ds REP WM3 MD SZ ES EO LK EQ ltac:(first [clear - WNO NXR; lia| zlia])
                   (AGF m3 AG3) C83 C763). }
        exact (KOK (wno g) 0 gh' m3 d3 y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 (wz (bv_unsigned tp + -164)) x10
                 (wz (blk_addr kout + wno g)) y28 y29 y30 y31 WR ltac:(first [clear - WNO NXR; lia| zlia]) GH DKE3 RP3 DS3 DC3 DA3 FR3 ST3 WM3 REP3 AG3).
      +  
        intros k gh' m2 d2 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 KR WR GH DKE2 RP2 DS2 DC2 DA2 FR2
               ST2 MI2 WM2 C82 C1602 C1682 C762 AG2.
        rewrite <- Z.add_assoc in C82.
        assert (REP2 : GSP.gzrep DI.psegsS gz_defrep gz_infrep m2 L p
                         (GS.gz_set_next (wnx g + k) (GS.gz_set_again 0 g))).
        { apply (comp_gzrep_wout mk m2 L p (wnx g + k) g b os q kout z ds REP WM2 MD SZ ES EO LK EQ ltac:(first [clear - WNX WNO KR NXR; lia| zlia])
                   (AGF m2 AG2) C82 C762). }
        exact (KERR k gh' m2 d2 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 KR WR GH DKE2 RP2 DS2 DC2 DA2
                 FR2 ST2 WM2 REP2 C762 AG2).
    -  
      rewrite <- WNO in C160.
      assert (WBN : 0 <= blk_addr kout + wno g < 2^64 /\ 0 <= blk_addr kout + GS.gz_next g < 2^64
                    /\ blk_addr kout + wno g <= blk_addr kout + GS.gz_next g /\ 0 <= p /\ p + 248 <= 2^64) by first [clear - KA0 KS0 KAB KPOS NXR QOS OSK WNO WNX GE HA1 PB; lia| zlia].
      apply (CW.comp_woN _ p (blk_addr kout + wno g) (blk_addr kout + GS.gz_next g) mk F fc);
        [clear - WBN; lia| clear - WBN; lia| clear - WBN; lia| clear - WBN; lia| clear - WBN; lia| exact C160| exact C8|].
      apply (KOK (GS.gz_next g) (GS.gz_again g) (ghost_of dk) mk dk x1 x5 x6 x7 x10
               (wz (blk_addr kout + GS.gz_next g)) x13 x14 x15 x16 x17 x19 x24 (wz (blk_addr kout + wno g)) x28 x29 x30
               x31);
        [| first [clear - NXR; lia| zlia]| reflexivity| exact DKE| exact RP| exact DS| exact DC| exact DA| exact FR| exact STk|
         exact (FR.wmono_refl DI.psegsS mk)| | intros; reflexivity].
      + rewrite gz_na_eta. apply wr_out_done. exact GE.
      + rewrite gz_na_eta. exact REP.
  Qed.

  

  Lemma comp_dl_iter_nowr :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p fl rt : Z) (g : GS.gzst) (ext : list Z)
           (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q ni : Z) (bi : N)
           (bsi : list Z) (ki : block) (frame : list cell) (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      (forall b0 k a, In b0 (GSP.gz_owned g) -> (forall s0, GS.gz_in g <> Some (b0, s0)) -> Lof dk LBL b0 = Some k ->
         blk_addr k <= a < blk_addr k + blk_size k ->
         X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 ->
      rw_cells DI.psegsS mk (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS mk lo (bv_unsigned sp + -96) ->
      GSP.gzrep DI.psegsS gz_defrep gz_infrep mk (Lof dk LBL) p g -> GSP.gz_in_heap (Lof dk LBL) g LBL ->
      GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 ->
      GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> GS.gz_next_out g = GS.GpBuf q ->
      GS.gz_avail_out g = WM.zlen os - q -> 0 <= GS.gz_avail_out g < 2^31 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds = false ->
      GS.gz_in g = Some (bi, bsi) -> Lof dk LBL bi = Some ki ->
      rw_cells DI.psegsS mk (p + 136) [C8 (wz ni)] -> 0 <= ni < 2^64 ->
      comp_cbuf g (blk_addr ki) ni (blk_size ki) ->
      comp_cin m0 LB (bv_unsigned sp) tp X g ext ni ->
      0 <= GS.gz_avail_in g < 2^31 ->
      length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g) -> Forall (fun x => 0 <= x < 256) (WM.in_src g ext) ->
      (forall q0, GS.gz_next_in g = GS.GpBuf q0 -> GS.gz_avail_in g <> 0 ->
         bytes_at DI.psegsS mk ni (map (Z_to_bv 8) (WM.in_src g ext))) ->
      0 <= fl <= 5 -> -2^31 <= rt < 2^31 -> dl_need g fl rt = false ->
      (forall (ds' : DeflateState.deflate_state) (zr : ZIface.ZRet) (m' : mem) (fc' : bv 32)
              (t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 : word),
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds
           (ZIface.mkZCall (WM.in_src g ext) (GS.gz_avail_out g) z) fl = (ds', zr) ->
         -2^31 <= ZIface.zr_rc zr < 2^31 ->
         0 <= ZIface.zr_consumed zr <= GS.gz_avail_in g -> WM.zlen (ZIface.zr_output zr) <= GS.gz_avail_out g ->
         Forall (fun x => 0 <= x < 256) (ZIface.zr_output zr) ->
         cpost sp tp LB LBL X lo m0 st0 dk m' LBL fc' B ->
         rw_cells DI.psegsS m' (bv_unsigned sp + -96) frame -> stk DI.psegsS m' lo (bv_unsigned sp + -96) ->
         FR.wmono DI.psegsS mk m' ->
         GSP.gzrep DI.psegsS gz_defrep gz_infrep m' (Lof dk LBL) p
           (comp_dupd g (ZIface.zr_strm zr) ds' (ZIface.zr_output zr) (ZIface.zr_consumed zr)) ->
         rw_cells DI.psegsS m' (p + 136) [C8 (wz (ni + ZIface.zr_consumed zr))] ->
         rw_cells DI.psegsS m' (p + 168) [C4 (wz (GS.gz_avail_out g - WM.zlen (ZIface.zr_output zr)))] ->
         evt DI.psegsS Q (MS (mkR (wz CW.COMP_1f0) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz fl)
                                  (wz (ZIface.zr_rc zr)) b1 b2 b3 b4 b5 b6 b7 (wz (p + 136)) (wz (GS.gz_avail_out g))
                                  (wz (-2)) (wz 2147483647) (wz 2147483648)
                                  (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) x24 x25 x26 x27 t3 t4 t5 t6)
                           F (wz CW.COMP_1f0) fc' None m' (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz fl) (wz rt)
                               (wz (GS.gz_avail_out g)) x12 x13 x14 x15 x16 x17 (wz (p + 136)) x19 (wz (-2))
                               (wz 2147483647) (wz 2147483648) (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616)))
                               x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz CW.COMP_13c) fc None mk (seg_rom DI.psegsS)).
  Proof.
    intros Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl rt g ext z ds b os q ni bi bsi ki frame mk dk F
           x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB XOWN DS DC DA FR FRS STk REP GIH MDW SZ ES EO EQ AOEQ AOB DINV GH0 CK
           GIN LKi C136 NIR CBUF CIN AVB LBS BYT INB FLR RTR NEED K.
    unfold dl_need in NEED. apply orb_false_iff in NEED. destruct NEED as (N1 & N2).
    apply Z.eqb_neq in N1.
    assert (AOP : 0 < GS.gz_avail_out g < 2^31) by zlia.
     
    assert (DKEEP : forall (ds' : DeflateState.deflate_state) (zr : ZIface.ZRet),
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds
                (ZIface.mkZCall (WM.in_src g ext) (GS.gz_avail_out g) z) fl = (ds', zr) ->
              GS.gz_def_blks ds' = GS.gz_def_blks ds
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds').
    { intros ds' zr DG.
      assert (ZC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.RefDeflateRel.zcall_ok
                     (ZIface.mkZCall (WM.in_src g ext) (GS.gz_avail_out g) z))
        by (apply (comp_zcall_ok z ds);
              [exact DINV| first [clear - AOB; lia| zlia]| rewrite LBS; first [clear - AVB; zlia| zlia]| exact BYT]).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvFacts.defl_gm_keep z ds (WM.in_src g ext)
                  (GS.gz_avail_out g) fl ds' zr DINV GH0 CK ZC ltac:(zlia) DG) as (DV' & _ & _ & _ & DB & _).
      split; [exact DB|]. destruct DV' as (_ & _ & _ & _ & _ & _ & BK). exact BK. }
     
    assert (HEAD : forall Q' : machine_state -> Prop,
              (forall y12 : word,
                 evt DI.psegsS Q' (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz fl) (wz (p + 136))
                                          (wz fl) y12 x13 x14 x15 x16 x17 (wz (p + 136)) (wz (GS.gz_avail_out g))
                                          (wz (-2)) (wz 2147483647) (wz 2147483648)
                                          (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) x24 x25 x26 x27
                                          x28 x29 x30 x31)
                                   F (wz CW.COMP_1ec) fc None mk (seg_rom DI.psegsS))) ->
              evt DI.psegsS Q' (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz fl) (wz rt)
                                       (wz (GS.gz_avail_out g)) x12 x13 x14 x15 x16 x17 (wz (p + 136)) x19 (wz (-2))
                                       (wz 2147483647) (wz 2147483648)
                                       (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) x24 x25 x26 x27 x28 x29
                                       x30 x31)
                                F (wz CW.COMP_13c) fc None mk (seg_rom DI.psegsS))).
    { intros Q' K'.
      destruct (Z.eq_dec fl 0) as [F0|F0].
      - subst fl. apply (CW.comp_hdN _ p (GS.gz_avail_out g)); [exact AOP|]. apply CW.comp_dcA. exact (K' x12).
      - apply andb_false_iff in N2. destruct N2 as [N2|N2].
        + exfalso. apply negb_false_iff in N2. apply Z.eqb_eq in N2. unfold WM.ZW_NO_FLUSH in N2. exact (F0 N2).
        + apply orb_false_iff in N2. destruct N2 as (N3 & N4).
          apply negb_false_iff in N3. apply Z.eqb_eq in N3. unfold WM.ZW_FINISH in N3. subst fl.
          apply Z.eqb_neq in N4. unfold WM.ZW_STREAM_END in N4.
          apply (CW.comp_hdS _ p (GS.gz_avail_out g) rt); [exact AOP| exact RTR| exact N4|].
          intros y12. apply CW.comp_dcA. exact (K' y12). }
    apply HEAD. intros y12.
    exact (comp_dcall_step2 Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl g ext z ds b os q ni bi bsi ki frame mk dk F
             x1 x5 x6 x7 (wz (p + 136)) (wz fl) y12 x13 x14 x15 x16 x17 (wz (GS.gz_avail_out g)) (wz (-2))
             (wz 2147483647) (wz 2147483648) (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) x24 x25 x26 x27
             x28 x29 x30 x31
             PRE0 RP XIN XSB XOWN DS DC DA FR FRS STk REP GIH MDW SZ ES EO EQ AOEQ AOP DINV GH0 GIN LKi C136 NIR CBUF
             CIN AVB LBS BYT INB FLR DKEEP K).
  Qed.

  

  Lemma comp_dl_iter_wr :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p fl rt : Z) (g : GS.gzst) (ext : list Z)
           (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q ni : Z) (bi : N)
           (bsi : list Z) (ki kout : block) (frame : list cell) (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      (forall b0 k a, In b0 (GSP.gz_owned g) -> (forall s0, GS.gz_in g <> Some (b0, s0)) -> Lof dk LBL b0 = Some k ->
         blk_addr k <= a < blk_addr k + blk_size k ->
         X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 -> dk = ZK.zexit (ghost_of dk) d0 ->
      rw_cells DI.psegsS mk (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS mk lo (bv_unsigned sp + -96) ->
      GSP.gzrep DI.psegsS gz_defrep gz_infrep mk (Lof dk LBL) p g -> GSP.gz_in_heap (Lof dk LBL) g LBL ->
      GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_strm g = GS.GzDef z ds ->
      GS.gz_out g = Some (b, os) -> Lof dk LBL b = Some kout -> GS.gz_next_out g = GS.GpBuf q ->
      Forall (fun x => 0 <= x < 256) os -> GS.gz_avail_out g = WM.zlen os - q -> WM.zlen os = GS.gz_size g ->
      GS.gz_size g < 2^31 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds = false ->
      GS.gz_in g = Some (bi, bsi) -> Lof dk LBL bi = Some ki ->
      rw_cells DI.psegsS mk (p + 136) [C8 (wz ni)] -> 0 <= ni < 2^64 ->
      comp_cbuf g (blk_addr ki) ni (blk_size ki) ->
      comp_cin m0 LB (bv_unsigned sp) tp X g ext ni ->
      0 <= GS.gz_avail_in g < 2^31 ->
      length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g) -> Forall (fun x => 0 <= x < 256) (WM.in_src g ext) ->
      (forall q0, GS.gz_next_in g = GS.GpBuf q0 -> GS.gz_avail_in g <> 0 ->
         bytes_at DI.psegsS mk ni (map (Z_to_bv 8) (WM.in_src g ext))) ->
      0 <= fl <= 5 -> -2^31 <= rt < 2^31 -> dl_need g fl rt = true ->
      (forall (k : Z) (gh' : ZH.zgS) (m2 : mem) (d2 : DS)
              (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         0 <= k < wno g - wnx g ->
         WM.wr_out (ZH.hooksS ZHooksD.G0) (S (Z.to_nat (wno g - wnx g))) g (ghost_of dk) =
           Prog.MRet ((false, GS.gz_set_next (wnx g + k) (GS.gz_set_again 0 g)), gh') ->
         gh' = ghost_of d2 -> d2 = ZK.zexit (ghost_of d2) d0 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc B ->
         DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
         DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
         rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> stk DI.psegsS m2 lo (bv_unsigned sp + -96) ->
         FR.wmono DI.psegsS mk m2 ->
         GSP.gzrep DI.psegsS gz_defrep gz_infrep m2 (Lof dk LBL) p (GS.gz_set_next (wnx g + k) (GS.gz_set_again 0 g)) ->
         rw_cells DI.psegsS m2 (p + 76) [C4 (wz 0)] ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
            ~ (p + 8 <= a < p + 16) -> m2 (wa a) = mk (wa a)) ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz fl) (wz (-1)) y11 y12 y13 y14
                                  y15 y16 y17 (wz (p + 136)) (wz (bv_unsigned tp + -164)) (wz (-2)) (wz 2147483647)
                                  (wz 2147483648) (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) (wz rt)
                                  (wz (blk_addr kout + wno g)) x26 x27 y28 y29 y30 y31)
                           F (wz CW.COMP_238) fc None m2 (seg_rom DI.psegsS))) ->
      (forall (xn ag : Z) (gh' : ZH.zgS) (d3 : DS) (ds' : DeflateState.deflate_state) (zr : ZIface.ZRet) (m' : mem)
              (fc' : bv 32) (y24 y25 t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 : word),
         WM.wr_out (ZH.hooksS ZHooksD.G0) (S (Z.to_nat (wno g - wnx g))) g (ghost_of dk) =
           Prog.MRet ((true, GS.gz_set_next xn (GS.gz_set_again ag g)), gh') ->
         GS.gz_next g <= xn <= q ->
         gh' = ghost_of d3 -> d3 = ZK.zexit (ghost_of d3) d0 ->
         DState.d_sched32 d3 = DState.d_sched32 d0 -> DState.d_cfg d3 = DState.d_cfg d0 ->
         DState.d_alloc_n d3 = DState.d_alloc_n d0 ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds
           (ZIface.mkZCall (WM.in_src (comp_g2 (GS.gz_set_next xn (GS.gz_set_again ag g))) ext)
              (GS.gz_avail_out (comp_g2 (GS.gz_set_next xn (GS.gz_set_again ag g)))) z) fl = (ds', zr) ->
         -2^31 <= ZIface.zr_rc zr < 2^31 ->
         0 <= ZIface.zr_consumed zr <= GS.gz_avail_in (comp_g2 (GS.gz_set_next xn (GS.gz_set_again ag g))) ->
         WM.zlen (ZIface.zr_output zr) <= GS.gz_avail_out (comp_g2 (GS.gz_set_next xn (GS.gz_set_again ag g))) ->
         Forall (fun x => 0 <= x < 256) (ZIface.zr_output zr) ->
         cpost sp tp LB LBL X lo m0 st0 d3 m' LBL fc' B ->
         rw_cells DI.psegsS m' (bv_unsigned sp + -96) frame -> stk DI.psegsS m' lo (bv_unsigned sp + -96) ->
         FR.wmono DI.psegsS mk m' ->
         GSP.gzrep DI.psegsS gz_defrep gz_infrep m' (Lof dk LBL) p
           (comp_dupd (comp_g2 (GS.gz_set_next xn (GS.gz_set_again ag g))) (ZIface.zr_strm zr) ds' (ZIface.zr_output zr)
              (ZIface.zr_consumed zr)) ->
         rw_cells DI.psegsS m' (p + 136) [C8 (wz (ni + ZIface.zr_consumed zr))] ->
         rw_cells DI.psegsS m' (p + 168)
           [C4 (wz (GS.gz_avail_out (comp_g2 (GS.gz_set_next xn (GS.gz_set_again ag g)))
                    - WM.zlen (ZIface.zr_output zr)))] ->
         evt DI.psegsS Q (MS (mkR (wz CW.COMP_1f0) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz fl)
                                  (wz (ZIface.zr_rc zr)) b1 b2 b3 b4 b5 b6 b7 (wz (p + 136))
                                  (wz (GS.gz_avail_out (comp_g2 (GS.gz_set_next xn (GS.gz_set_again ag g)))))
                                  (wz (-2)) (wz 2147483647) (wz 2147483648)
                                  (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) y24 y25 x26 x27 t3 t4 t5 t6)
                           F (wz CW.COMP_1f0) fc' None m' (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz fl) (wz rt)
                               (wz (GS.gz_avail_out g)) x12 x13 x14 x15 x16 x17 (wz (p + 136)) x19 (wz (-2))
                               (wz 2147483647) (wz 2147483648) (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616)))
                               x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz CW.COMP_13c) fc None mk (seg_rom DI.psegsS)).
  Proof.
    intros Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl rt g ext z ds b os q ni bi bsi ki kout frame mk dk F
           x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB XOWN DS DC DA DKE FR FRS STk REP GIH MD SZ DR ES EO LK EQ BO AOEQ OSZ SZB DINV GH0 CK
           GIN LKi C136 NIR CBUF CIN AVB LBS BYT INB FLR RTR NEED KWR K.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof RP as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
    destruct (comp_wcells mk (Lof dk LBL) p g z ds b os q kout REP MD SZ DR ES EO LK EQ)
      as (_ & _ & _ & _ & _ & _ & NXR & QOS & _ & _ & _).
    assert (ZL0 : 0 <= WM.zlen os) by (unfold WM.zlen; zlia).
    assert (AOR : 0 <= GS.gz_avail_out g < 2^31) by zlia.
    assert (SZP : 0 < GS.gz_size g < 2^31) by zlia.
    assert (SZR : 0 <= GS.gz_size g < 2^31) by zlia.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st0 mk _ LB LBL p g p RHk REP GIH ltac:(left; clear; zlia)).
      assert (H1 := comp_gzfp_below_r st0 mk _ LB LBL p g (p + 247) RHk REP GIH ltac:(left; clear; zlia)).
      clear - H0 H1. zlia. }
     
    pose proof GIH as (ND0 & HIN & INJ).
    assert (IBB : In bi (GS.gz_blks g)).
    { pose proof (GSP.in_owned_in g bi bsi GIN) as H. unfold GSP.gz_owned in H.
      destruct (GS.gz_blks g); [destruct H| right; exact H]. }
    destruct (HIN bi IBB) as (k1 & Lk1 & Ik1). rewrite LKi in Lk1. injection Lk1 as <-.
    assert (IKi : In ki (LB ++ LBL)) by (apply in_or_app; right; exact Ik1).
    destruct (GZ_RHEAP_BELOW st0 (LB ++ LBL) mk ki RHk IKi) as (KIA0 & KIS0 & KIB).
    assert (OBB : In b (GS.gz_blks g)).
    { pose proof (GSP.in_owned_out g b os EO) as H. unfold GSP.gz_owned in H.
      destruct (GS.gz_blks g); [destruct H| right; exact H]. }
    destruct (HIN b OBB) as (k2 & Lk2 & Ik2). rewrite LK in Lk2. injection Lk2 as <-.
    assert (IKo : In kout (LB ++ LBL)) by (apply in_or_app; right; exact Ik2).
    destruct (GZ_RHEAP_BELOW st0 (LB ++ LBL) mk kout RHk IKo) as (KOA0 & KOS0 & KOB).
    pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & nirep & no & ao0 & pad1 & pad2 & zr1
                       & zr2 & BS & _ & _ & _ & _ & _ & _ & _ & _ & _ & APT).
    pose proof (APT bi ki (GSP.in_owned_in g bi bsi GIN) LKi) as KAPi.
     
    assert (AGX : forall mx : mem, FR.wmono DI.psegsS mk mx ->
              (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 8 <= a < p + 16) ->
                 ~ (p + 76 <= a < p + 80) -> ~ (p + 160 <= a < p + 172) -> mx (wa a) = mk (wa a)) ->
              rw_cells DI.psegsS mx (p + 136) [C8 (wz ni)]
              /\ (forall q0, GS.gz_next_in g = GS.GpBuf q0 -> GS.gz_avail_in g <> 0 ->
                  bytes_at DI.psegsS mx ni (map (Z_to_bv 8) (WM.in_src g ext)))).
    { intros mx WMx AGm. split.
      - apply (GSP.rw_cells_agree DI.psegsS mk mx _ _ C136 WMx). intros a Ha. cbn [cells_size csize] in Ha.
        apply AGm; [first [clear - Ha PB HA1; lia| zlia]| apply XIN, XSB; first [clear - Ha; lia| zlia]|
                    first [clear - Ha; lia| zlia]| first [clear - Ha; lia| zlia]| first [clear - Ha; lia| zlia]].
      - intros q0 NQ Hn. destruct (CBUF q0 NQ) as (NIQ & QI & QIB).
        apply (bytes_at_agree DI.psegsS mk mx _ _ (INB q0 NQ Hn)). intros a Ha. rewrite length_map, LBS in Ha.
        rewrite NIQ in Ha.
        apply AGm; [first [clear - Ha QI QIB KIA0 KIB HA1 AVB; lia| zlia]|
                    exists ki; split; [exact IKi| first [clear - Ha QI QIB AVB; lia| zlia]]|
                    first [clear - Ha QI QIB AVB KAPi; destruct KAPi; lia| destruct KAPi; zlia]|
                    first [clear - Ha QI QIB AVB KAPi; destruct KAPi; lia| destruct KAPi; zlia]|
                    first [clear - Ha QI QIB AVB KAPi; destruct KAPi; lia| destruct KAPi; zlia]]. }
     
    assert (DKEEPg : forall (ao' : Z) (ds' : DeflateState.deflate_state) (zr : ZIface.ZRet), 0 <= ao' < 2^31 ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds
                (ZIface.mkZCall (WM.in_src g ext) ao' z) fl = (ds', zr) ->
              GS.gz_def_blks ds' = GS.gz_def_blks ds
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds').
    { intros ao' ds' zr AR DG.
      assert (ZC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.RefDeflateRel.zcall_ok
                     (ZIface.mkZCall (WM.in_src g ext) ao' z))
        by (apply (comp_zcall_ok z ds);
              [exact DINV| first [clear - AR; lia| zlia]| rewrite LBS; first [clear - AVB; zlia| zlia]| exact BYT]).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvFacts.defl_gm_keep z ds (WM.in_src g ext)
                  ao' fl ds' zr DINV GH0 CK ZC ltac:(zlia) DG) as (DV' & _ & _ & _ & DB & _).
      split; [exact DB|]. destruct DV' as (_ & _ & _ & _ & _ & _ & BK). exact BK. }
     
    assert (HEAD : forall Q' : machine_state -> Prop,
              (forall y12 : word,
                 evt DI.psegsS Q' (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz fl) (wz rt)
                                          (wz (GS.gz_avail_out g)) y12 x13 x14 x15 x16 x17 (wz (p + 136)) x19 (wz (-2))
                                          (wz 2147483647) (wz 2147483648)
                                          (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) x24 x25 x26 x27 x28 x29
                                          x30 x31)
                                   F (wz CW.COMP_154) fc None mk (seg_rom DI.psegsS))) ->
              evt DI.psegsS Q' (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz fl) (wz rt)
                                       (wz (GS.gz_avail_out g)) x12 x13 x14 x15 x16 x17 (wz (p + 136)) x19 (wz (-2))
                                       (wz 2147483647) (wz 2147483648)
                                       (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) x24 x25 x26 x27 x28 x29
                                       x30 x31)
                                F (wz CW.COMP_13c) fc None mk (seg_rom DI.psegsS))).
    { intros Q' K'.
      destruct (Z.eq_dec (GS.gz_avail_out g) 0) as [A0|A0].
      - pose proof (K' x12) as K0. rewrite A0 in K0 |- *. apply CW.comp_hdA. exact K0.
      - unfold dl_need in NEED. apply orb_true_iff in NEED. destruct NEED as [N1|N2].
        + apply Z.eqb_eq in N1. contradiction.
        + apply andb_true_iff in N2. destruct N2 as (N2 & N3).
          apply negb_true_iff in N2. apply Z.eqb_neq in N2. unfold WM.ZW_NO_FLUSH in N2.
          apply orb_true_iff in N3. destruct N3 as [N3|N3].
          * apply negb_true_iff in N3. apply Z.eqb_neq in N3. unfold WM.ZW_FINISH in N3.
            apply (CW.comp_hdW _ p (GS.gz_avail_out g) fl rt mk F fc);
              [first [clear - A0 AOR; lia| zlia]| first [clear - N2 FLR; lia| zlia]| exact N3| exact RTR| exact K'].
          * apply Z.eqb_eq in N3. unfold WM.ZW_STREAM_END in N3.
            destruct (Z.eq_dec fl 4) as [F4|F4].
            -- subst fl rt. apply (CW.comp_hdF _ p (GS.gz_avail_out g) mk F fc); [zlia| exact K'].
            -- apply (CW.comp_hdW _ p (GS.gz_avail_out g) fl rt mk F fc);
                 [first [clear - A0 AOR; lia| zlia]| first [clear - N2 FLR; lia| zlia]| exact F4| exact RTR| exact K']. }
    apply HEAD. intros y12.
     
    apply (comp_dl_wout Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p (GS.gz_avail_out g) g z ds b os q kout frame mk
             dk F x1 x5 x6 x7 (wz fl) (wz rt) y12 x13 x14 x15 x16 x17 (wz (p + 136)) x19 (wz (-2))
             (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) x24 x25 x26 x27 x28 x29 x30 x31);
      [exact PRE0| exact RP| exact XIN| exact XSB| exact DS| exact DC| exact DA| exact DKE| exact FR| exact FRS|
       exact STk| exact REP| exact GIH| exact MD| exact SZ| exact DR| exact ES| exact EO| exact LK| exact EQ| exact BO|
       reflexivity| zlia| |].
    -  
      intros xn ag gh' m3 d3 w1 w5 w6 w7 w10 w12 w13 w14 w15 w16 w17 w19 w24 w25 w28 w29 w30 w31 WR XNR GH DKE3 RP3 DS3
             DC3 DA3 FR3 ST3 WM3 REP3 AG3.
      specialize (K xn ag gh' d3).
      set (g1 := GS.gz_set_next xn (GS.gz_set_again ag g)) in *.
      assert (LD3 : Lof d3 LBL = Lof dk LBL).
      { assert (DB : DState.d_blocks d3 = DState.d_blocks dk).
        { rewrite DKE3, DKE. unfold ZK.zexit. destruct d0. reflexivity. }
        rewrite DB. reflexivity. }
      pose proof RP3 as ((MI3 & _ & _ & RH3 & _) & _).
      destruct (Z.eq_dec (GS.gz_avail_out g) 0) as [A0|A0].
      +  
        set (g2 := GS.gz_set_next 0 (GS.gz_set_next_out (GS.GpBuf 0) (GS.gz_set_avail_out (GS.gz_size g1) g1))).
        assert (G2E : comp_g2 g1 = g2).
        { unfold comp_g2, g2, g1. rewrite ao_na, A0. reflexivity. }
        rewrite G2E in K.
        destruct (comp_wcells m3 (Lof dk LBL) p g1 z ds b os q kout REP3 MD SZ DR ES EO LK EQ)
          as (C8w & _ & C56w & _ & C160w & C168w & _ & _ & _ & _ & _).
        destruct (comp_fields m3 (Lof dk LBL) p g1 REP3) as (C40w & _ & _ & RG1).
        rewrite A0.
        assert (WBR : 0 <= p /\ p + 248 <= 2^64 /\ 0 <= blk_addr kout < 2^64 /\ -2^31 <= GS.gz_size g < 2^31) by zlia.
        apply (CW.comp_bufR _ p (blk_addr kout) (GS.gz_size g) (wz (blk_addr kout + q)) (wz (GS.gz_avail_out g1))
                 (wz (blk_addr kout + GS.gz_next g1)) m3 F fc);
          [clear - WBR; lia| clear - WBR; lia| clear - WBR; lia| clear - WBR; lia| exact C56w| exact C40w| exact C160w|
           exact C168w| exact C8w| exact MI3|].
        intros m4 MU4 WM4 MI4 C1604 C1684 C84 C564 C404.
        assert (MU1 : FR.munch [(p + 8, p + 172)] m3 m4).
        { intros x Hx. apply MU4. cbn [FR.outside] in Hx |- *. destruct Hx as (Hx & _).
          split; [first [clear - Hx; lia| zlia]| split; [first [clear - Hx; lia| zlia]|
                                                         split; [first [clear - Hx; lia| zlia]| exact I]]]. }
        destruct (comp_hstore ra sp tp fc0 fc m0 st0 d0 LB LBL lo B X p frame m3 m4 d3 PRE0 RP3 XIN XSB
                    (proj1 PB) (proj2 PB) FR3 FRS ST3 MU1 WM4 MI4) as (RP4 & FR4 & ST4).
        assert (REP4 : GSP.gzrep DI.psegsS gz_defrep gz_infrep m4 (Lof dk LBL) p g2).
        { apply (comp_gzrep_bufr m3 m4 (Lof dk LBL) p g1 b os q kout z ds REP3 WM4 MD SZ ES EO LK EQ
                   (ranges_bufr g1 RG1)); [| exact C84| exact C1604| exact C1684].
          intros a Ha H8 H160.
          pose proof (comp_gzfp_below_r st0 mk _ LB LBL p g a RHk REP GIH Ha) as Hb.
          apply MU4. rewrite (LM.wa_unsigned a) by zlia. cbn [FR.outside].
          split; [first [clear - H8 H160; lia| zlia]| split; [first [clear - H8 H160; lia| zlia]|
                                                             split; [first [clear - H8 H160; lia| zlia]| exact I]]]. }
        assert (AG4 : forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 8 <= a < p + 16) ->
                  ~ (p + 76 <= a < p + 80) -> ~ (p + 160 <= a < p + 172) -> m4 (wa a) = mk (wa a)).
        { intros a H1 H2 H8 H76 H160. rewrite (MU4 (wa a)).
          - exact (AG3 a H1 H2 H76 H8).
          - rewrite (LM.wa_unsigned a) by zlia. cbn [FR.outside].
            split; [first [clear - H8 H160; lia| zlia]| split; [first [clear - H8 H160; lia| zlia]|
                                                               split; [first [clear - H8 H160; lia| zlia]| exact I]]]. }
        destruct (AGX m4 (FR.wmono_trans DI.psegsS _ _ _ WM3 WM4) AG4) as (C1364 & INB4).
        assert (E2 : GS.gz_size g = WM.zlen os - 0) by zlia.
        apply CW.comp_dcB.
        replace (wz (GS.gz_size g)) with (wz (GS.gz_avail_out g2)) by reflexivity.
        apply (comp_dcall_step2 Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl g2 ext z ds b os 0 ni bi bsi ki frame
                 m4 d3 F w1 w5 w6 w7 (wz (p + 136)) (wz fl) w12 w13 w14 w15 w16 w17 (wz (GS.gz_avail_out g2)) (wz (-2))
                 (wz 2147483647) (wz 2147483648) (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) w24 w25 x26 x27
                 w28 w29 w30 w31);
          [exact PRE0| exact RP4| exact XIN| exact XSB| | exact DS3| exact DC3| exact DA3| exact FR4| exact FRS|
           exact ST4| rewrite LD3; exact REP4| rewrite LD3; exact GIH| exact MD| exact SZ| exact ES| exact EO|
           reflexivity| exact E2| exact SZP| exact DINV| exact GH0| exact GIN| rewrite LD3; exact LKi|
           exact C1364| exact NIR| exact CBUF| exact CIN| exact AVB| exact LBS| exact BYT| exact INB4| exact FLR| | ].
        * intros b0 k0 a Hb Hn Lk Hr. rewrite LD3 in Lk. exact (XOWN b0 k0 a Hb Hn Lk Hr).
        * intros ds' zr DG. exact (DKEEPg (GS.gz_size g) ds' zr SZR DG).
        * intros ds' zr m' fc' t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6 DG RCR C0 OL OB' RP' FR' ST' WM' REP' C136'
                 C168'.
          rewrite LD3 in REP'.
          exact (K ds' zr m' fc' w24 w25 t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6 WR XNR GH DKE3 DS3 DC3 DA3 DG RCR C0
                   OL OB' RP' FR' ST'
                   (FR.wmono_trans DI.psegsS _ _ _ (FR.wmono_trans DI.psegsS _ _ _ WM3 WM4) WM') REP' C136' C168').
      +  
        assert (G2E : comp_g2 g1 = g1).
        { unfold comp_g2, g1. rewrite ao_na, (proj2 (Z.eqb_neq _ _) A0). reflexivity. }
        rewrite G2E in K.
        assert (AGm3 : forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 8 <= a < p + 16) ->
                  ~ (p + 76 <= a < p + 80) -> ~ (p + 160 <= a < p + 172) -> m3 (wa a) = mk (wa a))
          by (intros a H1 H2 H8 H76 H160; exact (AG3 a H1 H2 H76 H8)).
        destruct (AGX m3 WM3 AGm3) as (C1363 & INB3).
        assert (AOP : 0 < GS.gz_avail_out g < 2^31) by zlia.
        apply (CW.comp_bufK _ (GS.gz_avail_out g) m3 F fc); [zlia| exact A0|].
        apply CW.comp_dcB.
        replace (wz (GS.gz_avail_out g)) with (wz (GS.gz_avail_out g1)) by reflexivity.
        apply (comp_dcall_step2 Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl g1 ext z ds b os q ni bi bsi ki frame
                 m3 d3 F w1 w5 w6 w7 (wz (p + 136)) (wz fl) w12 w13 w14 w15 w16 w17 (wz (GS.gz_avail_out g1)) (wz (-2))
                 (wz 2147483647) (wz 2147483648) (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) w24 w25 x26 x27
                 w28 w29 w30 w31);
          [exact PRE0| exact RP3| exact XIN| exact XSB| | exact DS3| exact DC3| exact DA3| exact FR3| exact FRS|
           exact ST3| rewrite LD3; exact REP3| rewrite LD3; exact GIH| exact MD| exact SZ| exact ES| exact EO| exact EQ|
           exact AOEQ| exact AOP| exact DINV| exact GH0| exact GIN| rewrite LD3; exact LKi| exact C1363| exact NIR|
           exact CBUF| exact CIN| exact AVB| exact LBS| exact BYT| exact INB3| exact FLR| | ].
        * intros b0 k0 a Hb Hn Lk Hr. rewrite LD3 in Lk. exact (XOWN b0 k0 a Hb Hn Lk Hr).
        * intros ds' zr DG. exact (DKEEPg (GS.gz_avail_out g) ds' zr AOR DG).
        * intros ds' zr m' fc' t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6 DG RCR C0 OL OB' RP' FR' ST' WM' REP' C136'
                 C168'.
          rewrite LD3 in REP'.
          exact (K ds' zr m' fc' w24 w25 t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6 WR XNR GH DKE3 DS3 DC3 DA3 DG RCR C0
                   OL OB' RP' FR' ST' (FR.wmono_trans DI.psegsS _ _ _ WM3 WM') REP' C136' C168').
    -  
      intros k gh' m2 d2 w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 KR WR GH DKE2 RP2 DS2 DC2 DA2 FR2 ST2
             WM2 REP2 C762 AG2.
      exact (KWR k gh' m2 d2 w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 KR WR GH DKE2 RP2 DS2 DC2 DA2 FR2
               ST2 WM2 REP2 C762 AG2).
  Qed.

   
  Lemma comp_wz_mod : forall x y : Z, x mod 2^64 = y mod 2^64 -> wz x = wz y.
  Proof. intros x y H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. exact H. Qed.

   
  Lemma comp_in_src_dupd_at : forall g z' ds' o c a ext, GS.gz_next_in g = GS.GpAt a -> 0 <= c <= GS.gz_avail_in g ->
    WM.in_src (comp_dupd g z' ds' o c) (snd (WM.in_adv g ext c)) = skipn (Z.to_nat c) (WM.in_src g ext).
  Proof.
    intros g z' ds' o c a ext NA C. unfold WM.in_src. rewrite comp_dupd_next_in, NA. cbn [WM.ptr_add].
    rewrite comp_dupd_avail_in. unfold WM.in_adv. rewrite NA. cbn [snd]. unfold WM.zfirst, WM.zskip.
    rewrite skipn_firstn_comm. f_equal. lia.
  Qed.

   
  Lemma comp_cbuf_dupd : forall g z' ds' o c ia ni sz, comp_cbuf g ia ni sz -> 0 <= c <= GS.gz_avail_in g ->
    comp_cbuf (comp_dupd g z' ds' o c) ia (ni + c) sz.
  Proof.
    intros g z' ds' o c ia ni sz CB C q0 NQ. rewrite comp_dupd_next_in in NQ. rewrite comp_dupd_avail_in.
    destruct (GS.gz_next_in g) as [q|a] eqn:E; cbn [WM.ptr_add] in NQ; [injection NQ as <-| discriminate NQ].
    destruct (CB q E) as (NIQ & Q0 & QB). lia.
  Qed.

   
  Lemma comp_cin_dupd : forall m0 LBs SP tp X g ext z' ds' o c ni, comp_cin m0 LBs SP tp X g ext ni ->
    0 <= c <= GS.gz_avail_in g -> length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g) ->
    comp_cin m0 LBs SP tp X (comp_dupd g z' ds' o c) (snd (WM.in_adv g ext c)) (ni + c).
  Proof.
    intros m0 LBs SP tp X g ext z' ds' o c ni CI C LBS a' NQ.
    pose proof NQ as NQ0. rewrite comp_dupd_next_in in NQ0.
    destruct (GS.gz_next_in g) as [q|a] eqn:E; cbn [WM.ptr_add] in NQ0; [discriminate NQ0| injection NQ0 as <-].
    destruct (CI a E) as (NM & CASE & BYg). split; [| split].
    - rewrite Z.add_mod, NM, <- Z.add_mod by lia. reflexivity.
    - rewrite comp_dupd_avail_in.
      destruct CASE as [(Aa & A0)|(A0w & Ww & (P1 & P2) & WA & AW & AT & NIA & CL)].
      + left. split; lia.
      + right. exists A0w, Ww. split; [lia|]. split; [lia|]. split; [exact AW|].
        split; [lia|]. split; [lia|]. exact CL.
    - rewrite comp_dupd_avail_in. intros AN'.
      assert (AN : GS.gz_avail_in g <> 0) by lia.
      destruct (comp_cin_pos _ _ _ _ _ _ _ _ a CI E AN) as (NIA & A0P & A0T & BY & CL).
      rewrite (comp_in_src_dupd_at g z' ds' o c a ext E C). rewrite <- skipn_map_comm.
      replace (a + c) with (a + Z.of_nat (Z.to_nat c)) by lia.
      apply bytes_at_skip; [| exact BY].
      rewrite length_map, LBS. lia.
  Qed.

   
  Lemma comp_cin_null : forall m0 LBs SP tp X g ext ni,
    (forall a, GS.gz_next_in g = GS.GpAt a -> ni = 0 /\ a = 0 /\ GS.gz_avail_in g = 0) ->
    comp_cin m0 LBs SP tp X g ext ni.
  Proof.
    intros m0 LBs SP tp X g ext ni N a NQ. destruct (N a NQ) as (-> & -> & A0).
    split; [reflexivity|]. split; [left; split; [reflexivity| exact A0]| intros AN; contradiction].
  Qed.

   
  Lemma comp_ni_step : forall m0 LBs SP tp X g ext ia ni sz c, comp_cbuf g ia ni sz ->
    comp_cin m0 LBs SP tp X g ext ni -> 0 <= ni < 2^64 -> ia + sz < 2^64 -> 0 <= c <= GS.gz_avail_in g ->
    0 <= ni + c < 2^64.
  Proof.
    intros m0 LBs SP tp X g ext ia ni sz c CB CI NIR IS C.
    destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [A0|AN]; [lia|].
    destruct (GS.gz_next_in g) as [q|a] eqn:E.
    - destruct (CB q E) as (NIQ & Q0 & QB). lia.
    - destruct (comp_cin_pos _ _ _ _ _ _ _ _ a CI E AN) as (NIA & A0P & A0T & _). lia.
  Qed.

  

  Definition comp_xfacts (m : mem) (p : Z) (g0 g' : GS.gzst) (ext' : list Z) (bi : N) (bsi : list Z) (ki : block)
    (b : N) : Prop :=
    comp_winv g' ext' /\ GS.gz_blks g' = GS.gz_blks g0 /\ GS.gz_in g' = Some (bi, bsi)
    /\ (exists os', GS.gz_out g' = Some (b, os'))
    /\ (exists ni', rw_cells DI.psegsS m (p + 136) [C8 (wz ni')] /\ comp_cbuf g' (blk_addr ki) ni' (blk_size ki)
                    /\ (forall a, GS.gz_next_in g' = GS.GpAt a -> ni' mod 2^64 = a mod 2^64))
    /\ (forall q0, GS.gz_next_in g0 = GS.GpBuf q0 -> exists q', GS.gz_next_in g' = GS.GpBuf q').
  Lemma comp_xfacts_trans : forall m p g0 g3 g' ext' bi bsi ki b,
    comp_xfacts m p g3 g' ext' bi bsi ki b -> GS.gz_blks g3 = GS.gz_blks g0 ->
    (forall q0, GS.gz_next_in g0 = GS.GpBuf q0 -> exists q3, GS.gz_next_in g3 = GS.GpBuf q3) ->
    comp_xfacts m p g0 g' ext' bi bsi ki b.
  Proof.
    intros m p g0 g3 g' ext' bi bsi ki b (W & BL & EI & EO & QX & GP) E NE.
    split; [exact W|]. split; [exact (eq_trans BL E)|]. split; [exact EI|]. split; [exact EO|]. split; [exact QX|].
    intros q0 H0. destruct (NE q0 H0) as (q3 & H3). exact (GP q3 H3).
  Qed.

  

  Lemma comp_dloopd :
    forall (n : nat) (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState)
           (d0 : DS) (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p fl rt : Z) (g : GS.gzst) (ext : list Z)
           (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q ni : Z) (bi : N)
           (bsi : list Z) (ki kout : block) (frame : list cell) (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      (forall b0 k a, In b0 (GSP.gz_owned g) -> (forall s0, GS.gz_in g <> Some (b0, s0)) -> Lof dk LBL b0 = Some k ->
         blk_addr k <= a < blk_addr k + blk_size k ->
         X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 -> dk = ZK.zexit (ghost_of dk) d0 ->
      rw_cells DI.psegsS mk (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS mk lo (bv_unsigned sp + -96) ->
      GSP.gzrep DI.psegsS gz_defrep gz_infrep mk (Lof dk LBL) p g -> GSP.gz_in_heap (Lof dk LBL) g LBL ->
      comp_winv g ext ->
      GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> Lof dk LBL b = Some kout ->
      GS.gz_next_out g = GS.GpBuf q ->
      GS.gz_in g = Some (bi, bsi) -> Lof dk LBL bi = Some ki ->
      rw_cells DI.psegsS mk (p + 136) [C8 (wz ni)] -> 0 <= ni < 2^64 ->
      comp_cbuf g (blk_addr ki) ni (blk_size ki) -> comp_cin m0 LB (bv_unsigned sp) tp X g ext ni ->
      0 <= fl <= 5 -> -2^31 <= rt < 2^31 -> comp_fl_endsx fl n g ext = true ->
      (forall (g' : GS.gzst) (ext' : list Z) (gh' : ZH.zgS) (d' : DS) (m3 m' : mem) (fc' : bv 32)
              (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31 : word),
         WM.dloop (ZH.hooksS ZHooksD.G0) n g ext fl rt (ghost_of dk) = Prog.MRet ((WM.CoOk, g', ext'), gh') ->
         gh' = ghost_of d' -> d' = ZK.zexit (ghost_of d') d0 ->
         DState.d_sched32 d' = DState.d_sched32 d0 -> DState.d_cfg d' = DState.d_cfg d0 ->
         DState.d_alloc_n d' = DState.d_alloc_n d0 ->
         cpost sp tp LB LBL X lo m0 st0 d' m' LBL fc' B ->
         rw_cells DI.psegsS m' (bv_unsigned sp + -96) frame -> stk DI.psegsS m' lo (bv_unsigned sp + -96) ->
         FR.wmono DI.psegsS mk m3 -> FR.wmono DI.psegsS m3 m' ->
         GSP.gzrep DI.psegsS gz_defrep gz_infrep m3 (Lof dk LBL) p g' ->
         comp_xfacts m3 p g g' ext' bi bsi ki b ->
         FR.munch [(p + 104, p + 108)] m3 m' ->
         (fl = 4 -> rw_cells DI.psegsS m' (p + 104) [C4 (wz 1)]) -> (fl <> 4 -> m' = m3) ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz fl) y10 y11 y12 y13 y14 y15
                                  y16 y17 (wz 0) y19 (wz (-2)) (wz 2147483647) (wz 2147483648)
                                  (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) y24 y25 x26 x27 y28 y29 y30 y31)
                           F (wz CW.COMP_28c) fc' None m' (seg_rom DI.psegsS))) ->
      (forall (rt' : Z) (g' : GS.gzst) (ext' : list Z) (gh' : ZH.zgS) (d2 : DS) (m2 : mem) (fc2 : bv 32)
              (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30 y31 : word),
         WM.dloop (ZH.hooksS ZHooksD.G0) n g ext fl rt (ghost_of dk) = Prog.MRet ((WM.CoWrite rt', g', ext'), gh') ->
         -2^31 <= rt' < 2^31 ->
         gh' = ghost_of d2 -> d2 = ZK.zexit (ghost_of d2) d0 ->
         DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
         DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc2 B ->
         rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> stk DI.psegsS m2 lo (bv_unsigned sp + -96) ->
         FR.wmono DI.psegsS mk m2 ->
         GSP.gzrep DI.psegsS gz_defrep gz_infrep m2 (Lof dk LBL) p g' ->
         comp_xfacts m2 p g g' ext' bi bsi ki b ->
         rw_cells DI.psegsS m2 (p + 76) [C4 (wz 0)] ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz fl) (wz (-1)) y11 y12 y13 y14
                                  y15 y16 y17 (wz (p + 136)) (wz (bv_unsigned tp + -164)) (wz (-2)) (wz 2147483647)
                                  (wz 2147483648) (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) (wz rt') y25
                                  x26 x27 y28 y29 y30 y31)
                           F (wz CW.COMP_238) fc2 None m2 (seg_rom DI.psegsS))) ->
      (forall (g' : GS.gzst) (ext' : list Z) (gh' : ZH.zgS) (d' : DS) (m' : mem) (fc' : bv 32)
              (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31 : word),
         WM.dloop (ZH.hooksS ZHooksD.G0) n g ext fl rt (ghost_of dk) = Prog.MRet ((WM.CoCorrupt, g', ext'), gh') ->
         gh' = ghost_of d' -> d' = ZK.zexit (ghost_of d') d0 ->
         DState.d_sched32 d' = DState.d_sched32 d0 -> DState.d_cfg d' = DState.d_cfg d0 ->
         DState.d_alloc_n d' = DState.d_alloc_n d0 ->
         cpost sp tp LB LBL X lo m0 st0 d' m' LBL fc' B ->
         rw_cells DI.psegsS m' (bv_unsigned sp + -96) frame -> stk DI.psegsS m' lo (bv_unsigned sp + -96) ->
         FR.wmono DI.psegsS mk m' ->
         GSP.gzrep DI.psegsS gz_defrep gz_infrep m' (Lof dk LBL) p g' ->
         comp_xfacts m' p g g' ext' bi bsi ki b ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz fl) (wz (-2)) y11 y12 y13 y14
                                  y15 y16 y17 (wz (p + 136)) y19 (wz (-2)) (wz 2147483647) (wz 2147483648)
                                  (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) y24 y25 x26 x27 y28 y29 y30 y31)
                           F (wz CW.COMP_2c4) fc' None m' (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz fl) (wz rt)
                               (wz (GS.gz_avail_out g)) x12 x13 x14 x15 x16 x17 (wz (p + 136)) x19 (wz (-2))
                               (wz 2147483647) (wz 2147483648) (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616)))
                               x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz CW.COMP_13c) fc None mk (seg_rom DI.psegsS)).
  Proof.
    intros n. induction n as [|f IH];
      intros Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl rt g ext z ds b os q ni bi bsi ki kout frame mk dk F
             x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31
             PRE0 RP XIN XSB XOWN DS DC DA DKE FR FRS STk REP GIH WV ES EO LK EQ GIN LKi C136 NIR CBUF CIN FLR RTR
             ENDS KOK KWR KCOR;
      [cbn [comp_fl_endsx] in ENDS; discriminate ENDS|].
    pose proof WV as (MD & SZ & SW & DR & W2 & (z0 & ds0 & ES0 & DINV & GH0 & CK) &
                      (b0 & os0 & q0 & EO0 & LO & BO & EQ0 & NX & QS & AO) &
                      (bi0 & bsi0 & EI0 & LI & BI & AI & NQ0) & LBS).
    rewrite ES in ES0. injection ES0 as <- <-.
    rewrite EO in EO0. injection EO0 as <- <-.
    rewrite EQ in EQ0. injection EQ0 as <-.
    rewrite GIN in EI0. injection EI0 as <- <-.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof RP as ((MIk & STkk & RAk & RHk & _) & _).
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st0 mk _ LB LBL p g p RHk REP GIH ltac:(left; clear; zlia)).
      assert (H1 := comp_gzfp_below_r st0 mk _ LB LBL p g (p + 247) RHk REP GIH ltac:(left; clear; zlia)).
      clear - H0 H1. zlia. }
    assert (ZL0 : 0 <= WM.zlen os) by (unfold WM.zlen; zlia).
    assert (AOEQ : GS.gz_avail_out g = WM.zlen os - q) by zlia.
    assert (SZB : GS.gz_size g < 2^31) by zlia.
    assert (AVB : 0 <= GS.gz_avail_in g < 2^31) by zlia.
    assert (BYT : Forall (fun x => 0 <= x < 256) (WM.in_src g ext)) by exact (comp_winv_src_bytes g ext WV).
    assert (INB : forall q1, GS.gz_next_in g = GS.GpBuf q1 -> GS.gz_avail_in g <> 0 ->
                  bytes_at DI.psegsS mk ni (map (Z_to_bv 8) (WM.in_src g ext))).
    { intros q1 NIQ Hn. destruct (CBUF q1 NIQ) as (NIE & _ & _). rewrite NIE.
      exact (comp_inb mk _ p g ext bi bsi q1 ki REP SZ NIQ GIN LKi Hn). }
     
    assert (KIB : blk_addr ki + blk_size ki < 2^64).
    { pose proof GIH as (_ & HIN0 & _).
      assert (IBB : In bi (GS.gz_blks g)).
      { pose proof (GSP.in_owned_in g bi bsi GIN) as H. unfold GSP.gz_owned in H.
        destruct (GS.gz_blks g); [destruct H| right; exact H]. }
      destruct (HIN0 bi IBB) as (k1 & Lk1 & Ik1). rewrite LKi in Lk1. injection Lk1 as <-.
      destruct (GZ_RHEAP_BELOW st0 (LB ++ LBL) mk ki RHk ltac:(apply in_or_app; right; exact Ik1)) as (_ & _ & KB).
      clear - KB HA1. lia. }
     
    assert (AFTER : forall (x y : Z) (gh' : ZH.zgS) (d3 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
                      (ds' : DeflateState.deflate_state) (zr : ZIface.ZRet)
                      (m' : mem) (fc' : bv 32) (y24 y25 t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6 : word),
              WM.dloop (ZH.hooksS ZHooksD.G0) (S f) g ext fl rt (ghost_of dk) =
                dl_defl f (GS.gz_set_next x (GS.gz_set_again y g)) ext fl gh' ->
              GS.gz_next g <= x <= q ->
              gh' = ghost_of d3 -> d3 = ZK.zexit (ghost_of d3) d0 ->
              DState.d_sched32 d3 = DState.d_sched32 d0 -> DState.d_cfg d3 = DState.d_cfg d0 ->
              DState.d_alloc_n d3 = DState.d_alloc_n d0 ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds
                (ZIface.mkZCall (WM.in_src (comp_g2 (GS.gz_set_next x (GS.gz_set_again y g))) ext)
                   (GS.gz_avail_out (comp_g2 (GS.gz_set_next x (GS.gz_set_again y g)))) z) fl = (ds', zr) ->
              -2^31 <= ZIface.zr_rc zr < 2^31 ->
              0 <= ZIface.zr_consumed zr <= GS.gz_avail_in (comp_g2 (GS.gz_set_next x (GS.gz_set_again y g))) ->
              WM.zlen (ZIface.zr_output zr) <= GS.gz_avail_out (comp_g2 (GS.gz_set_next x (GS.gz_set_again y g))) ->
              Forall (fun x => 0 <= x < 256) (ZIface.zr_output zr) ->
              cpost sp tp LB LBL X lo m0 st0 d3 m' LBL fc' B ->
              rw_cells DI.psegsS m' (bv_unsigned sp + -96) frame -> stk DI.psegsS m' lo (bv_unsigned sp + -96) ->
              FR.wmono DI.psegsS mk m' ->
              GSP.gzrep DI.psegsS gz_defrep gz_infrep m' (Lof dk LBL) p
                (comp_dupd (comp_g2 (GS.gz_set_next x (GS.gz_set_again y g))) (ZIface.zr_strm zr) ds'
                   (ZIface.zr_output zr) (ZIface.zr_consumed zr)) ->
              rw_cells DI.psegsS m' (p + 136) [C8 (wz (ni + ZIface.zr_consumed zr))] ->
              rw_cells DI.psegsS m' (p + 168)
                [C4 (wz (GS.gz_avail_out (comp_g2 (GS.gz_set_next x (GS.gz_set_again y g)))
                         - WM.zlen (ZIface.zr_output zr)))] ->
              evt DI.psegsS Q (MS (mkR (wz CW.COMP_1f0) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz fl)
                                       (wz (ZIface.zr_rc zr)) c1 c2 c3 c4 c5 c6 c7 (wz (p + 136))
                                       (wz (GS.gz_avail_out (comp_g2 (GS.gz_set_next x (GS.gz_set_again y g)))))
                                       (wz (-2)) (wz 2147483647) (wz 2147483648)
                                       (wz (Z.b2z (0 <? (fl + -4) mod 18446744073709551616))) y24 y25 x26 x27 t3 t4 t5
                                       t6)
                                F (wz CW.COMP_1f0) fc' None m' (seg_rom DI.psegsS))).
    { intros x y gh' d3 ds' zr m' fc' y24 y25 t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6 MODEL XR GH DKE3 DS3 DC3 DA3
             DG RCR C0 OL OB RP' FR' ST' WM' REP' C136' C168'.
      assert (LD3 : Lof d3 LBL = Lof dk LBL).
      { assert (DB : DState.d_blocks d3 = DState.d_blocks dk).
        { rewrite DKE3, DKE. unfold ZK.zexit. destruct d0. reflexivity. }
        rewrite DB. reflexivity. }
      set (g2 := comp_g2 (GS.gz_set_next x (GS.gz_set_again y g))) in *.
      set (c := ZIface.zr_consumed zr) in *. set (o := ZIface.zr_output zr) in *.
      set (x' := if GS.gz_avail_out g =? 0 then 0 else x).
      assert (G2N : g2 = GS.gz_set_next x' (GS.gz_set_again y (comp_g2 g))) by exact (comp_g2_na g x y).
      destruct (comp_g2_eqs g) as (ESg & EOg & NQg & EIg & AIg & SZg & MDg & DRg & BLg).
      assert (ES2 : GS.gz_strm g2 = GS.GzDef z ds) by (rewrite G2N; exact (eq_trans ESg ES)).
      assert (EO2 : GS.gz_out g2 = Some (b, os)) by (rewrite G2N; exact (eq_trans EOg EO)).
      assert (NQ2e : GS.gz_next_in g2 = GS.gz_next_in g) by (rewrite G2N; exact NQg).
      assert (EI2 : GS.gz_in g2 = Some (bi, bsi)) by (rewrite G2N; exact (eq_trans EIg GIN)).
      assert (AI2 : GS.gz_avail_in g2 = GS.gz_avail_in g) by (rewrite G2N; exact AIg).
      assert (CB2 : comp_cbuf g2 (blk_addr ki) ni (blk_size ki)) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_cbuf; rewrite NQ2e, AI2; exact CBUF).
      assert (CI2 : comp_cin m0 LB (bv_unsigned sp) tp X g2 ext ni).
      { apply (comp_cin_eq m0 LB (bv_unsigned sp) tp X g g2 ext ni NQ2e AI2); [| exact CIN].
        unfold WM.in_src. rewrite NQ2e, AI2, EI2, GIN. reflexivity. }
      assert (BL2 : GS.gz_blks g2 = GS.gz_blks g) by (rewrite G2N; exact BLg).
      set (q2 := if GS.gz_avail_out g =? 0 then 0 else q).
      assert (EQ2 : GS.gz_next_out g2 = GS.GpBuf q2) by (rewrite G2N; exact (comp_g2_nout g q EQ)).
      assert (AO2 : GS.gz_avail_out g2 = (if GS.gz_avail_out g =? 0 then GS.gz_size g else GS.gz_avail_out g))
        by (rewrite G2N; exact (comp_g2_ao g)).
      assert (WV2 : comp_winv g2 ext).
      { rewrite G2N. apply comp_winv_na; [exact (comp_g2_winv g ext WV)|].
        intros b' os' q' EO' EQ'. rewrite EOg, EO in EO'. injection EO' as <- <-.
        rewrite (comp_g2_nout g q EQ) in EQ'. injection EQ' as <-. rewrite comp_g2_nx. unfold x'.
        destruct (GS.gz_avail_out g =? 0); first [clear - XR; lia| zlia]. }
      pose proof WV2 as (_ & _ & _ & _ & _ & _ & _ & _ & LBS2).
      assert (AOB2 : 0 <= GS.gz_avail_out g2 < 2^31)
        by (rewrite AO2; destruct (GS.gz_avail_out g =? 0); first [clear - SZB LO ZL0 AO NX QS; lia| zlia]).
      assert (OL0 : 0 <= WM.zlen o) by (unfold WM.zlen; zlia).
       
      set (g3 := comp_dupd g2 (ZIface.zr_strm zr) ds' o c) in *.
      set (e3 := snd (WM.in_adv g2 ext c)) in *.
      assert (DSTEP : WM.defl_step g2 ext fl = (g3, e3, ZIface.zr_rc zr, WM.zlen o)).
      { rewrite (defl_step_dupd g2 ext fl z ds ES2). rewrite DG. reflexivity. }
      assert (MODEL' : WM.dloop (ZH.hooksS ZHooksD.G0) (S f) g ext fl rt (ghost_of dk) =
                (if ZIface.zr_rc zr =? WM.ZW_STREAM_ERROR then Prog.MRet ((WM.CoCorrupt, g3, e3), gh')
                 else if WM.zlen o =? 0 then Prog.MRet ((WM.CoOk, g3, e3), gh')
                 else WM.dloop (ZH.hooksS ZHooksD.G0) f g3 e3 fl (ZIface.zr_rc zr) gh')).
      { rewrite MODEL. unfold dl_defl.
        replace (comp_g2 (GS.gz_set_next x (GS.gz_set_again y g))) with g2 by reflexivity.
        rewrite DSTEP. reflexivity. }
      assert (ENDS3 : ZIface.zr_rc zr <> WM.ZW_STREAM_ERROR -> WM.zlen o <> 0 -> comp_fl_endsx fl f g3 e3 = true).
      { intros RN MN.
        assert (E0 : (let '(g'', e'', rc0, mk0) := WM.defl_step (comp_g2 g) ext fl in
                      if (rc0 =? WM.ZW_STREAM_ERROR) || (mk0 =? 0) then true else comp_fl_endsx fl f g'' e'') = true)
          by exact ENDS.
        rewrite G2N, defl_step_na in DSTEP.
        revert E0 DSTEP. destruct (WM.defl_step (comp_g2 g) ext fl) as [[[h e] rc0] mk0]. intros E0 DSTEP.
        cbv beta iota in E0.
        assert (H3 : GS.gz_set_next x' (GS.gz_set_again y h) = g3) by exact (f_equal (fun t => fst (fst (fst t))) DSTEP).
        assert (He : e = e3) by exact (f_equal (fun t => snd (fst (fst t))) DSTEP).
        assert (Hrc : rc0 = ZIface.zr_rc zr) by exact (f_equal (fun t => snd (fst t)) DSTEP).
        assert (Hmk : mk0 = WM.zlen o) by exact (f_equal snd DSTEP).
        subst rc0 mk0.
        replace ((ZIface.zr_rc zr =? WM.ZW_STREAM_ERROR) || (WM.zlen o =? 0)) with false in E0
          by (symmetry; apply orb_false_iff; split; apply Z.eqb_neq; assumption).
        rewrite <- H3, <- He, comp_fl_endsx_na. exact E0. }
       
      assert (DBLK : GS.gz_def_blks ds' = GS.gz_def_blks ds).
      { assert (ZC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.RefDeflateRel.zcall_ok
                       (ZIface.mkZCall (WM.in_src g2 ext) (GS.gz_avail_out g2) z)).
        { apply (comp_zcall_ok z ds);
            [exact DINV| first [clear - AOB2; lia| zlia]| rewrite LBS2, AI2; first [clear - AVB; zlia| zlia]|
             exact (comp_winv_src_bytes g2 ext WV2)]. }
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvFacts.defl_gm_keep z ds (WM.in_src g2 ext)
                    (GS.gz_avail_out g2) fl ds' zr DINV GH0 CK ZC ltac:(zlia) DG) as (_ & _ & _ & _ & DB & _).
        exact DB. }
      assert (BL3 : GS.gz_blks g3 = GS.gz_blks g)
        by exact (eq_trans (comp_dupd_blks2 g2 z (ZIface.zr_strm zr) ds ds' o c b os ES2 EO2 DBLK) BL2).
      pose proof (comp_winv_dupd g2 ext fl z ds ds' zr WV2 ES2 DG ltac:(zlia) C0 OL OB) as WV3.
      assert (CB3 : comp_cbuf g3 (blk_addr ki) (ni + c) (blk_size ki))
        by exact (comp_cbuf_dupd g2 _ ds' o c _ ni _ CB2 C0).
      assert (CI3 : comp_cin m0 LB (bv_unsigned sp) tp X g3 e3 (ni + c))
        by exact (comp_cin_dupd m0 LB _ tp X g2 ext _ ds' o c ni CI2 C0 LBS2).
      assert (NIR3 : 0 <= ni + c < 2^64)
        by exact (comp_ni_step m0 LB _ tp X g2 ext (blk_addr ki) ni (blk_size ki) c CB2 CI2 NIR KIB C0).
      assert (NE3 : forall q0, GS.gz_next_in g = GS.GpBuf q0 -> exists q3, GS.gz_next_in g3 = GS.GpBuf q3).
      { intros q0 H0. exists (q0 + c). unfold g3. rewrite comp_dupd_next_in, NQ2e, H0. reflexivity. }
      assert (EI3 : GS.gz_in g3 = Some (bi, bsi)).
      { unfold g3, comp_dupd. rewrite (in_adv_fst g2 [] c). exact EI2. }
      assert (AI3 : GS.gz_avail_in g3 = GS.gz_avail_in g - c).
      { unfold g3, comp_dupd. rewrite (in_adv_fst g2 [] c).
        cbn [GS.gz_avail_in GS.gz_set_strm GS.gz_set_out GS.gz_set_next_out GS.gz_set_avail_out GS.gz_set_avail_in
             GS.gz_set_next_in].
        rewrite AI2. reflexivity. }
      assert (EO3 : GS.gz_out g3 = Some (b, WM.splice os q2 o)).
      { unfold g3, comp_dupd. rewrite (in_adv_fst g2 [] c).
        cbn [GS.gz_out GS.gz_set_strm GS.gz_set_out GS.gz_set_next_out GS.gz_set_avail_out GS.gz_set_avail_in
             GS.gz_set_next_in GS.gz_next_out].
        rewrite EO2, EQ2. reflexivity. }
      assert (XF3 : comp_xfacts m' p g g3 e3 bi bsi ki b).
      { unfold comp_xfacts.
        split; [exact WV3| split; [exact BL3| split; [exact EI3| split; [exists (WM.splice os q2 o); exact EO3|]]]].
        split; [| exact NE3].
        exists (ni + c). split; [exact C136'| split; [exact CB3| intros a NQ; exact (proj1 (CI3 a NQ))]]. }
       
      pose proof RP' as ((MI' & _) & _).
      destruct (comp_cell104 m' (Lof dk LBL) p g3 REP') as (c104 & C104).
      assert (WDA : 0 <= p /\ p + 248 <= 2^64 /\ -2^31 <= GS.gz_avail_out g2 < 2^31 /\ 0 <= WM.zlen o <= GS.gz_avail_out g2)
        by zlia.
      apply (CW.comp_dl_after Q p fl (ZIface.zr_rc zr) (GS.gz_avail_out g2) (WM.zlen o) c104 m' F fc');
        [clear - WDA; lia| clear - WDA; lia| exact RCR| clear - WDA; lia| clear - WDA; lia| exact FLR| exact C168'|
         exact C104| exact MI'| | | ].
      -  
        intros RC.
        apply (KCOR g3 e3 gh' d3 m' fc' (wz CW.COMP_1f0) t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 (wz (GS.gz_avail_out g2)) y24 y25
                 t3 t4 t5 t6);
          [| exact GH| exact DKE3| exact DS3| exact DC3| exact DA3| exact RP'| exact FR'| exact ST'| exact WM'|
           exact REP'| exact XF3].
        rewrite MODEL'.
        replace (ZIface.zr_rc zr =? WM.ZW_STREAM_ERROR) with true
          by (symmetry; apply Z.eqb_eq; unfold WM.ZW_STREAM_ERROR; exact RC).
        reflexivity.
      -  
        intros RN MN.
        assert (RN' : ZIface.zr_rc zr <> WM.ZW_STREAM_ERROR) by (unfold WM.ZW_STREAM_ERROR; exact RN).
        assert (MODEL3 : WM.dloop (ZH.hooksS ZHooksD.G0) (S f) g ext fl rt (ghost_of dk) =
                  WM.dloop (ZH.hooksS ZHooksD.G0) f g3 e3 fl (ZIface.zr_rc zr) (ghost_of d3)).
        { rewrite MODEL'.
          replace (ZIface.zr_rc zr =? WM.ZW_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact RN').
          replace (WM.zlen o =? 0) with false by (symmetry; apply Z.eqb_neq; exact MN).
          rewrite GH. reflexivity. }
        assert (AO3 : GS.gz_avail_out g3 = GS.gz_avail_out g2 - WM.zlen o).
        { unfold g3, comp_dupd. rewrite (in_adv_fst g2 [] c). reflexivity. }
        rewrite <- AO3.
        assert (EQ3 : GS.gz_next_out g3 = GS.GpBuf (q2 + WM.zlen o)).
        { unfold g3, comp_dupd. rewrite (in_adv_fst g2 [] c).
          cbn [GS.gz_next_out GS.gz_set_strm GS.gz_set_out GS.gz_set_next_out GS.gz_set_avail_out GS.gz_set_avail_in
               GS.gz_set_next_in].
          rewrite EQ2. reflexivity. }
        apply (IH Q ra sp gp tp fc0 fc' m0 st0 d0 LB LBL lo B X p fl (ZIface.zr_rc zr) g3 e3 (ZIface.zr_strm zr) ds' b
                 (WM.splice os q2 o) (q2 + WM.zlen o) (ni + c) bi bsi ki kout frame m' d3 F
                 (wz CW.COMP_1f0) t0 t1 t2 c2 c3 c4 c5 c6 c7 (wz (GS.gz_avail_out g2)) y24 y25 x26 x27 t3 t4 t5 t6);
          [exact PRE0| exact RP'| exact XIN| exact XSB| | exact DS3| exact DC3| exact DA3| exact DKE3| exact FR'|
           exact FRS| exact ST'| rewrite LD3; exact REP'| rewrite LD3; exact (comp_in_heap_blks _ g g3 LBL BL3 GIH)|
           exact WV3| reflexivity| exact EO3| rewrite LD3; exact LK| exact EQ3| exact EI3| rewrite LD3; exact LKi|
           exact C136'| exact NIR3| exact CB3| exact CI3| exact FLR| exact RCR| exact (ENDS3 RN' MN)| | | ].
        + intros b0 k0 a Hb Hn Lk Hr. unfold GSP.gz_owned in Hb. rewrite BL3 in Hb. rewrite LD3 in Lk.
          exact (XOWN b0 k0 a Hb (fun s0 E0 => Hn s0 (eq_trans (eq_trans EI3 (eq_sym GIN)) E0)) Lk Hr).
        + intros g' ext' gh'' d' m3 m'' fc'' w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w19 w24 w25 w28 w29 w30 w31
                 EQd GH' DKE' DS' DC' DA' RP'' FR'' ST'' WMa WMb REPa XFa MUa F4a F4b.
          apply (KOK g' ext' gh'' d' m3 m'' fc'' w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w19 w24 w25 w28 w29 w30 w31);
            [rewrite MODEL3; exact EQd| exact GH'| exact DKE'| exact DS'| exact DC'| exact DA'| exact RP''| exact FR''|
             exact ST''| exact (FR.wmono_trans DI.psegsS _ _ _ WM' WMa)| exact WMb| rewrite <- LD3; exact REPa|
             exact (comp_xfacts_trans _ _ g _ _ _ _ _ _ _ XFa BL3 NE3)| exact MUa| exact F4a| exact F4b].
        + intros rt' g' ext' gh'' d2 m2 fc2 w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w25 w28 w29 w30 w31
                 EQd RTR' GH' DKE' DS' DC' DA' RP'' FR'' ST'' WMa REPa XFa C76a.
          apply (KWR rt' g' ext' gh'' d2 m2 fc2 w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w25 w28 w29 w30 w31);
            [rewrite MODEL3; exact EQd| exact RTR'| exact GH'| exact DKE'| exact DS'| exact DC'| exact DA'| exact RP''|
             exact FR''| exact ST''| exact (FR.wmono_trans DI.psegsS _ _ _ WM' WMa)| rewrite <- LD3; exact REPa|
             exact (comp_xfacts_trans _ _ g _ _ _ _ _ _ _ XFa BL3 NE3)| exact C76a].
        + intros g' ext' gh'' d' m'' fc'' w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w19 w24 w25 w28 w29 w30 w31
                 EQd GH' DKE' DS' DC' DA' RP'' FR'' ST'' WMa REPa XFa.
          apply (KCOR g' ext' gh'' d' m'' fc'' w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w19 w24 w25 w28 w29 w30 w31);
            [rewrite MODEL3; exact EQd| exact GH'| exact DKE'| exact DS'| exact DC'| exact DA'| exact RP''| exact FR''|
             exact ST''| exact (FR.wmono_trans DI.psegsS _ _ _ WM' WMa)| rewrite <- LD3; exact REPa|
             exact (comp_xfacts_trans _ _ g _ _ _ _ _ _ _ XFa BL3 NE3)].
      -  
        intros RN MN m'' y10 MU'' WM'' MI'' F4a F4b C168''.
        assert (MU1 : FR.munch [(p + 8, p + 172)] m' m'').
        { intros w Hw. apply MU''. cbn [FR.outside] in Hw |- *. destruct Hw as (Hw & _).
          split; [first [clear - Hw; lia| zlia]| exact I]. }
        destruct (comp_hstore ra sp tp fc0 fc' m0 st0 d0 LB LBL lo B X p frame m' m'' d3 PRE0 RP' XIN XSB
                    (proj1 PB) (proj2 PB) FR' FRS ST' MU1 WM'' MI'') as (RP'' & FR'' & ST'').
        apply (KOK g3 e3 gh' d3 m' m'' fc' (wz CW.COMP_1f0) t0 t1 t2 y10 (wz (GS.gz_avail_out g2)) c2 c3 c4 c5 c6 c7
                 (wz (GS.gz_avail_out g2)) y24 y25 t3 t4 t5 t6);
          [| exact GH| exact DKE3| exact DS3| exact DC3| exact DA3| exact RP''| exact FR''| exact ST''| exact WM'|
           exact WM''| exact REP'| exact XF3| exact MU''| exact F4a| exact F4b].
        rewrite MODEL'.
        replace (ZIface.zr_rc zr =? WM.ZW_STREAM_ERROR) with false
          by (symmetry; apply Z.eqb_neq; unfold WM.ZW_STREAM_ERROR; exact RN).
        replace (WM.zlen o =? 0) with true by (symmetry; apply Z.eqb_eq; exact MN).
        reflexivity. }
     
    destruct (dl_need g fl rt) eqn:NEED.
    - apply (comp_dl_iter_wr Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl rt g ext z ds b os q ni bi bsi ki kout
               frame mk dk F x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact PRE0| exact RP| exact XIN| exact XSB| exact XOWN| exact DS| exact DC| exact DA| exact DKE| exact FR|
         exact FRS| exact STk| exact REP| exact GIH| exact MD| exact SZ| exact DR| exact ES| exact EO| exact LK| exact EQ|
         exact BO| exact AOEQ| exact LO| exact SZB| exact DINV| exact GH0| exact CK| exact GIN| exact LKi|
         exact C136| exact NIR| exact CBUF| exact CIN| exact AVB| exact LBS| exact BYT| exact INB| exact FLR| exact RTR|
         exact NEED| |].
      +  
        intros k gh' m2 d2 w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 KR WR GH DKE2 RP2 DS2 DC2 DA2 FR2 ST2
               WM2 REP2 C762 AG2.
        apply (KWR rt (GS.gz_set_next (wnx g + k) (GS.gz_set_again 0 g)) ext gh' d2 m2 fc w1 w5 w6 w7 w11 w12 w13 w14
                 w15 w16 w17 (wz (blk_addr kout + wno g)) w28 w29 w30 w31);
          [| exact RTR| exact GH| exact DKE2| exact DS2| exact DC2| exact DA2| exact RP2| exact FR2| exact ST2| exact WM2|
           exact REP2| | exact C762].
        * rewrite (dloop_wr f g ext fl rt (ghost_of dk) false _ gh' NEED WR). reflexivity.
        * unfold comp_xfacts.
          split; [| split; [reflexivity| split; [exact GIN| split; [exists os; exact EO|
            split; [exists ni; split; [| split; [exact CBUF| intros a NQ; exact (proj1 (CIN a NQ))]]|
                    intros q0 H0; exists q0; exact H0]]]]].
          -- apply comp_winv_na; [exact WV|].
             intros b' os' q' EO' EQ'. rewrite EQ in EQ'. injection EQ' as <-.
             unfold wno, wnx in KR |- *. rewrite EQ in KR. cbn [WM.ptr_off] in KR. first [clear - KR; lia| zlia].
          -- apply (GSP.rw_cells_agree DI.psegsS mk m2 _ _ C136 WM2). intros a Ha. cbn [cells_size csize] in Ha.
             apply AG2; [first [clear - Ha PB HA1; lia| zlia]| apply XIN, XSB; first [clear - Ha; lia| zlia]|
                         first [clear - Ha; lia| zlia]| first [clear - Ha; lia| zlia]].
      +  
        intros xn ag gh' d3 ds' zr m' fc' y24 y25 t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6 WR XNR GH DKE3 DS3 DC3 DA3
               DG RCR C0 OL OB RP' FR' ST' WM' REP' C136' C168'.
        exact (AFTER xn ag gh' d3 ds' zr m' fc' y24 y25 t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6
                 (dloop_wr f g ext fl rt (ghost_of dk) true _ gh' NEED WR) XNR GH DKE3 DS3 DC3 DA3 DG RCR C0 OL OB RP' FR'
                 ST' WM' REP' C136' C168').
    - assert (AOP : GS.gz_avail_out g <> 0).
      { intros A0. unfold dl_need in NEED. rewrite A0 in NEED. discriminate NEED. }
      assert (G2E : comp_g2 g = g) by (unfold comp_g2; rewrite (proj2 (Z.eqb_neq _ _) AOP); reflexivity).
      apply (comp_dl_iter_nowr Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl rt g ext z ds b os q ni bi bsi ki frame
               mk dk F x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact PRE0| exact RP| exact XIN| exact XSB| exact XOWN| exact DS| exact DC| exact DA| exact FR| exact FRS|
         exact STk| exact REP| exact GIH| exact MD| exact SZ| exact ES| exact EO| exact EQ| exact AOEQ| zlia| exact DINV|
         exact GH0| exact CK| exact GIN| exact LKi| exact C136| exact NIR| exact CBUF| exact CIN| exact AVB| exact LBS|
         exact BYT| exact INB| exact FLR| exact RTR| exact NEED| ].
      intros ds' zr m' fc' t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6 DG RCR C0 OL OB RP' FR' ST' WM' REP' C136' C168'.
      pose proof (AFTER (GS.gz_next g) (GS.gz_again g) (ghost_of dk) dk ds' zr m' fc' x24 x25 t0 t1 t2 c1 c2 c3 c4 c5 c6
                    c7 t3 t4 t5 t6) as AF.
      rewrite gz_na_eta, G2E in AF.
      apply AF; [| zlia| reflexivity| exact DKE| exact DS| exact DC| exact DA| exact DG| exact RCR| exact C0| exact OL|
                 exact OB| exact RP'| exact FR'| exact ST'| exact WM'| exact REP'| exact C136'| exact C168'].
      rewrite (dloop_nowr f g ext fl rt (ghost_of dk) NEED). reflexivity.
  Qed.

End GzCompPaths_3.
