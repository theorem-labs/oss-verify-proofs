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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import gz_comp_proofP gz_comp_dcallP gz_comp_rcallP gz_comp_dloopP.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section GzCompPaths_4.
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
  Local Notation comp_whandle_keep := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_whandle_keep rc RHEAP bmapS gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH).
  Local Notation comp_gzrep_reset1 := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_gzrep_reset1 gz_defrep gz_infrep FDH FIH).
  Local Notation comp_gzrep_reset0 := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_gzrep_reset0 gz_defrep gz_infrep FDH FIH).
  Local Notation comp_gzrep_again1 := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_gzrep_again1 gz_defrep gz_infrep FDH FIH).
  Local Notation comp_gzrep_finish1 := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_gzrep_finish1 gz_defrep gz_infrep FDH FIH).
  Local Notation comp_gzrep_finish0 := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_gzrep_finish0 gz_defrep gz_infrep FDH FIH).
  Local Notation comp_ibk := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_ibk).
  Local Notation comp_notin := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_notin).
  Local Notation comp_c_post5 := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_c_post5 SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep gz_infrep).
  Local Notation comp_ibk_refl := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_ibk_refl).
  Local Notation comp_ibk_trans := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_ibk_trans).
  Local Notation comp_owned_blks := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_owned_blks).
  Local Notation comp_blks_disj := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_blks_disj RHEAP GZ_RHEAP_DISJ).
  Local Notation comp_notin_state := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_notin_state gz_defrep gz_infrep).
  Local Notation comp_xown_fp := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_xown_fp gz_defrep gz_infrep).
  Local Notation comp_ibk_state := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_ibk_state rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW).
  Local Notation comp_ibk_of_cpost := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_ibk_of_cpost rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS GZ_RHEAP_BELOW GZ_RPRES_BLK GZ_HEAP_APART_XSYS).
  Local Notation comp_listed_apart := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_listed_apart SYS_B RHEAP sched_fp RATPS GZ_HEAP_APART_XSYS).
  Local Notation comp_frame_keep := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_frame_keep rc).
  Local Notation comp_hstore := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_hstore rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW CD CT CD_GE).
  Local Notation comp_werr_preL := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_werr_preL rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_HEAP_APART_XSYS GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW H_STRERR CD CT CD_GE CT_GE).
  Local Notation comp_err_msg := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_err_msg SYS_B RHEAP sched_fp rclientS gz_defrep gz_infrep str_out GZ_STR_OUT_RO GZ_RHEAP_NOT_RO).
  Local Notation comp_cor_msg := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_cor_msg SYS_B RHEAP sched_fp rclientS gz_defrep gz_infrep str_out GZ_STR_OUT_RO GZ_RHEAP_NOT_RO).
  Local Notation comp_err_tail := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_err_tail rc SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS gz_defrep gz_infrep GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK GZ_RPRES_WEAKEN GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RPRES_BLK GZ_HEAP_APART_XSYS GZ_RHEAP_DISJ GZ_RHEAP_TLS0 CD CT CD_GE CT_GE str_out GZERROR_STACK_S GZERR_DEPTH GZ_BMAP_KEEP GZ_BMAP_LOOKUP GZ_RHEAP_NODUP H_ERR).
  Local Notation comp_gzfp_below_r := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_gzfp_below_r rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW).
  Local Notation comp_gzfp_below_r2 := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_gzfp_below_r2 rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW).
  Local Notation comp_gzfp_listed_r := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_gzfp_listed_r gz_defrep gz_infrep).
  Local Notation comp_path_dirErr := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_path_dirErr rc SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS gz_defrep gz_infrep GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK GZ_RPRES_WEAKEN GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RPRES_BLK GZ_HEAP_APART_XSYS GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW GZ_RHEAP_POS H_WRITE H_STRERR CD CT CD_GE CT_GE str_out GZERROR_STACK_S GZERR_DEPTH GZ_STR_OUT_RO GZ_RHEAP_NOT_RO GZ_BMAP_KEEP GZ_BMAP_LOOKUP GZ_RHEAP_NODUP H_ERR).
  Local Notation comp_path_dirOK_c := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_path_dirOK_c rc SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS gz_defrep gz_infrep GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK GZ_RPRES_WEAKEN BMAP_IN GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RPRES_BLK GZ_HEAP_APART_XSYS GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW GZ_RHEAP_POS H_WRITE CD CT CD_GE CT_GE).
  Local Notation comp_cbuf := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_cbuf).
  Local Notation comp_cin := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_cin SYS_B sched_fp rclientS).
  Local Notation comp_gpat := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_gpat SYS_B sched_fp rclientS).
  Local Notation comp_ext0 := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_ext0).
  Local Notation comp_cin0 := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_cin0 SYS_B sched_fp rclientS).
  Local Notation comp_nostale_cin0 := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_nostale_cin0 SYS_B sched_fp rclientS).
  Local Notation comp_cin0_weaken := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_cin0_weaken SYS_B sched_fp rclientS).
  Local Notation comp_cin0_fin := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_cin0_fin SYS_B sched_fp rclientS GZ_RCLIENT_MONO).
  Local Notation comp_hax := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_hax SYS_B sched_fp rclientS).
  Local Notation comp_gpat_weaken := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_gpat_weaken SYS_B sched_fp rclientS).
  Local Notation comp_gpat_cin := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_gpat_cin SYS_B sched_fp rclientS).
  Local Notation comp_rcall_step := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_rcallP.comp_rcall_step rc SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS gz_defrep gz_infrep GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_HEAP_APART_XSYS GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW GZ_RHEAP_POS CD CT CD_GE CT_GE BR_DCALL_PRE BR_DWIN BR_STK H_DRST BR_DRST GZ_RHEAP_IMG GZ_PRELRO_IS).
  Local Notation comp_rfcells := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_rcallP.comp_rfcells gz_defrep gz_infrep).
  Local Notation comp_wcells := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_rcallP.comp_wcells gz_defrep gz_infrep).
  Local Notation comp_wz_mod := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dloopP.comp_wz_mod).
  Local Notation comp_xfacts := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dloopP.comp_xfacts).
  Local Notation comp_xfacts_trans := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dloopP.comp_xfacts_trans).
  Local Notation comp_dloopd := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dloopP.comp_dloopd rc SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK GZ_RPRES_WEAKEN GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RPRES_BLK GZ_HEAP_APART_XSYS GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW GZ_RHEAP_POS H_WRITE CD CT CD_GE CT_GE GZ_RHEAP_NODUP GZ_RCLIENT_IMG H_DEFL BR_DCALL_PRE BR_DUPD BR_DWIN BR_STK BR_OUTP GZ_RHEAP_GAP GZ_RHEAP_IMG GZ_PRELRO_IS GZ_RHEAP_IMG_S0 GZ_RCLIENT_MONO).
   
   
   
  

  Lemma comp_walk_f8 :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m : mem) (st : PState) (d : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p flush : Z) (ext : list Z) (g : GS.gzst)
           (frame : list cell) (m1 : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      0 <= flush <= 5 ->
      cpre CD CT m st d LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m st dk m1 LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      (forall b0 k a, In b0 (GSP.gz_owned g) -> (forall s0, GS.gz_in g <> Some (b0, s0)) -> Lof dk LBL b0 = Some k ->
         blk_addr k <= a < blk_addr k + blk_size k -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d -> DState.d_cfg dk = DState.d_cfg d ->
      DState.d_alloc_n dk = DState.d_alloc_n d -> dk = ZK.zexit (ghost_of dk) d ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m1 dk LBL p g ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 ->
      negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
      comp_gpat m LB (bv_unsigned sp) tp X g ext -> comp_ext0 g ext -> comp_cin0 LB (bv_unsigned sp) tp X g ->
      comp_fl_endsx flush (WM.dfuel (comp_g0 g)) (comp_g0 g) ext = true ->
      (forall (bi : N) (bsi : list Z) (ki : block) (b : N) (os : list Z) (mk : mem)
              (g' : GS.gzst) (ext' : list Z) (gh' : ZH.zgS) (d' : DS) (m3 m' : mem) (fc' : bv 32)
              (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31 : word),
         GS.gz_in g = Some (bi, bsi) -> Lof dk LBL bi = Some ki -> GS.gz_out g = Some (b, os) ->
         WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ghost_of dk)
           = Prog.MRet ((WM.CoOk, g', ext'), gh') ->
         gh' = ghost_of d' -> d' = ZK.zexit (ghost_of d') d ->
         DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
         DState.d_alloc_n d' = DState.d_alloc_n d ->
         cpost sp tp LB LBL X lo m st d' m' LBL fc' B ->
         rw_cells DI.psegsS m' (bv_unsigned sp + -96) frame -> stk DI.psegsS m' lo (bv_unsigned sp + -96) ->
         FR.wmono DI.psegsS mk m3 -> FR.wmono DI.psegsS m3 m' ->
         GSP.gzrep DI.psegsS gz_defrep gz_infrep m3 (Lof dk LBL) p g' ->
         comp_xfacts m3 p g g' ext' bi bsi ki b ->
         FR.munch [(p + 104, p + 108)] m3 m' ->
         (flush = 4 -> rw_cells DI.psegsS m' (p + 104) [C4 (wz 1)]) -> (flush <> 4 -> m' = m3) ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz flush) y10 y11 y12 y13 y14 y15
                                  y16 y17 (wz 0) y19 (wz (-2)) (wz 2147483647) (wz 2147483648)
                                  (wz (Z.b2z (0 <? (flush + -4) mod 18446744073709551616))) y24 y25 x26 x27 y28 y29 y30 y31)
                           F (wz CW.COMP_28c) fc' None m' (seg_rom DI.psegsS))) ->
      (forall (bi : N) (bsi : list Z) (ki : block) (b : N) (os : list Z) (mk : mem)
              (rt' : Z) (g' : GS.gzst) (ext' : list Z) (gh' : ZH.zgS) (d2 : DS) (m2 : mem) (fc2 : bv 32)
              (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30 y31 : word),
         GS.gz_in g = Some (bi, bsi) -> Lof dk LBL bi = Some ki -> GS.gz_out g = Some (b, os) ->
         WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ghost_of dk)
           = Prog.MRet ((WM.CoWrite rt', g', ext'), gh') ->
         -2^31 <= rt' < 2^31 ->
         gh' = ghost_of d2 -> d2 = ZK.zexit (ghost_of d2) d ->
         DState.d_sched32 d2 = DState.d_sched32 d -> DState.d_cfg d2 = DState.d_cfg d ->
         DState.d_alloc_n d2 = DState.d_alloc_n d ->
         cpost sp tp LB LBL X lo m st d2 m2 LBL fc2 B ->
         rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> stk DI.psegsS m2 lo (bv_unsigned sp + -96) ->
         FR.wmono DI.psegsS mk m2 ->
         GSP.gzrep DI.psegsS gz_defrep gz_infrep m2 (Lof dk LBL) p g' ->
         comp_xfacts m2 p g g' ext' bi bsi ki b ->
         rw_cells DI.psegsS m2 (p + 76) [C4 (wz 0)] ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz flush) (wz (-1)) y11 y12 y13 y14
                                  y15 y16 y17 (wz (p + 136)) (wz (bv_unsigned tp + -164)) (wz (-2)) (wz 2147483647)
                                  (wz 2147483648) (wz (Z.b2z (0 <? (flush + -4) mod 18446744073709551616))) (wz rt') y25
                                  x26 x27 y28 y29 y30 y31)
                           F (wz CW.COMP_238) fc2 None m2 (seg_rom DI.psegsS))) ->
      (forall (bi : N) (bsi : list Z) (ki : block) (b : N) (os : list Z) (mk : mem)
              (g' : GS.gzst) (ext' : list Z) (gh' : ZH.zgS) (d' : DS) (m' : mem) (fc' : bv 32)
              (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31 : word),
         GS.gz_in g = Some (bi, bsi) -> Lof dk LBL bi = Some ki -> GS.gz_out g = Some (b, os) ->
         WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ghost_of dk)
           = Prog.MRet ((WM.CoCorrupt, g', ext'), gh') ->
         gh' = ghost_of d' -> d' = ZK.zexit (ghost_of d') d ->
         DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
         DState.d_alloc_n d' = DState.d_alloc_n d ->
         cpost sp tp LB LBL X lo m st d' m' LBL fc' B ->
         rw_cells DI.psegsS m' (bv_unsigned sp + -96) frame -> stk DI.psegsS m' lo (bv_unsigned sp + -96) ->
         FR.wmono DI.psegsS mk m' ->
         GSP.gzrep DI.psegsS gz_defrep gz_infrep m' (Lof dk LBL) p g' ->
         comp_xfacts m' p g g' ext' bi bsi ki b ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz flush) (wz (-2)) y11 y12 y13 y14
                                  y15 y16 y17 (wz (p + 136)) y19 (wz (-2)) (wz 2147483647) (wz 2147483648)
                                  (wz (Z.b2z (0 <? (flush + -4) mod 18446744073709551616))) y24 y25 x26 x27 y28 y29 y30 y31)
                           F (wz CW.COMP_2c4) fc' None m' (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz flush) x10 x11 x12 x13 x14 x15
                               x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz CW.COMP_f8) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros Q ra sp gp tp fc0 fc m st d LB LBL lo B X p flush ext g frame m1 dk F
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           FLR PRE RP1 XIN XSB XOWN DS DC DA DKE FR1 FRS ST1 WH SZ DR0 RSN GPA EX0 NST ENDS KOK KWR KCOR.
    pose proof WH as (MD & REP1 & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof RP1 as ((MI1 & _) & _).
    pose proof WK as ((MDW & W2 & W8 & _ & _ & _ & RSR & _ & _ & SN) & WX).
    destruct (SN SZ) as (SZW & (bi & bsi & GIN & LBI & BLI) & _ & _ & DR0C).
    destruct (DR0C DR0) as (b & os & z & ds & qo & EO & LO & BO & ES & GZH & _ & _ & _ & EQ & NX0 & NXQ & QS & AO).
    destruct (comp_fields m1 _ p g REP1) as (_ & _ & _ & RG).
    assert (AV0 : 0 <= GS.gz_avail_in g) by (unfold GS.gz_ranges, GS.gz_u32, GS.gz_s32, GS.gz_s64 in RG; lia).
    assert (HAw : forall a, GS.gz_next_in g = GS.GpAt a -> 0 < GS.gz_avail_in g ->
                    Forall (fun x => 0 <= x < 256) ext /\ GS.gz_avail_in g <= Z.of_nat (length ext)
                    /\ GS.gz_avail_in g < 2^31)
      by (intros a NQ AP; destruct (GPA a NQ AP) as (_ & _ & BE & AL & AT & _); auto).
    pose proof (comp_winv_wokc2 g ext WK SZ DR0 AV0 HAw EX0) as WV.
    destruct (NI SZ) as (bi' & bsi' & ki & Ein & LKi & C136v).
    rewrite GIN in Ein. injection Ein as <- <-.
    pose proof REP1 as (pa & ma & iaw & oa & nx & stw & jk & hw & efw & rs & fn & nirep & no & ao & pad1 & pad2 & zr1
                       & zr2 & BS & CL & _ & _ & _ & _ & _ & (Hpb & Hpc & Hmsg & Hbuf & Hs) & _ & _ & APT).
    assert (BU : GSP.gz_bufs g = true) by (unfold GSP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
    destruct (Hbuf BU) as (BI & _). rewrite GIN in BI.
    destruct BI as ((k' & Lk' & HA' & Hn') & _). rewrite LKi in Lk'. injection Lk' as <-.
    

    assert (QM : exists ni, rw_cells DI.psegsS m1 (p + 136) [C8 (wz ni)] /\ 0 <= ni < 2^64
                            /\ comp_cbuf g (blk_addr ki) ni (blk_size ki)
                            /\ comp_cin m LB (bv_unsigned sp) tp X g ext ni).
    { pose proof WV as (_ & _ & _ & _ & _ & _ & _ & (bi2 & bsi2 & EI2 & LB2 & _ & _ & NQ2) & _).
      rewrite GIN in EI2. injection EI2 as <- <-.
      assert (IBB : In bi (GS.gz_blks g)).
      { pose proof (GSP.in_owned_in g bi bsi GIN) as H. unfold GSP.gz_owned in H.
        destruct (GS.gz_blks g); [destruct H| right; exact H]. }
      destruct (proj1 (proj2 HIN) bi IBB) as (k1 & Lk1 & Ik1). rewrite LKi in Lk1. injection Lk1 as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m ki HR ltac:(apply in_or_app; right; exact Ik1)) as (KA0 & KS0 & KB0).
      pose proof (@ATOP_hi rc) as HAH.
      assert (QB : forall q, GS.gz_next_in g = GS.GpBuf q ->
                     0 <= blk_addr ki + q /\ 0 <= q /\ q + GS.gz_avail_in g <= blk_size ki
                     /\ blk_addr ki + blk_size ki < 2^64).
      { intros q NQ. destruct NQ2 as [(qi2 & NQ2 & Q2 & QB2)|((a2 & NQ2) & _)]; rewrite NQ in NQ2;
          [injection NQ2 as <-| discriminate NQ2].
        unfold WM.zlen in LB2. clear - LB2 QB2 Hn' Q2 KA0 KB0 HAH; lia. }
      set (cv := GSP.gz_ptr_val (blk_addr ki) (GS.gz_next_in g)) in *.
      destruct (comp_gpat_cin m LB (bv_unsigned sp) tp X g ext (blk_addr ki) (blk_size ki) cv GPA AV0 NST QB eq_refl)
        as (CB & CI).
      exists (cv mod 2^64). split; [| split; [apply Z.mod_pos_bound; lia| split; [exact CB| exact CI]]].
      cbn [GSP.c8] in C136v.
      replace (wz (cv mod 2^64)) with (wz cv); [exact C136v|].
      apply comp_wz_mod. rewrite Z.mod_mod; [reflexivity| lia]. }
    destruct QM as (ni & C136 & NIR & CBUF & CIN). clear C136v.
    assert (OBO : In b (GSP.gz_owned g)) by exact (GSP.in_owned_out g b os EO).
    assert (OBB : In b (GS.gz_blks g))
      by (unfold GSP.gz_owned in OBO; destruct (GS.gz_blks g); [destruct OBO| right; exact OBO]).
    destruct (proj1 (proj2 HIN) b OBB) as (kout & LK & _).
    destruct (comp_wcells m1 _ p g z ds b os qo kout REP1 MDW SZ DR0 ES EO LK EQ)
      as (_ & _ & _ & _ & C160 & C168 & _ & _ & _ & _ & _).
    destruct (comp_rfcells m1 _ p g REP1 MDW) as (C104 & _).
    destruct (comp_fields m1 _ p g REP1) as (_ & _ & C144 & _).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    apply (cd_lower _ _ _ CD_GE) in LOD.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r2 st m m1 _ LB LBL p g p HR REP1 HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r2 st m m1 _ LB LBL p g (p + 247) HR REP1 HIN ltac:(left; clear; lia)).
      clear - H0 H1. lia. }
    assert (AOB : 0 <= GS.gz_avail_out g < 2^31) by (clear - AO QS NXQ NX0 SZW W8; lia).
    destruct (Z.eq_dec (GS.gz_reset g) 0) as [RS0|RS1].
    {  
      rewrite (comp_g0_0 g RS0) in ENDS, KOK, KWR, KCOR. rewrite RS0 in C104.
      apply (CW.comp_rst0 _ p m1 F fc); [clear - PB; lia| clear - PB HAH; lia| exact C104|].
      apply (CW.comp_dsetup _ p (GS.gz_avail_out g) flush m1 F fc);
        [clear - PB; lia| clear - PB HAH; lia| clear - AOB; lia| exact FLR| exact C168|].
       
      apply (comp_dloopd (WM.dfuel g) _ ra sp gp tp fc0 fc m st d LB LBL lo B X p flush 0 g ext z ds b os qo ni bi bsi ki
               kout frame m1 dk F x1 x5 x6 x7 (wz (flush + -4)) x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact PRE| exact RP1| exact XIN| exact XSB| exact XOWN| exact DS| exact DC| exact DA| exact DKE| exact FR1|
         exact FRS| exact ST1| exact REP1| exact HIN| exact WV| exact ES| exact EO| exact LK| exact EQ| exact GIN|
         exact LKi| exact C136| exact NIR| exact CBUF| exact CIN|
         exact FLR| clear; lia| exact ENDS| | | ].
      - intros g' ext' gh' d' m3 m' fc' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31
               EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa WMb REPa XFa MUa F4a F4b.
        exact (KOK bi bsi ki b os m1 g' ext' gh' d' m3 m' fc' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25
                 y28 y29 y30 y31 GIN LKi EO EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa WMb REPa XFa MUa F4a F4b).
      - intros rt' g' ext' gh' d2 m2 fc2 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30 y31
               EQd RTR GH DKE' DS' DC' DA' RP' FR' ST' WMa REPa XFa C76a.
        exact (KWR bi bsi ki b os m1 rt' g' ext' gh' d2 m2 fc2 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30
                 y31 GIN LKi EO EQd RTR GH DKE' DS' DC' DA' RP' FR' ST' WMa REPa XFa C76a).
      - intros g' ext' gh' d' m' fc' y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31
               EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa REPa XFa.
        exact (KCOR bi bsi ki b os m1 g' ext' gh' d' m' fc' y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29
                 y30 y31 GIN LKi EO EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa REPa XFa). }
     
    assert (RSV : GS.gz_reset g = 1) by (destruct RSR as [H|H]; [contradiction| exact H]).
    assert (DAT : GS.gz_avail_in g <> 0 \/ flush <> 0).
    { revert RSN. replace (GS.gz_reset g =? 0) with false by (symmetry; apply Z.eqb_neq; exact RS1).
      cbn [negb andb].
      destruct (Z.eqb_spec (GS.gz_avail_in g) 0) as [A0|A0]; [| intros _; left; exact A0].
      destruct (Z.eqb_spec flush WM.ZW_NO_FLUSH) as [F0|F0]; [intros H; cbn in H; discriminate H|].
      intros _; right; exact F0. }
    pose proof WV as (_ & _ & _ & _ & WW2 & (zv & dsv & ESv & DVv & GHv & CKv) & _ &
                      (bi3 & bsi3 & EI3 & _ & _ & A03 & _) & _).
    rewrite ES in ESv. injection ESv as <- <-.
    assert (AVR : 0 <= GS.gz_avail_in g < 2^31) by exact A03.
    rewrite RSV in C104.
    apply (CW.comp_rstG _ p 1 (GS.gz_avail_in g) flush m1 F fc);
      [clear - PB; lia| clear - PB HAH; lia| clear; lia| clear; lia| exact AVR| exact FLR| exact DAT| exact C104|
       exact C144|].
    assert (AOEQ : GS.gz_avail_out g = WM.zlen os - qo) by (clear - AO LO SZW; lia).
    assert (CUR1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zs_cursors m1 (p + 136) ni
                     (GS.gz_avail_in g) (blk_addr kout + qo) (GS.gz_avail_out g)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zs_cursors.
      split; [| split; [| split]].
      - match goal with |- rw_cells _ _ ?a _ => replace a with (p + 136) by (cbn; clear; lia) end. exact C136.
      - match goal with |- rw_cells _ _ ?a _ => replace a with (p + 144) by (cbn; clear; lia) end. exact C144.
      - match goal with |- rw_cells _ _ ?a _ => replace a with (p + 160) by (cbn; clear; lia) end. exact C160.
      - match goal with |- rw_cells _ _ ?a _ => replace a with (p + 168) by (cbn; clear; lia) end. exact C168. }
     
    apply (comp_rcall_step _ ra sp gp tp fc0 fc m st d LB LBL lo B X p g z ds b os qo ni
             (GS.gz_avail_in g) (blk_addr kout + qo) (GS.gz_avail_out g) frame m1 dk F);
      [exact PRE| exact RP1| exact XIN| exact XSB| exact XOWN| exact DS| exact DC| exact DA| exact FR1|
       exact FRS| exact ST1| exact REP1| exact HIN| exact MDW| exact SZ| exact ES| exact EO| exact EQ| exact AOEQ|
       exact DVv| exact GZH| exact CKv| exact CUR1|].
    intros ds' zr m2 fc2 u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 DG DV' GH' CK' DBL RP2 FR2 ST2 WM2 MI2 REP2 CUR2.
    rewrite (comp_g0_rst g z ds ds' zr RS1 ES DG) in ENDS, KOK, KWR, KCOR.
    set (g1 := GS.gz_set_strm (GS.GzDef (ZIface.zr_strm zr) ds') g) in *.
    set (g0 := GS.gz_set_reset 0 g1) in *.
    assert (BL1 : GS.gz_blks g1 = GS.gz_blks g) by exact (comp_blks_strm g z ds _ ds' ES DBL).
    assert (BL0 : GS.gz_blks g0 = GS.gz_blks g) by exact BL1.
    assert (HIN1 : GSP.gz_in_heap (Lof dk LBL) g1 LBL) by exact (comp_in_heap_blks _ g g1 LBL BL1 HIN).
    destruct CUR2 as (C136r & _ & _ & C168r).
    assert (C1362 : rw_cells DI.psegsS m2 (p + 136) [C8 (wz ni)])
      by (match type of C136r with rw_cells _ _ ?a _ => replace (p + 136) with a by (cbn; clear; lia) end; exact C136r).
    assert (C1682 : rw_cells DI.psegsS m2 (p + 168) [C4 (wz (GS.gz_avail_out g))])
      by (match type of C168r with rw_cells _ _ ?a _ => replace (p + 168) with a by (cbn; clear; lia) end; exact C168r).
     
    destruct (comp_rfcells m2 _ p g1 REP2 MDW) as (C104r & _).
    apply (CW.comp_rstA _ p (wz (GS.gz_reset g1)) m2 F fc2); [clear - PB; lia| clear - PB HAH; lia| exact C104r| exact MI2|].
    intros m3 MU3 WM3 MI3 C1043.
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 104 <= a < p + 108) -> m3 (wa a) = m2 (wa a))
      by exact (munch1_agree _ _ m2 m3 MU3).
    assert (REP3 : GSP.gzrep DI.psegsS gz_defrep gz_infrep m3 (Lof dk LBL) p g0).
    { apply (comp_gzrep_reset0 m2 m3 (Lof dk LBL) p g1 (ZIface.zr_strm zr) ds' qo REP2 WM3 MDW eq_refl EQ NXQ);
        [| exact C1043].
      intros a Hfp Ha. apply AG3; [| exact Ha].
      pose proof (comp_gzfp_below_r2 st m m2 _ LB LBL p g1 a HR REP2 HIN1 Hfp) as Hb. clear - Hb HAH; lia. }
    assert (MU3' : FR.munch [(p + 8, p + 172)] m2 m3).
    { intros x Hx. apply MU3. cbn [FR.outside] in Hx |- *. destruct Hx as (Hx & _). split; [clear - Hx; lia| exact I]. }
    destruct (comp_hstore ra sp tp fc0 fc2 m st d LB LBL lo B X p frame m2 m3 dk
                PRE RP2 XIN XSB ltac:(clear - PB; lia) ltac:(clear - PB; lia) FR2 FRS ST2 MU3' WM3 MI3)
      as (RP3 & FR3 & ST3).
    assert (C1363 : rw_cells DI.psegsS m3 (p + 136) [C8 (wz ni)]).
    { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ C1362 WM3). intros a Ha. cbn [cells_size csize] in Ha.
      apply AG3; clear - Ha PB HAH; lia. }
    assert (C1683 : rw_cells DI.psegsS m3 (p + 168) [C4 (wz (GS.gz_avail_out g))]).
    { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ C1682 WM3). intros a Ha. cbn [cells_size csize] in Ha.
      apply AG3; clear - Ha PB HAH; lia. }
    apply (CW.comp_dsetup _ p (GS.gz_avail_out g) flush m3 F fc2);
      [clear - PB; lia| clear - PB HAH; lia| clear - AOB; lia| exact FLR| exact C1683|].
     
    pose proof (comp_winv_strm g ext z ds (ZIface.zr_strm zr) ds' WV ES DV' GH' CK') as WV0.
    assert (XOWN0 : forall b0 k a, In b0 (GSP.gz_owned g0) -> (forall s0, GS.gz_in g0 <> Some (b0, s0)) ->
                      Lof dk LBL b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k -> X a).
    { intros b0 k a Hb Hn Lk Hr. unfold GSP.gz_owned in Hb. rewrite BL0 in Hb. exact (XOWN b0 k a Hb Hn Lk Hr). }
    assert (NE0 : forall q0, GS.gz_next_in g = GS.GpBuf q0 -> exists q3, GS.gz_next_in g0 = GS.GpBuf q3)
      by (intros q0 H0; exists q0; exact H0).
    eapply (comp_dloopd (WM.dfuel g0) _ ra sp gp tp fc0 fc2 m st d LB LBL lo B X p flush 0 g0 ext (ZIface.zr_strm zr) ds'
              b os qo ni bi bsi ki kout frame m3 dk F);
      [exact PRE| exact RP3| exact XIN| exact XSB| exact XOWN0| exact DS| exact DC| exact DA| exact DKE| exact FR3|
       exact FRS| exact ST3| exact REP3| exact (comp_in_heap_blks _ g g0 LBL BL0 HIN)| exact WV0| reflexivity| exact EO|
       exact LK| exact EQ| exact GIN| exact LKi| exact C1363| exact NIR| exact CBUF|
       exact CIN| exact FLR| clear; lia| exact ENDS|
       | | ].
    - intros g' ext' gh' d' m4 m' fc' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31
             EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa WMb REPa XFa MUa F4a F4b.
      exact (KOK bi bsi ki b os m3 g' ext' gh' d' m4 m' fc' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25
               y28 y29 y30 y31 GIN LKi EO EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa WMb REPa
               (comp_xfacts_trans _ _ g _ _ _ _ _ _ _ XFa BL0 NE0) MUa F4a F4b).
    - intros rt' g' ext' gh' d2 m4 fc4 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30 y31
             EQd RTR GH DKE' DS' DC' DA' RP' FR' ST' WMa REPa XFa C76a.
      exact (KWR bi bsi ki b os m3 rt' g' ext' gh' d2 m4 fc4 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30 y31
               GIN LKi EO EQd RTR GH DKE' DS' DC' DA' RP' FR' ST' WMa REPa
               (comp_xfacts_trans _ _ g _ _ _ _ _ _ _ XFa BL0 NE0) C76a).
    - intros g' ext' gh' d' m' fc' y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31
             EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa REPa XFa.
      exact (KCOR bi bsi ki b os m3 g' ext' gh' d' m' fc' y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29
               y30 y31 GIN LKi EO EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa REPa
               (comp_xfacts_trans _ _ g _ _ _ _ _ _ _ XFa BL0 NE0)).
  Qed.

  

  Lemma comp_defl_walk :
    forall (Q : machine_state -> Prop)
           (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (lo B : Z) (ext : list Z),
      0 <= flush <= 5 ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 ->
      negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
      comp_gpat m LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ext -> comp_ext0 g ext ->
      comp_cin0 LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ->
      comp_fl_endsx flush (WM.dfuel (comp_g0 g)) (comp_g0 g) ext = true ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      (forall (bi : N) (bsi : list Z) (ki : block) (b : N) (os : list Z) (mk : mem)
              (g' : GS.gzst) (ext' : list Z) (gh' : ZH.zgS) (d' : DS) (m3 m' : mem) (fc' : bv 32)
              (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31 : word),
         GS.gz_in g = Some (bi, bsi) -> Lof d LBL bi = Some ki -> GS.gz_out g = Some (b, os) ->
         WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ghost_of d) = Prog.MRet ((WM.CoOk, g', ext'), gh') ->
         gh' = ghost_of d' -> d' = ZK.zexit (ghost_of d') d ->
         DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
         DState.d_alloc_n d' = DState.d_alloc_n d ->
         cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st d' m' LBL fc' B ->
         rw_cells DI.psegsS m' (bv_unsigned sp + -96)
           [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
         stk DI.psegsS m' lo (bv_unsigned sp + -96) ->
         FR.wmono DI.psegsS mk m3 -> FR.wmono DI.psegsS m3 m' ->
         GSP.gzrep DI.psegsS gz_defrep gz_infrep m3 (Lof d LBL) p g' ->
         comp_xfacts m3 p g g' ext' bi bsi ki b ->
         FR.munch [(p + 104, p + 108)] m3 m' ->
         (flush = 4 -> rw_cells DI.psegsS m' (p + 104) [C4 (wz 1)]) -> (flush <> 4 -> m' = m3) ->
         comp_ibk (Lof d LBL) g m m' ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz flush) y10 y11 y12 y13 y14 y15
                                  y16 y17 (wz 0) y19 (wz (-2)) (wz 2147483647) (wz 2147483648)
                                  (wz (Z.b2z (0 <? (flush + -4) mod 18446744073709551616))) y24 y25 s10 s11 y28 y29 y30 y31)
                           F (wz CW.COMP_28c) fc' None m' (seg_rom DI.psegsS))) ->
      (forall (bi : N) (bsi : list Z) (ki : block) (b : N) (os : list Z) (mk : mem)
              (rt' : Z) (g' : GS.gzst) (ext' : list Z) (gh' : ZH.zgS) (d2 : DS) (m2 : mem) (fc2 : bv 32)
              (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30 y31 : word),
         GS.gz_in g = Some (bi, bsi) -> Lof d LBL bi = Some ki -> GS.gz_out g = Some (b, os) ->
         WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ghost_of d)
           = Prog.MRet ((WM.CoWrite rt', g', ext'), gh') ->
         -2^31 <= rt' < 2^31 ->
         gh' = ghost_of d2 -> d2 = ZK.zexit (ghost_of d2) d ->
         DState.d_sched32 d2 = DState.d_sched32 d -> DState.d_cfg d2 = DState.d_cfg d ->
         DState.d_alloc_n d2 = DState.d_alloc_n d ->
         cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st d2 m2 LBL fc2 B ->
         rw_cells DI.psegsS m2 (bv_unsigned sp + -96)
           [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
         stk DI.psegsS m2 lo (bv_unsigned sp + -96) ->
         FR.wmono DI.psegsS mk m2 ->
         GSP.gzrep DI.psegsS gz_defrep gz_infrep m2 (Lof d LBL) p g' ->
         comp_xfacts m2 p g g' ext' bi bsi ki b ->
         rw_cells DI.psegsS m2 (p + 76) [C4 (wz 0)] ->
         comp_ibk (Lof d LBL) g m m2 ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz flush) (wz (-1)) y11 y12 y13 y14
                                  y15 y16 y17 (wz (p + 136)) (wz (bv_unsigned tp + -164)) (wz (-2)) (wz 2147483647)
                                  (wz 2147483648) (wz (Z.b2z (0 <? (flush + -4) mod 18446744073709551616))) (wz rt') y25
                                  s10 s11 y28 y29 y30 y31)
                           F (wz CW.COMP_238) fc2 None m2 (seg_rom DI.psegsS))) ->
      (forall (bi : N) (bsi : list Z) (ki : block) (b : N) (os : list Z) (mk : mem)
              (g' : GS.gzst) (ext' : list Z) (gh' : ZH.zgS) (d' : DS) (m' : mem) (fc' : bv 32)
              (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31 : word),
         GS.gz_in g = Some (bi, bsi) -> Lof d LBL bi = Some ki -> GS.gz_out g = Some (b, os) ->
         WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ghost_of d)
           = Prog.MRet ((WM.CoCorrupt, g', ext'), gh') ->
         gh' = ghost_of d' -> d' = ZK.zexit (ghost_of d') d ->
         DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
         DState.d_alloc_n d' = DState.d_alloc_n d ->
         cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st d' m' LBL fc' B ->
         rw_cells DI.psegsS m' (bv_unsigned sp + -96)
           [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
         stk DI.psegsS m' lo (bv_unsigned sp + -96) ->
         FR.wmono DI.psegsS mk m' ->
         GSP.gzrep DI.psegsS gz_defrep gz_infrep m' (Lof d LBL) p g' ->
         comp_xfacts m' p g g' ext' bi bsi ki b ->
         comp_ibk (Lof d LBL) g m m' ->
         evt DI.psegsS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz flush) (wz (-2)) y11 y12 y13 y14
                                  y15 y16 y17 (wz (p + 136)) y19 (wz (-2)) (wz 2147483647) (wz 2147483648)
                                  (wz (Z.b2z (0 <? (flush + -4) mod 18446744073709551616))) y24 y25 s10 s11 y28 y29 y30 y31)
                           F (wz CW.COMP_2c4) fc' None m' (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7
                               r2 r3 r4 r5 r6 r7 r8 r9 s10 s11 t3 t4 t5 t6)
                        F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext FLR WH PRE SZ DR0 FN0 RSN GPA EX0 NST ENDS MU1 WM1 MI1 ST1
           FR1
           KOK KWR KCOR.
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    destruct (comp_fields m _ p g REP) as (C40 & C64 & C144 & RG).
    pose proof WK as ((MDW & _) & _).
    destruct (comp_rfcells m _ p g REP MDW) as (C104 & C108).
    rewrite FN0 in C108. rewrite DR0 in C64.
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    apply (cd_lower _ _ _ CD_GE) in LOD.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
     
    assert (KP := comp_frame_keep m m1 (bv_unsigned sp) lo HATOP ltac:(clear - LOD; lia) MU1).
    assert (KPC : forall A cs, rw_cells DI.psegsS m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= ATOP ->
                    rw_cells DI.psegsS m1 A cs).
    { intros A cs C H0 H1. apply (GSP.rw_cells_agree DI.psegsS m m1 _ _ C WM1). intros a Ha. apply KP.
      clear - H0 H1 Ha. lia. }
    pose proof (KPC _ _ C64 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C64'.
    pose proof (KPC _ _ C108 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C108'.
    assert (AGF1 : forall a, GSP.gzfp (Lof d LBL) p g a -> m1 (wa a) = m (wa a)).
    { intros a Ha. apply KP. exact (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Ha). }
    pose proof (GSP.gzrep_agree _ _ _ m m1 _ _ p g FDH FIH REP WM1 (fun b _ => eq_refl) AGF1) as REP1.
     
    pose proof (KIT.gzk_inv_init DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  CD CT 96 m st d LB LBL ra sp tp fc lo B m1
                  ltac:(clear - CD_GE; lia) PRE) as INIT.
    assert (STF1 : stk DI.psegsS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m1 _ _ FR1) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by (clear; lia).
      exact (FR.stk_merge DI.psegsS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SK
               ltac:(first [clear - LOD SPR; lia| lia])). }
    replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in MU1 by (clear; lia).
    specialize (INIT MU1 WM1 MI1 STF1).
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in MU1 by (clear; lia).
     
    set (X := fun a => GSP.gzfp (Lof d LBL) p g a /\ comp_notin (Lof d LBL) g a).
    assert (RP1 : cpost sp tp LB LBL X lo m st d m1 LBL fc B).
    { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False) X lo m st d m1 LBL fc B INIT). intros x []. }
    assert (XIN : forall a, X a -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN (proj1 Ha))).
    assert (XSB : forall a, p <= a < p + 248 -> X a)
      by (intros a Ha; split; [left; exact Ha| exact (comp_notin_state m _ p g a REP Ha)]).
    assert (XOWN : forall b0 k a, In b0 (GSP.gz_owned g) -> (forall s0, GS.gz_in g <> Some (b0, s0)) ->
                     Lof d LBL b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k -> X a).
    { intros b0 k a Hb Hn Lk Hr. split; [exact (comp_xown_fp m _ p g REP b0 k a Hb Lk Hr)|].
      intros b1 sb1 k1 E1 L1 Hr1.
      assert (NE : b0 <> b1) by (intros <-; exact (Hn sb1 E1)).
      destruct (comp_blks_disj st m _ LB LBL g b0 b1 k k1 HR HIN (comp_owned_blks g b0 Hb)
                  (comp_owned_blks g b1 (GSP.in_owned_in g b1 sb1 E1)) NE Lk L1) as [H|H];
        clear - H Hr Hr1; lia. }
    assert (XNI : forall a, X a -> comp_notin (Lof d LBL) g a) by (intros a Ha; exact (proj2 Ha)).
    assert (XW : forall d' m' LBL' fc', cpost sp tp LB LBL X lo m st d' m' LBL' fc' B ->
                   cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st d' m' LBL' fc' B).
    { intros d' m' LBL' fc' H.
      exact (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL X _ lo m st d' m' LBL' fc' B H (fun x Hx => proj1 Hx)). }
     
    apply (CW.comp_dir0 _ p m1 F fc); [clear - PB; lia| clear - PB HAH; lia| exact C64'|].
    apply (CW.comp_fin0 _ p m1 F fc); [clear - PB; lia| clear - PB HAH; lia| exact C108'|].
     
    assert (WH1 : GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m1 d LBL p g).
    { split; [exact MD|]. split; [exact REP1|]. split; [exact HV|]. split; [| exact HIN].
      split; [exact WK|]. intros SZ'. destruct (NI SZ') as (b0 & s0' & k0 & E0 & L0 & C0).
      exists b0, s0', k0. split; [exact E0|]. split; [exact L0|].
      exact (KPC _ _ C0 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)). }
    apply (comp_walk_f8 _ ra sp gp tp fc fc m st d LB LBL lo B X p flush ext g
             [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m1 d F);
      [exact FLR| exact PRE| exact RP1| exact XIN| exact XSB| exact XOWN| reflexivity| reflexivity| reflexivity|
       symmetry; exact (ZK.zexit_gs0 d)| exact FR1| reflexivity| exact ST1| exact WH1| exact SZ| exact DR0| exact RSN|
       exact (comp_gpat_weaken _ _ _ _ X _ g ext (fun x HX => proj1 HX) GPA)| exact EX0|
       exact (comp_cin0_weaken _ _ _ X _ g (fun x HX => proj1 HX) NST)| exact ENDS| | | ].
    - intros bi0 bsi0 ki0 b0 os0 mk g' ext' gh' d' m3 m' fc' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25
             y28 y29 y30 y31 GIN0 LKi0 EO0 EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa WMb REPa XFa MUa F4a F4b.
      exact (KOK bi0 bsi0 ki0 b0 os0 mk g' ext' gh' d' m3 m' fc' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y24
               y25 y28 y29 y30 y31 GIN0 LKi0 EO0 EQd GH DKE' DS' DC' DA' (XW _ _ _ _ RP') FR' ST' WMa WMb REPa XFa MUa F4a
               F4b (comp_ibk_of_cpost st st m m' _ d' LB LBL LBL g sp tp lo B fc' X HR HIN HTP XNI RP')).
    - intros bi0 bsi0 ki0 b0 os0 mk rt' g' ext' gh' d2 m2 fc2 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30
             y31 GIN0 LKi0 EO0 EQd RTR GH DKE' DS' DC' DA' RP' FR' ST' WMa REPa XFa C76a.
      exact (KWR bi0 bsi0 ki0 b0 os0 mk rt' g' ext' gh' d2 m2 fc2 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29
               y30 y31 GIN0 LKi0 EO0 EQd RTR GH DKE' DS' DC' DA' (XW _ _ _ _ RP') FR' ST' WMa REPa XFa C76a
               (comp_ibk_of_cpost st st m m2 _ d2 LB LBL LBL g sp tp lo B fc2 X HR HIN HTP XNI RP')).
    - intros bi0 bsi0 ki0 b0 os0 mk g' ext' gh' d' m' fc' y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29
             y30 y31 GIN0 LKi0 EO0 EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa REPa XFa.
      exact (KCOR bi0 bsi0 ki0 b0 os0 mk g' ext' gh' d' m' fc' y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28
               y29 y30 y31 GIN0 LKi0 EO0 EQd GH DKE' DS' DC' DA' (XW _ _ _ _ RP') FR' ST' WMa REPa XFa
               (comp_ibk_of_cpost st st m m' _ d' LB LBL LBL g sp tp lo B fc' X HR HIN HTP XNI RP')).
  Qed.

   
  Definition comp_rr (g G : GS.gzst) : Prop :=
    WR.gz_wokwc G /\ (GzWriteRun.gz_wokw g -> GzWriteRun.gz_wokw G) /\ GS.gz_avail_in G <= GS.gz_avail_in g
    /\ GS.gz_have G = GS.gz_have g.

  

  Lemma comp_tail_OK :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word)
           (F : bvmap 5 word) (fc0 fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d dk : DS)
           (LB LBL : list block) (p : Z) (g g1 : GS.gzst) (flush : Z) (lo B : Z) (ext : list Z) (gf : GS.gzst)
           (ef : list Z)
           (gh' : ZH.zgS),
      0 <= flush <= 5 ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (fun a => GSP.gzfp (Lof d LBL) p g a /\ comp_notin (Lof d LBL) g a) lo m st dk m1 LBL fc B ->
      DState.d_sched32 dk = DState.d_sched32 d -> DState.d_cfg dk = DState.d_cfg d ->
      DState.d_alloc_n dk = DState.d_alloc_n d -> dk = ZK.zexit (ghost_of dk) d ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m1 dk LBL p g1 ->
      GS.gz_blks g1 = GS.gz_blks g -> GS.gz_in g1 = GS.gz_in g ->
      (forall b s, GS.gz_out g = Some (b, s) -> exists s1, GS.gz_out g1 = Some (b, s1)) ->
      (forall q0, GS.gz_next_in g = GS.GpBuf q0 -> exists q1, GS.gz_next_in g1 = GS.GpBuf q1) ->
      GS.gz_size g1 <> 0 -> GS.gz_direct g1 = 0 -> GS.gz_finish g1 = 0 ->
      negb (GS.gz_reset g1 =? 0) && (GS.gz_avail_in g1 =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
      comp_gpat m LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g1 ext -> comp_ext0 g1 ext ->
      comp_cin0 LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g1 ->
      comp_fl_endsx flush (WM.dfuel (comp_g0 g1)) (comp_g0 g1) ext = true ->
      WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g1)) (comp_g0 g1) ext flush 0 (ghost_of dk)
        = Prog.MRet ((WM.CoOk, gf, ef), gh') ->
      comp_rr g (if flush =? WM.ZW_FINISH then GS.gz_set_reset 1 gf else gf) ->
      implM DI.psegsS (GW.gz_comp_z g1 ext flush dk) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17 x18
                 x19 x20 x21 x22 x23 x24 x25 s10 s11 x28 x29 x30 x31)
            F (wz CW.COMP_f8) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31
           F fc0 fc m m1 j st d dk LB LBL p g g1 flush lo B ext gf ef gh'
           FLR WH PRE RP1 DS DC DA DKE FR1 ST1 WH1 BL1 EI1 EO1 GP1 SZ DR0 FN0 RS0 GPA EX0 NST ENDS DL RRG.
     
    destruct (dloop_mret (WM.dfuel (comp_g0 g1)) (comp_g0 g1) ext flush 0 (ghost_of dk)) as (r0 & gh0 & DL0 & LG).
    rewrite DL in DL0. injection DL0 as <- <-.
    set (G1 := if flush =? WM.ZW_FINISH then GS.gz_set_reset 1 gf else gf) in *.
    assert (MODEL : WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
                      g1 ext flush (ZH.gs0 dk) = Prog.MRet ((0, G1, ef), gh'))
      by exact (comp_x_deflok g1 ext flush dk gf ef gh' SZ DR0 FN0 RS0 DL).
    destruct RRG as (WKG1 & WRS & RAV & RHV).
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    apply (cd_lower _ _ _ CD_GE) in LOD.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    assert (LDk : Lof dk LBL = Lof d LBL).
    { assert (DB : DState.d_blocks dk = DState.d_blocks d)
        by (clear - DKE; rewrite DKE; unfold ZK.zexit; destruct d; reflexivity).
      rewrite DB. reflexivity. }
     
    set (X := fun a => GSP.gzfp (Lof d LBL) p g a /\ comp_notin (Lof d LBL) g a) in *.
    assert (XIN : forall a, X a -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN (proj1 Ha))).
    assert (XSB : forall a, p <= a < p + 248 -> X a)
      by (intros a Ha; split; [left; exact Ha| exact (comp_notin_state m _ p g a REP Ha)]).
    assert (XOWN : forall b0 k a, In b0 (GSP.gz_owned g1) -> (forall s0, GS.gz_in g1 <> Some (b0, s0)) ->
                     Lof dk LBL b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k -> X a).
    { intros b0 k a Hb Hn Lk Hr. rewrite LDk in Lk. unfold GSP.gz_owned in Hb. rewrite BL1 in Hb.
      assert (Hn' : forall s0, GS.gz_in g <> Some (b0, s0)) by (intros sx0 E0; apply (Hn sx0); rewrite EI1; exact E0).
      split; [exact (comp_xown_fp m _ p g REP b0 k a Hb Lk Hr)|].
      intros b1 s1' k1 E1 L1 Hr1.
      assert (NE : b0 <> b1) by (intros <-; exact (Hn' s1' E1)).
      destruct (comp_blks_disj st m _ LB LBL g b0 b1 k k1 HR HIN (comp_owned_blks g b0 Hb)
                  (comp_owned_blks g b1 (GSP.in_owned_in g b1 s1' E1)) NE Lk L1) as [H|H];
        clear - H Hr Hr1; lia. }
    assert (XNI : forall a, X a -> comp_notin (Lof d LBL) g a) by (intros a Ha; exact (proj2 Ha)).
    assert (XW : forall d' m' LBL' fc', cpost sp tp LB LBL X lo m st d' m' LBL' fc' B ->
                   cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st d' m' LBL' fc' B).
    { intros d' m' LBL' fc' H.
      exact (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL X _ lo m st d' m' LBL' fc' B H (fun x Hx => proj1 Hx)). }
    unfold GW.gz_comp_z.
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free DI.psegsS _ ZHooksD.G0 _ dk (0, G1, ef) gh'); [exact MODEL| exact LG|].
    apply (comp_walk_f8 _ ra sp gp tp fc0 fc m st d LB LBL lo B X p flush ext g1
             [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m1 dk F);
      [exact FLR| exact PRE| exact RP1| exact XIN| exact XSB| exact XOWN| exact DS| exact DC| exact DA| exact DKE|
       exact FR1| reflexivity| exact ST1| exact WH1| exact SZ| exact DR0| exact RS0|
       exact (comp_gpat_weaken _ _ _ _ X _ g1 ext (fun x HX => proj1 HX) GPA)| exact EX0|
       exact (comp_cin0_weaken _ _ _ X _ g1 (fun x HX => proj1 HX) NST)| exact ENDS| | | ].
    -  
      intros bi bsi ki b os mk g' ext' gh'' d' m3 m' fc' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29
             y30 y31 GIN1 LKi EO1' EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa WMb REPa XFa MUa F4a F4b.
      rewrite DL in EQd. injection EQd as <- <- <-.
      rewrite LDk in LKi, REPa.
      assert (GIN : GS.gz_in g = Some (bi, bsi)) by (rewrite <- EI1; exact GIN1).
      assert (IBK : comp_ibk (Lof d LBL) g m m')
        by exact (comp_ibk_of_cpost st st m m' _ d' LB LBL LBL g sp tp lo B fc' X HR HIN HTP XNI RP').
      apply XW in RP'.
      pose proof RP' as ((MI' & _) & _).
      eapply (CW.comp_epi _ (bv_unsigned sp) lo j); [exact MI'| exact ST'| clear - LOD; lia| exact FR'|].
      intros STF. rewrite wz_unsigned.
      apply evt_done.
      assert (DD : ZK.zexit gh' dk = d').
      { rewrite DKE, comp_zexit_zexit, GH. symmetry. exact DKE'. }
      rewrite DD.
      assert (DB : DState.d_blocks d' = DState.d_blocks d).
      { clear - DKE'. rewrite DKE'. unfold ZK.zexit. destruct d. reflexivity. }
      assert (LD' : Lof d' LBL = Lof d LBL) by (rewrite DB; reflexivity).
       
      pose proof XFa as (WVf & BLf & EIf & (osf & EOf) & (nif & C136f & CBf & CAf) & GPf).
      rewrite BL1 in BLf.
      pose proof WVf as (MDf & _ & _ & _ & _ & (zf & dsf & ESf & _ & _ & _) & (bf & osf' & qf & EOf' & _ & _ & EQf & NXf & _)
                         & _ & _).
      assert (IHf : GSP.gz_in_heap (Lof d LBL) gf LBL) by exact (comp_in_heap_blks _ g gf LBL BLf HIN).
      assert (AG104 : forall a, 0 <= a < 2^64 -> ~ (p + 104 <= a < p + 108) -> m' (wa a) = m3 (wa a)).
      { intros a Hr Ha. apply MUa. cbn [FR.outside]. rewrite LM.wa_unsigned by (clear - Hr; lia).
        split; [exact Ha| exact I]. }
      assert (AGf : forall a, GSP.gzfp (Lof d LBL) p gf a -> ~ (p + 104 <= a < p + 108) -> m' (wa a) = m3 (wa a)).
      { intros a Hfp Ha. pose proof (comp_gzfp_below_r2 st m m3 _ LB LBL p gf a HR REPa IHf Hfp) as Hb.
        apply AG104; [clear - Hb HAH; lia| exact Ha]. }
      assert (REPf : GSP.gzrep DI.psegsS gz_defrep gz_infrep m' (Lof d LBL) p G1).
      { unfold G1. destruct (Z.eqb_spec flush WM.ZW_FINISH) as [E4|N4].
        - exact (comp_gzrep_reset1 m3 m' (Lof d LBL) p gf zf dsf qf REPa WMb MDf ESf EQf ltac:(clear - NXf; lia)
                   AGf (F4a E4)).
        - rewrite (F4b N4). exact REPa. }
      assert (G1F : GS.gz_blks G1 = GS.gz_blks gf /\ GS.gz_in G1 = GS.gz_in gf /\ GS.gz_out G1 = GS.gz_out gf
                    /\ GS.gz_next_in G1 = GS.gz_next_in gf)
        by (unfold G1; destruct (flush =? WM.ZW_FINISH); repeat split; reflexivity).
      destruct G1F as (BLG & EIG & EOG & NQG).
      assert (C1361 : rw_cells DI.psegsS m' (p + 136) [C8 (wz nif)]).
      { apply (GSP.rw_cells_agree DI.psegsS m3 m' _ _ C136f WMb). intros a Ha. cbn [cells_size csize] in Ha.
        apply AG104; [clear - Ha PB HAH; lia| clear - Ha; lia]. }
      assert (CELL : GS.gz_size G1 <> 0 -> exists b0 s0' k0, GS.gz_in G1 = Some (b0, s0') /\ Lof d' LBL b0 = Some k0
                       /\ rw_cells DI.psegsS m' (p + 136) [GSP.c8 (GSP.gz_ptr_val (blk_addr k0) (GS.gz_next_in G1))]).
      { intros _. exists bi, bsi, ki. split; [rewrite EIG; exact EIf|]. split; [rewrite LD'; exact LKi|].
        rewrite NQG. match goal with |- context [GS.gz_next_in ?h] => destruct (GS.gz_next_in h) as [qf'|af] eqn:NQf end;
          cbn [GSP.gz_ptr_val GSP.c8];
          [destruct (CBf qf' NQf) as (NIQf & _); rewrite <- NIQf; exact C1361|
           rewrite (comp_wz_mod nif af (CAf af ltac:(first [exact NQf| reflexivity]))) in C1361; exact C1361]. }
      assert (IH1 : GSP.gz_in_heap (Lof d LBL) G1 LBL) by exact (comp_in_heap_blks _ g G1 LBL (eq_trans BLG BLf) HIN).
      pose proof WKG1 as ((MD1 & _) & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_c_post5, GW.gz_w_post.
      do 14 eexists. exists F, fc', m', LBL.
      split; [reflexivity|].
      split; [exact RP'|].
      split; [intros x e H; left; rewrite DB; exact H|].
      split; [intros x e k0 H1 H2 H3; exact (BMAP_IN _ _ _ _ H3)|].
      split.
      { split; [exact MD1|]. split; [rewrite LD'; exact REPf|]. split; [rewrite RHV; exact HV|].
        split; [split; [exact WKG1| exact CELL]| rewrite LD'; exact IH1]. }
      split.
      { split.
        - intros b0 s0' E0. rewrite GIN in E0. injection E0 as <- <-. exists bsi.
          split; [rewrite EIG; exact EIf| rewrite LD'; reflexivity].
        - intros b0 s0' E0. destruct (EO1 b0 s0' E0) as (s1g & E1g). rewrite EO1' in E1g. injection E1g as <- _.
          exists osf. split; [rewrite EOG; exact EOf| rewrite LD'; reflexivity]. }
      split.
      { intros (_ & _ & _ & (WKs & _) & _). pose proof (WRS WKs) as WKW1.
        split; [exact MD1|]. split; [rewrite LD'; exact REPf|]. split; [rewrite RHV; exact HV|].
        split; [split; [exact WKW1| exact CELL]| rewrite LD'; exact IH1]. }
      split; [exact RAV|].
      split; [intros q2 H2 _; rewrite NQG; destruct (GP1 q2 H2) as (q3 & H3); exact (GPf q3 H3)|].
      exact IBK.
    -  
      intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoWrite _, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
    -  
      intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoCorrupt, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
  Qed.

  

  Lemma comp_tail_Cor :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word)
           (F : bvmap 5 word) (fc0 fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d dk : DS)
           (LB LBL : list block) (p : Z) (g g1 : GS.gzst) (flush : Z) (lo B : Z) (ext : list Z) (gf : GS.gzst)
           (ef : list Z) (gh' : ZH.zgS),
      0 <= flush <= 5 ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (fun a => GSP.gzfp (Lof d LBL) p g a /\ comp_notin (Lof d LBL) g a) lo m st dk m1 LBL fc B ->
      DState.d_sched32 dk = DState.d_sched32 d -> DState.d_cfg dk = DState.d_cfg d ->
      DState.d_alloc_n dk = DState.d_alloc_n d -> dk = ZK.zexit (ghost_of dk) d ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m1 dk LBL p g1 ->
      GS.gz_blks g1 = GS.gz_blks g -> GS.gz_in g1 = GS.gz_in g ->
      (forall b s, GS.gz_out g = Some (b, s) -> exists s1, GS.gz_out g1 = Some (b, s1)) ->
      (forall q0, GS.gz_next_in g = GS.GpBuf q0 -> exists q1, GS.gz_next_in g1 = GS.GpBuf q1) ->
      GS.gz_size g1 <> 0 -> GS.gz_direct g1 = 0 -> GS.gz_finish g1 = 0 ->
      negb (GS.gz_reset g1 =? 0) && (GS.gz_avail_in g1 =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
      comp_gpat m LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g1 ext -> comp_ext0 g1 ext ->
      comp_cin0 LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g1 ->
      comp_fl_endsx flush (WM.dfuel (comp_g0 g1)) (comp_g0 g1) ext = true ->
      WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g1)) (comp_g0 g1) ext flush 0 (ghost_of dk)
        = Prog.MRet ((WM.CoCorrupt, gf, ef), gh') ->
      gz_keep7 g g1 ->
      (forall (g2 : GS.gzst) (gh : ZH.zgS),
         GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT) gh' = Prog.MRet (g2, gh) ->
         WR.gz_wokwc g2 /\ (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g -> WR.gz_wokw g2)
         /\ GS.gz_avail_in g2 <= GS.gz_avail_in g) ->
      implM DI.psegsS (GW.gz_comp_z g1 ext flush dk) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17 x18
                 x19 x20 x21 x22 x23 x24 x25 s10 s11 x28 x29 x30 x31)
            F (wz CW.COMP_f8) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31
           F fc0 fc m m1 j st d dk LB LBL p g g1 flush lo B ext gf ef gh'
           FLR WH PRE RP1 DS DC DA DKE FR1 ST1 WH1 BL1 EI1 EO1 GP1 SZ DR0 FN0 RS0 GPA EX0 NST ENDS DL K71 RES0.
    pose proof (keep7_trans _ _ _ K71 (keep7_trans _ _ _ (comp_g0_keep7 g1) (dloop_keep7 _ _ _ _ _ _ _ _ _ _ DL)))
      as K7.
    destruct (dloop_sc _ _ _ _ _ _ _ _ DL) as (SG1 & CG1 & LG1).
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    destruct gh' as [tk1 sc1 cf1 sy1 er1 lg1].
    cbn [ZH.gs_log ZH.gs_sched32 ZH.gs_cfg ghost_of] in LG1, SG1, CG1. subst lg1 sc1 cf1.
    pose (GH1 := ZH.mkGS tk1 (DState.d_sched32 dk) (DState.d_cfg dk) sy1 er1 []).
    pose (ME := fun (_ : unit) (hk : ZH.gzhooks ZH.zgS) =>
                  ZIface.sbind (GzErrorS.gz_error_h hk gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT))
                    (fun g2 => ZIface.sret (-1, g2, ef))).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    apply (cd_lower _ _ _ CD_GE) in LOD.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    assert (LDk : Lof dk LBL = Lof d LBL).
    { assert (DB : DState.d_blocks dk = DState.d_blocks d)
        by (clear - DKE; rewrite DKE; unfold ZK.zexit; destruct d; reflexivity).
      rewrite DB. reflexivity. }
     
    set (X := fun a => GSP.gzfp (Lof d LBL) p g a /\ comp_notin (Lof d LBL) g a) in *.
    assert (XIN : forall a, X a -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN (proj1 Ha))).
    assert (XSB : forall a, p <= a < p + 248 -> X a)
      by (intros a Ha; split; [left; exact Ha| exact (comp_notin_state m _ p g a REP Ha)]).
    assert (XOWN : forall b0 k a, In b0 (GSP.gz_owned g1) -> (forall s0, GS.gz_in g1 <> Some (b0, s0)) ->
                     Lof dk LBL b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k -> X a).
    { intros b0 k a Hb Hn Lk Hr. rewrite LDk in Lk. unfold GSP.gz_owned in Hb. rewrite BL1 in Hb.
      assert (Hn' : forall s0, GS.gz_in g <> Some (b0, s0)) by (intros sx0 E0; apply (Hn sx0); rewrite EI1; exact E0).
      split; [exact (comp_xown_fp m _ p g REP b0 k a Hb Lk Hr)|].
      intros b1 s1' k1 E1 L1 Hr1.
      assert (NE : b0 <> b1) by (intros <-; exact (Hn' s1' E1)).
      destruct (comp_blks_disj st m _ LB LBL g b0 b1 k k1 HR HIN (comp_owned_blks g b0 Hb)
                  (comp_owned_blks g b1 (GSP.in_owned_in g b1 s1' E1)) NE Lk L1) as [H|H];
        clear - H Hr Hr1; lia. }
    assert (XNI : forall a, X a -> comp_notin (Lof d LBL) g a) by (intros a Ha; exact (proj2 Ha)).
    assert (XW : forall d' m' LBL' fc', cpost sp tp LB LBL X lo m st d' m' LBL' fc' B ->
                   cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st d' m' LBL' fc' B).
    { intros d' m' LBL' fc' H.
      exact (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL X _ lo m st d' m' LBL' fc' B H (fun x Hx => proj1 Hx)). }
     
    unfold GW.gz_comp_z.
    rewrite (zliftS_ext_gs0 _ (fun hk => ZIface.sbind ((fun _ _ => Prog.MRet (tt, GH1)) hk) (fun a => ME a hk)) dk).
    2: { cbv beta. rewrite (comp_x_deflcor g1 ext flush dk gf ef _ SZ DR0 FN0 RS0 DL). reflexivity. }
    destruct (gz_error_ret_run gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT) (fun g2 => (-1, g2, ef)) GH1)
      as (a2' & gh2 & E2 & S2 & C2).
    destruct gh2 as [tk2 sc2 cf2 sy2 er2 lg2]. cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. unfold GH1 in S2, C2.
    cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. subst sc2 cf2.
    match goal with |- implM _ _ _ ?POST ?MS0 =>
      refine (ZK.zliftS_seq raw_malloc raw_free DI.psegsS _ _ ZHooksD.G0 (fun _ _ => Prog.MRet (tt, GH1)) ME dk tt tk1 sy1
                er1 [] a2' tk2 sy2 er2 lg2 st
                (fun r s ms => implM DI.psegsS (ZH.zliftS raw_malloc raw_free ZHooksD.G0 (ME (fst r)) (snd r)) s POST ms)
                POST MS0 eq_refl _ _ (fun d1 s1 ms1 H => H))
    end.
    { intros l. exact (lfr_gz_error_ret gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT) (fun g2 => (-1, g2, ef)) _ _ _ E2 l). }
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free DI.psegsS _ ZHooksD.G0 _ dk tt GH1); [reflexivity| reflexivity|].
    apply (comp_walk_f8 _ ra sp gp tp fc0 fc m st d LB LBL lo B X p flush ext g1
             [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m1 dk F);
      [exact FLR| exact PRE| exact RP1| exact XIN| exact XSB| exact XOWN| exact DS| exact DC| exact DA| exact DKE|
       exact FR1| reflexivity| exact ST1| exact WH1| exact SZ| exact DR0| exact RS0|
       exact (comp_gpat_weaken _ _ _ _ X _ g1 ext (fun x HX => proj1 HX) GPA)| exact EX0|
       exact (comp_cin0_weaken _ _ _ X _ g1 (fun x HX => proj1 HX) NST)| exact ENDS| | | ].
    -  
      intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoOk, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
    -  
      intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoWrite _, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
    -  
      intros bi bsi ki b os mk g' ext' gh'' d' m' fc' y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31
             GIN1 LKi EO EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa REPa XFa.
      rewrite DL in EQd. injection EQd as <- <- <-.
      rewrite LDk in LKi, REPa.
      assert (GIN : GS.gz_in g = Some (bi, bsi)) by (rewrite <- EI1; exact GIN1).
      assert (IBK : comp_ibk (Lof d LBL) g m m')
        by exact (comp_ibk_of_cpost st st m m' _ d' LB LBL LBL g sp tp lo B fc' X HR HIN HTP XNI RP').
      apply XW in RP'.
      pose proof RP' as ((MI' & _) & _).
      apply (CW.comp_cp _ p m' F fc').
      apply CW.comp_ecall2d4.
      apply evt_done.
      cbv beta. cbn [fst snd]. unfold ME. cbv beta.
      assert (ED : ZK.zexit GH1 dk = d').
      { unfold GH1. rewrite GH. rewrite DKE at 1. rewrite comp_zexit_zexit. symmetry. exact DKE'. }
      rewrite ED.
      assert (DB : DState.d_blocks d' = DState.d_blocks d)
        by (clear - DKE'; rewrite DKE'; unfold ZK.zexit; destruct d; reflexivity).
      pose proof XFa as (WVf & BLf & EIf & (osf & EOf) & (nif & C136f & CBf & CAf) & GPf).
      eapply (comp_err_tail true WM.ZW_STREAM_ERROR WM.MSG_CORRUPT ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fc'
                m st d LB LBL lo B p g gf ef j m' d' F (wz CW.COMP_MSGC) _ _ _ _ _ _ _ _ _ (wz (p + 136)));
        [exact PRE| exact WH| clear - PB; lia| clear - PB; lia| intros HE; vm_compute in HE; discriminate HE|
         unfold GS.gz_s32, WM.ZW_STREAM_ERROR; clear; lia| vm_compute; reflexivity| | | | | | exact RP'| exact DS'|
         exact DC'| exact DA'| exact DB| exact FR'| exact ST'| exact MI'| exact REPa|
         intros FBL; exact (comp_cor_msg st m m' LB LBL (Z_to_bv 64 (bv_unsigned sp - 96)) tp _ p gf HR MI' REPa FBL)|
         exact IBK].
      +  
        destruct K7 as (Km & Kh & Ks & Ki & Kg & Ke & Kf).
        exact (conj Km (conj Kh (conj Ks (conj Ki (conj Kg (conj Ke (conj (eq_trans BLf BL1) Kf))))))).
      +  
        intros b5 s5' E5. destruct (EO1 b5 s5' E5) as (s6x & E6). rewrite EO in E6. injection E6 as <- _.
        exists osf. exact EOf.
      +  
        intros g2 gh E. change (ZH.gs0 d') with (ghost_of d') in E. rewrite <- GH in E. exact (RES0 g2 gh E).
      + intros q2 H2 _. destruct (GP1 q2 H2) as (q3 & H3). exact (GPf q3 H3).
      + intros _. exists bi, bsi, ki. split; [exact EIf|]. split; [exact LKi|].
        match goal with |- context [GS.gz_next_in ?h] => destruct (GS.gz_next_in h) as [qf'|af] eqn:NQf end;
          cbn [GSP.gz_ptr_val GSP.c8];
          [destruct (CBf qf' NQf) as (NIQf & _); rewrite <- NIQf; exact C136f|
           rewrite (comp_wz_mod nif af (CAf af ltac:(first [exact NQf| reflexivity]))) in C136f; exact C136f].
  Qed.

  

  Lemma comp_tail_Wr :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word)
           (F : bvmap 5 word) (fc0 fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d dk : DS)
           (LB LBL : list block) (p : Z) (g g1 : GS.gzst) (flush : Z) (lo B : Z) (ext : list Z) (rt : Z) (gf : GS.gzst)
           (ef : list Z) (gh' : ZH.zgS),
      0 <= flush <= 5 ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (fun a => GSP.gzfp (Lof d LBL) p g a /\ comp_notin (Lof d LBL) g a) lo m st dk m1 LBL fc B ->
      DState.d_sched32 dk = DState.d_sched32 d -> DState.d_cfg dk = DState.d_cfg d ->
      DState.d_alloc_n dk = DState.d_alloc_n d -> dk = ZK.zexit (ghost_of dk) d ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m1 dk LBL p g1 ->
      GS.gz_blks g1 = GS.gz_blks g -> GS.gz_in g1 = GS.gz_in g ->
      (forall b s, GS.gz_out g = Some (b, s) -> exists s1, GS.gz_out g1 = Some (b, s1)) ->
      (forall q0, GS.gz_next_in g = GS.GpBuf q0 -> exists q1, GS.gz_next_in g1 = GS.GpBuf q1) ->
      GS.gz_size g1 <> 0 -> GS.gz_direct g1 = 0 -> GS.gz_finish g1 = 0 ->
      negb (GS.gz_reset g1 =? 0) && (GS.gz_avail_in g1 =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
      comp_gpat m LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g1 ext -> comp_ext0 g1 ext ->
      comp_cin0 LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g1 ->
      comp_fl_endsx flush (WM.dfuel (comp_g0 g1)) (comp_g0 g1) ext = true ->
      WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g1)) (comp_g0 g1) ext flush 0 (ghost_of dk)
        = Prog.MRet ((WM.CoWrite rt, gf, ef), gh') ->
      gz_keep7 g g1 ->
      (forall (g2 : GS.gzst) (gh : ZH.zgS),
         GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) (comp_wrg flush rt (ZH.gs_errno gh') gf) WM.ZW_ERRNO
           (Some (StrError.strerror_m (ZH.gs_errno gh'))) gh' = Prog.MRet (g2, gh) ->
         WR.gz_wokwc g2 /\ (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g -> WR.gz_wokw g2)
         /\ GS.gz_avail_in g2 <= GS.gz_avail_in g) ->
      implM DI.psegsS (GW.gz_comp_z g1 ext flush dk) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17 x18
                 x19 x20 x21 x22 x23 x24 x25 s10 s11 x28 x29 x30 x31)
            F (wz CW.COMP_f8) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31
           F fc0 fc m m1 j st d dk LB LBL p g g1 flush lo B ext rt gf ef gh'
           FLR WH PRE RP1 DS DC DA DKE FR1 ST1 WH1 BL1 EI1 EO1 GP1 SZ DR0 FN0 RS0 GPA EX0 NST ENDS DL K71 RES0.
    pose proof (keep7_trans _ _ _ K71 (keep7_trans _ _ _ (comp_g0_keep7 g1) (dloop_keep7 _ _ _ _ _ _ _ _ _ _ DL)))
      as K7.
    destruct (dloop_sc _ _ _ _ _ _ _ _ DL) as (SG1 & CG1 & LG1).
    pose proof (dloop_errno _ _ _ _ _ _ _ _ _ _ DL) as ER1.
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    destruct gh' as [tk1 sc1 cf1 sy1 er1 lg1].
    cbn [ZH.gs_log ZH.gs_sched32 ZH.gs_cfg ZH.gs_errno ghost_of] in LG1, SG1, CG1, ER1, RES0. subst lg1 sc1 cf1.
    pose (GH1 := ZH.mkGS tk1 (DState.d_sched32 dk) (DState.d_cfg dk) sy1 er1 []).
    pose (G1 := comp_wrg flush rt er1 gf).
    pose (ME := fun (_ : unit) (hk : ZH.gzhooks ZH.zgS) =>
                  ZIface.sbind (GzErrorS.gz_error_h hk G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)))
                    (fun g2 => ZIface.sret (-1, g2, ef))).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    apply (cd_lower _ _ _ CD_GE) in LOD.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    assert (LDk : Lof dk LBL = Lof d LBL).
    { assert (DB : DState.d_blocks dk = DState.d_blocks d)
        by (clear - DKE; rewrite DKE; unfold ZK.zexit; destruct d; reflexivity).
      rewrite DB. reflexivity. }
     
    set (X := fun a => GSP.gzfp (Lof d LBL) p g a /\ comp_notin (Lof d LBL) g a) in *.
    assert (XIN : forall a, X a -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN (proj1 Ha))).
    assert (XSB : forall a, p <= a < p + 248 -> X a)
      by (intros a Ha; split; [left; exact Ha| exact (comp_notin_state m _ p g a REP Ha)]).
    assert (XOWN : forall b0 k a, In b0 (GSP.gz_owned g1) -> (forall s0, GS.gz_in g1 <> Some (b0, s0)) ->
                     Lof dk LBL b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k -> X a).
    { intros b0 k a Hb Hn Lk Hr. rewrite LDk in Lk. unfold GSP.gz_owned in Hb. rewrite BL1 in Hb.
      assert (Hn' : forall s0, GS.gz_in g <> Some (b0, s0)) by (intros sx0 E0; apply (Hn sx0); rewrite EI1; exact E0).
      split; [exact (comp_xown_fp m _ p g REP b0 k a Hb Lk Hr)|].
      intros b1 s1' k1 E1 L1 Hr1.
      assert (NE : b0 <> b1) by (intros <-; exact (Hn' s1' E1)).
      destruct (comp_blks_disj st m _ LB LBL g b0 b1 k k1 HR HIN (comp_owned_blks g b0 Hb)
                  (comp_owned_blks g b1 (GSP.in_owned_in g b1 s1' E1)) NE Lk L1) as [H|H];
        clear - H Hr Hr1; lia. }
    assert (XNI : forall a, X a -> comp_notin (Lof d LBL) g a) by (intros a Ha; exact (proj2 Ha)).
    assert (XW : forall d' m' LBL' fc', cpost sp tp LB LBL X lo m st d' m' LBL' fc' B ->
                   cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st d' m' LBL' fc' B).
    { intros d' m' LBL' fc' H.
      exact (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL X _ lo m st d' m' LBL' fc' B H (fun x Hx => proj1 Hx)). }
     
    unfold GW.gz_comp_z.
    rewrite (zliftS_ext_gs0 _ (fun hk => ZIface.sbind ((fun _ _ => Prog.MRet (tt, GH1)) hk) (fun a => ME a hk)) dk).
    2: { cbv beta. rewrite (comp_x_deflwr g1 ext flush dk rt gf ef _ SZ DR0 FN0 RS0 DL). reflexivity. }
    destruct (gz_error_ret_run G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)) (fun g2 => (-1, g2, ef)) GH1)
      as (a2' & gh2 & E2 & S2 & C2).
    destruct gh2 as [tk2 sc2 cf2 sy2 er2 lg2]. cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. unfold GH1 in S2, C2.
    cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. subst sc2 cf2.
    match goal with |- implM _ _ _ ?POST ?MS0 =>
      refine (ZK.zliftS_seq raw_malloc raw_free DI.psegsS _ _ ZHooksD.G0 (fun _ _ => Prog.MRet (tt, GH1)) ME dk tt tk1 sy1
                er1 [] a2' tk2 sy2 er2 lg2 st
                (fun r s ms => implM DI.psegsS (ZH.zliftS raw_malloc raw_free ZHooksD.G0 (ME (fst r)) (snd r)) s POST ms)
                POST MS0 eq_refl _ _ (fun d1 s1 ms1 H => H))
    end.
    { intros l. exact (lfr_gz_error_ret G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)) (fun g2 => (-1, g2, ef)) _ _ _ E2 l). }
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free DI.psegsS _ ZHooksD.G0 _ dk tt GH1); [reflexivity| reflexivity|].
    apply (comp_walk_f8 _ ra sp gp tp fc0 fc m st d LB LBL lo B X p flush ext g1
             [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m1 dk F);
      [exact FLR| exact PRE| exact RP1| exact XIN| exact XSB| exact XOWN| exact DS| exact DC| exact DA| exact DKE|
       exact FR1| reflexivity| exact ST1| exact WH1| exact SZ| exact DR0| exact RS0|
       exact (comp_gpat_weaken _ _ _ _ X _ g1 ext (fun x HX => proj1 HX) GPA)| exact EX0|
       exact (comp_cin0_weaken _ _ _ X _ g1 (fun x HX => proj1 HX) NST)| exact ENDS| | | ].
    -  
      intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoOk, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
    -  
      intros bi bsi ki b os mk rt' g' ext' gh'' d2 m2 fc2 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30 y31
             GIN1 LKi EO EQd RTR GH DKE2 DS2 DC2 DA2 RP2 FR2 ST2 WMk REPa XFa C76a.
      rewrite DL in EQd. injection EQd as <- <- <- <-.
      rewrite LDk in LKi, REPa.
      assert (GIN : GS.gz_in g = Some (bi, bsi)) by (rewrite <- EI1; exact GIN1).
      assert (IBK : comp_ibk (Lof d LBL) g m m2)
        by exact (comp_ibk_of_cpost st st m m2 _ d2 LB LBL LBL g sp tp lo B fc2 X HR HIN HTP XNI RP2).
      apply XW in RP2.
      pose proof RP2 as ((MI2 & _) & _).
      assert (ED2 : ZK.zexit GH1 dk = d2).
      { unfold GH1. rewrite GH. rewrite DKE at 1. rewrite comp_zexit_zexit. symmetry. exact DKE2. }
      assert (EER : er1 = DslZlibS.zt_errno (DState.d_t d2)) by (apply (f_equal ZH.gs_errno) in GH; exact GH).
      assert (DB2 : DState.d_blocks d2 = DState.d_blocks d)
        by (clear - DKE2; rewrite DKE2; unfold ZK.zexit; destruct d; reflexivity).
      pose proof XFa as (WVf & BLf0 & EIf & (osf & EOf) & (nif & C136f & CBf & CAf) & GPf).
      assert (BLf : GS.gz_blks gf = GS.gz_blks g) by exact (eq_trans BLf0 BL1).
      pose proof WVf as (MDf & _ & _ & _ & _ & (zf & dsf & ESf & _ & _ & _) & (bf & osf' & qf & EOf' & _ & _ & EQf & NXf & _)
                         & _ & _).
      assert (NXq : GS.gz_next gf <= qf) by (clear - NXf; lia).
      assert (IHf : GSP.gz_in_heap (Lof d LBL) gf LBL) by exact (comp_in_heap_blks _ g gf LBL BLf HIN).
      destruct (comp_rfcells m2 _ p gf REPa MDf) as (C104a & C108a).
      assert (XINf : forall a, GSP.gzfp (Lof d LBL) p g a -> GC.gz_in_blks (LB ++ LBL) a)
        by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN Ha)).
      eapply (comp_werr_preL _ ra sp gp tp fc0 fc2 m st d LB LBL lo B (GSP.gzfp (Lof d LBL) p g) p flush rt _ _
                [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m2 d2 F);
        [exact PRE| exact RP2| exact XINf| intros a Ha; left; exact Ha| exact DS2| exact DC2| exact DA2|
         clear - PB; lia| clear - PB; lia| exact FR2| reflexivity| exact ST2| exact MI2| exact C76a| exact C104a|
         exact C108a| exact FLR| exact RTR| rewrite <- EER; exact ER1|].
      intros m3 m4 b0 MU3 WM3 C763 M32 M43 MR MF WM4 MI4 RP4 FR4 ST4 B1 B2 BA.
      apply CW.comp_ecall288.
      apply evt_done. cbv beta. cbn [fst snd]. rewrite ED2. unfold ME. cbv beta.
      rewrite <- EER in C763, M32, B2, BA.
       
      assert (REP3 : GSP.gzrep DI.psegsS gz_defrep gz_infrep m3 (Lof d LBL) p
                       (if er1 =? WM.EAGAIN_W then GS.gz_set_again 1 gf else gf)).
      { change WM.EAGAIN_W with 11. revert C763 M32. destruct (Z.eqb_spec er1 11) as [E11|N11]; intros C763 M32.
        - refine (comp_gzrep_again1 m2 m3 (Lof d LBL) p gf zf dsf qf REPa WM3 MDf ESf EQf NXq _ C763).
          intros a Hfp Ha. apply (munch1_agree _ _ m2 m3 MU3); [| exact Ha].
          pose proof (comp_gzfp_below_r2 st m m2 _ LB LBL p gf a HR REPa IHf Hfp) as Hb. clear - Hb HAH; lia.
        - rewrite (M32 N11). exact REPa. }
      set (g3 := if er1 =? WM.EAGAIN_W then GS.gz_set_again 1 gf else gf) in REP3.
      assert (G3F : GS.gz_mode g3 = GS.GZ_WRITE /\ GS.gz_strm g3 = GS.GzDef zf dsf /\ GS.gz_next_out g3 = GS.GpBuf qf
                    /\ GS.gz_next g3 <= qf /\ (forall a, GSP.gzfp (Lof d LBL) p g3 a -> GSP.gzfp (Lof d LBL) p gf a)).
      { unfold g3. destruct (er1 =? WM.EAGAIN_W);
          (split; [exact MDf|]); (split; [exact ESf|]); (split; [exact EQf|]); (split; [exact NXq| intros a H; exact H]). }
      assert (G1E : G1 = if flush =? 4 then (if rt =? 1 then GS.gz_set_reset 1 g3 else GS.gz_set_finish 1 g3) else g3)
        by reflexivity.
       
      assert (REP4 : GSP.gzrep DI.psegsS gz_defrep gz_infrep m4 (Lof d LBL) p G1).
      { rewrite G1E. destruct G3F as (MD3 & ES3 & EQ3 & NX3 & FP3).
        destruct (Z.eqb_spec flush 4) as [F4|F4]; [destruct (Z.eqb_spec rt 1) as [R1|R1]|].
        - destruct (MR F4 R1) as (MU4 & C4a).
          refine (comp_gzrep_reset1 m3 m4 (Lof d LBL) p g3 zf dsf qf REP3 WM4 MD3 ES3 EQ3 NX3 _ C4a).
          intros a Hfp Ha. apply (munch1_agree _ _ m3 m4 MU4); [| exact Ha].
          pose proof (comp_gzfp_below_r2 st m m2 _ LB LBL p gf a HR REPa IHf (FP3 a Hfp)) as Hb. clear - Hb HAH; lia.
        - destruct (MF F4 R1) as (MU4 & C4a).
          refine (comp_gzrep_finish1 m3 m4 (Lof d LBL) p g3 zf dsf qf REP3 WM4 MD3 ES3 EQ3 NX3 _ C4a).
          intros a Hfp Ha. apply (munch1_agree _ _ m3 m4 MU4); [| exact Ha].
          pose proof (comp_gzfp_below_r2 st m m2 _ LB LBL p gf a HR REPa IHf (FP3 a Hfp)) as Hb. clear - Hb HAH; lia.
        - rewrite (M43 F4). exact REP3. }
       
      assert (AG24 : forall a, 0 <= a < 2^64 -> ~ (p + 76 <= a < p + 112) -> m4 (wa a) = m2 (wa a)).
      { intros a Hr Ha.
        assert (E43 : m4 (wa a) = m3 (wa a)).
        { destruct (Z.eq_dec flush 4) as [F4|F4]; [destruct (Z.eq_dec rt 1) as [R1|R1]|].
          - exact (munch1_agree _ _ m3 m4 (proj1 (MR F4 R1)) a Hr ltac:(clear - Ha; lia)).
          - exact (munch1_agree _ _ m3 m4 (proj1 (MF F4 R1)) a Hr ltac:(clear - Ha; lia)).
          - rewrite (M43 F4). reflexivity. }
        rewrite E43. exact (munch1_agree _ _ m2 m3 MU3 a Hr ltac:(clear - Ha; lia)). }
      assert (C1364 : rw_cells DI.psegsS m4 (p + 136) [C8 (wz nif)]).
      { apply (GSP.rw_cells_agree DI.psegsS m2 m4 _ _ C136f (FR.wmono_trans DI.psegsS _ _ _ WM3 WM4)).
        intros a Ha. cbn [cells_size csize] in Ha. apply AG24; clear - Ha PB HAH; lia. }
      destruct (comp_wrg_fields flush rt er1 gf) as ((Wm & Wh & Ws & Wi & Wo & Wg & We & Wb & Wf) & WN & WA).
       
      assert (IBK4 : comp_ibk (Lof d LBL) g m m4).
      { apply (comp_ibk_trans _ g m m2 m4 IBK).
        apply (comp_ibk_state st m m2 m4 _ LB LBL p g HR HIN REP).
        intros a Ha Hp. apply AG24; [clear - Ha HAH; lia| clear - Hp; lia]. }
      eapply (comp_err_tail false WM.ZW_ERRNO (StrError.strerror_m er1) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                fc0 fc2 m st d LB LBL lo B p g G1 ef j m4 d2 F b0 _ _ _ _ _ _ _ _ _ (wz 0));
        [exact PRE| exact WH| clear - PB; lia| clear - PB; lia| intros HE; vm_compute in HE; discriminate HE|
         unfold GS.gz_s32, WM.ZW_ERRNO; clear; lia| vm_compute; reflexivity| | | | | | exact RP4| exact DS2| exact DC2|
         exact DA2| exact DB2| exact FR4| exact ST4| exact MI4| exact REP4|
         intros FBL; exact (comp_err_msg st m m4 LB LBL (Z_to_bv 64 (bv_unsigned sp - 96)) tp _ p _ b0 er1 HR MI4 REP4 FBL
                              B1 B2 BA)| exact IBK4].
      +  
        destruct K7 as (Km & Kh & Ks & Ki & Kg & Ke & Kf).
        unfold gz_samexo, G1. rewrite Wm, Wh, Ws, Wi, Wg, We, Wb, Wf.
        exact (conj Km (conj Kh (conj Ks (conj Ki (conj Kg (conj Ke (conj BLf Kf))))))).
      +  
        intros b5 s5' E5. destruct (EO1 b5 s5' E5) as (s6x & E6). rewrite EO in E6. injection E6 as <- _.
        exists osf. unfold G1. rewrite Wo. exact EOf.
      +  
        intros g2 gh E. change (ZH.gs0 d2) with (ghost_of d2) in E. rewrite <- GH in E. exact (RES0 g2 gh E).
      + intros q2 H2 _. unfold G1. rewrite WN. destruct (GP1 q2 H2) as (q3 & H3). exact (GPf q3 H3).
      + intros _. exists bi, bsi, ki. split; [unfold G1; rewrite Wi; exact EIf|]. split; [exact LKi|].
        unfold G1. rewrite WN.
        match goal with |- context [GS.gz_next_in ?h] => destruct (GS.gz_next_in h) as [qf'|af] eqn:NQf end;
          cbn [GSP.gz_ptr_val GSP.c8];
          [destruct (CBf qf' NQf) as (NIQf & _); rewrite <- NIQf; exact C1364|
           rewrite (comp_wz_mod nif af (CAf af ltac:(first [exact NQf| reflexivity]))) in C1364; exact C1364].
    -  
      intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoCorrupt, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
  Qed.

  

  Lemma comp_path_deflOK :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (lo B : Z) (ext : list Z) (gf : GS.gzst) (ef : list Z) (gh' : ZH.zgS),
      0 <= flush <= 5 ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 ->
      negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
      comp_gpat m LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ext -> comp_ext0 g ext ->
      comp_cin0 LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ->
      comp_fl_endsx flush (WM.dfuel (comp_g0 g)) (comp_g0 g) ext = true ->
      WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ghost_of d) = Prog.MRet ((WM.CoOk, gf, ef), gh') ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6
                 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext gf ef gh' FLR WH PRE SZ DR0 FN0 RS0 GPA EX0 NST ENDS DL
           MU1 WM1 MI1 ST1 FR1.
     
    destruct (dloop_mret (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ghost_of d)) as (r0 & gh0 & DL0 & LG).
    rewrite DL in DL0. injection DL0 as <- <-.
    set (G1 := if flush =? WM.ZW_FINISH then GS.gz_set_reset 1 gf else gf).
    assert (MODEL : WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
                      g ext flush (ZH.gs0 d) = Prog.MRet ((0, G1, ef), gh'))
      by exact (comp_x_deflok g ext flush d gf ef gh' SZ DR0 FN0 RS0 DL).
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    destruct (comp_fields m _ p g REP) as (_ & _ & _ & RGx).
    assert (AVx : 0 <= GS.gz_avail_in g) by (unfold GS.gz_ranges, GS.gz_u32, GS.gz_s32, GS.gz_s64 in RGx; lia).
    pose proof (comp_hax m LB (bv_unsigned sp) tp _ g ext GPA EX0 AVx) as HAx.
    destruct (CRC.gz_comp_run_bufs_c g ext flush WK FLR SZ HAx EX0 (ZH.gs0 d) (SCP.sys_cells_wf _ _ _ _ SC))
      as (ra' & gh2 & es & ERUN & _ & _ & _ & _ & _ & _ & _ & _ & _ & RR).
    cbv beta in ERUN. rewrite MODEL in ERUN. injection ERUN as ERa _. subst ra'.
    destruct RR as (WRC & WRS & RAV & _ & _ & (_ & _ & RHV)).
    cbn [fst snd] in WRC, WRS, RAV, RHV.
    destruct WRC as (WKG1 & _). cbn [snd] in WKG1.
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    apply (cd_lower _ _ _ CD_GE) in LOD.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    unfold GW.gz_comp_z.
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free DI.psegsS _ ZHooksD.G0 _ d (0, G1, ef) gh'); [exact MODEL| exact LG|].
    apply (comp_defl_walk _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
             r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext FLR WH PRE SZ DR0 FN0 RS0 GPA
             EX0 NST ENDS MU1 WM1 MI1 ST1 FR1).
    -  
      intros bi bsi ki b os mk g' ext' gh'' d' m3 m' fc' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29
             y30 y31 GIN LKi EO EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa WMb REPa XFa MUa F4a F4b IBK.
      rewrite DL in EQd. injection EQd as <- <- <-.
      pose proof RP' as ((MI' & _) & _).
      eapply (CW.comp_epi _ (bv_unsigned sp) lo j); [exact MI'| exact ST'| clear - LOD; lia| exact FR'|].
      intros STF. rewrite wz_unsigned.
      apply evt_done.
      assert (DD : ZK.zexit gh' d = d') by (rewrite GH; symmetry; exact DKE').
      rewrite DD.
      assert (DB : DState.d_blocks d' = DState.d_blocks d).
      { clear - DKE'. rewrite DKE'. unfold ZK.zexit. destruct d. reflexivity. }
      assert (LD' : Lof d' LBL = Lof d LBL) by (rewrite DB; reflexivity).
       
      pose proof XFa as (WVf & BLf & EIf & (osf & EOf) & (nif & C136f & CBf & CAf) & GPf).
      pose proof WVf as (MDf & _ & _ & _ & _ & (zf & dsf & ESf & _ & _ & _) & (bf & osf' & qf & EOf' & _ & _ & EQf & NXf & _)
                         & _ & _).
      assert (IHf : GSP.gz_in_heap (Lof d LBL) gf LBL) by exact (comp_in_heap_blks _ g gf LBL BLf HIN).
      assert (AG104 : forall a, 0 <= a < 2^64 -> ~ (p + 104 <= a < p + 108) -> m' (wa a) = m3 (wa a)).
      { intros a Hr Ha. apply MUa. cbn [FR.outside]. rewrite LM.wa_unsigned by (clear - Hr; lia).
        split; [exact Ha| exact I]. }
      assert (AGf : forall a, GSP.gzfp (Lof d LBL) p gf a -> ~ (p + 104 <= a < p + 108) -> m' (wa a) = m3 (wa a)).
      { intros a Hfp Ha. pose proof (comp_gzfp_below_r2 st m m3 _ LB LBL p gf a HR REPa IHf Hfp) as Hb.
        apply AG104; [clear - Hb HAH; lia| exact Ha]. }
      assert (REPf : GSP.gzrep DI.psegsS gz_defrep gz_infrep m' (Lof d LBL) p G1).
      { unfold G1. destruct (Z.eqb_spec flush WM.ZW_FINISH) as [E4|N4].
        - exact (comp_gzrep_reset1 m3 m' (Lof d LBL) p gf zf dsf qf REPa WMb MDf ESf EQf ltac:(clear - NXf; lia)
                   AGf (F4a E4)).
        - rewrite (F4b N4). exact REPa. }
      assert (G1F : GS.gz_blks G1 = GS.gz_blks gf /\ GS.gz_in G1 = GS.gz_in gf /\ GS.gz_out G1 = GS.gz_out gf
                    /\ GS.gz_next_in G1 = GS.gz_next_in gf)
        by (unfold G1; destruct (flush =? WM.ZW_FINISH); repeat split; reflexivity).
      destruct G1F as (BL1 & EI1 & EO1 & NQ1).
      assert (C1361 : rw_cells DI.psegsS m' (p + 136) [C8 (wz nif)]).
      { apply (GSP.rw_cells_agree DI.psegsS m3 m' _ _ C136f WMb). intros a Ha. cbn [cells_size csize] in Ha.
        apply AG104; [clear - Ha PB HAH; lia| clear - Ha; lia]. }
      assert (CELL : GS.gz_size G1 <> 0 -> exists b0 s0' k0, GS.gz_in G1 = Some (b0, s0') /\ Lof d' LBL b0 = Some k0
                       /\ rw_cells DI.psegsS m' (p + 136) [GSP.c8 (GSP.gz_ptr_val (blk_addr k0) (GS.gz_next_in G1))]).
      { intros _. exists bi, bsi, ki. split; [rewrite EI1; exact EIf|]. split; [rewrite LD'; exact LKi|].
        rewrite NQ1. match goal with |- context [GS.gz_next_in ?h] => destruct (GS.gz_next_in h) as [qf'|af] eqn:NQf end;
          cbn [GSP.gz_ptr_val GSP.c8];
          [destruct (CBf qf' NQf) as (NIQf & _); rewrite <- NIQf; exact C1361|
           rewrite (comp_wz_mod nif af (CAf af ltac:(first [exact NQf| reflexivity]))) in C1361; exact C1361]. }
      assert (IH1 : GSP.gz_in_heap (Lof d LBL) G1 LBL) by exact (comp_in_heap_blks _ g G1 LBL (eq_trans BL1 BLf) HIN).
      pose proof WKG1 as ((MD1 & _) & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_c_post5, GW.gz_w_post.
      do 14 eexists. exists F, fc', m', LBL.
      split; [reflexivity|].
      split; [exact RP'|].
      split; [intros x e H; left; rewrite DB; exact H|].
      split; [intros x e k0 H1 H2 H3; exact (BMAP_IN _ _ _ _ H3)|].
      split.
      { split; [exact MD1|]. split; [rewrite LD'; exact REPf|]. split; [rewrite RHV; exact HV|].
        split; [split; [exact WKG1| exact CELL]| rewrite LD'; exact IH1]. }
      split.
      { split.
        - intros b0 s0' E0. rewrite GIN in E0. injection E0 as <- <-. exists bsi.
          split; [rewrite EI1; exact EIf| rewrite LD'; reflexivity].
        - intros b0 s0' E0. rewrite EO in E0. injection E0 as <- <-. exists osf.
          split; [rewrite EO1; exact EOf| rewrite LD'; reflexivity]. }
      split.
      { intros (_ & _ & _ & (WKs & _) & _). destruct (WRS WKs) as (WKW1 & _).
        split; [exact MD1|]. split; [rewrite LD'; exact REPf|]. split; [rewrite RHV; exact HV|].
        split; [split; [exact WKW1| exact CELL]| rewrite LD'; exact IH1]. }
      split; [exact RAV|].
      split; [intros q2 H2 _; rewrite NQ1; exact (GPf q2 H2)|].
      exact IBK.
    -  
      intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoWrite _, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
    -  
      intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoCorrupt, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
  Qed.

  

  Lemma comp_path_deflCor :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (lo B : Z) (ext : list Z) (gf : GS.gzst) (ef : list Z) (gh' : ZH.zgS),
      0 <= flush <= 5 ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 ->
      negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
      comp_gpat m LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ext -> comp_ext0 g ext ->
      comp_cin0 LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ->
      comp_fl_endsx flush (WM.dfuel (comp_g0 g)) (comp_g0 g) ext = true ->
      WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ghost_of d)
        = Prog.MRet ((WM.CoCorrupt, gf, ef), gh') ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6
                 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext gf ef gh' FLR WH PRE SZ DR0 FN0 RS0 GPA EX0 NST ENDS DL
           MU1 WM1 MI1 ST1 FR1.
    pose proof (keep7_trans _ _ _ (comp_g0_keep7 g) (dloop_keep7 _ _ _ _ _ _ _ _ _ _ DL)) as K7.
    destruct (dloop_sc _ _ _ _ _ _ _ _ DL) as (SG1 & CG1 & LG1).
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    destruct (comp_fields m _ p g REP) as (_ & _ & _ & RGx).
    assert (AVx : 0 <= GS.gz_avail_in g) by (unfold GS.gz_ranges, GS.gz_u32, GS.gz_s32, GS.gz_s64 in RGx; lia).
    pose proof (comp_hax m LB (bv_unsigned sp) tp _ g ext GPA EX0 AVx) as HAx.
    pose proof (CRC.gz_comp_run_bufs_c g ext flush WK FLR SZ HAx EX0) as RUNF.
    destruct gh' as [tk1 sc1 cf1 sy1 er1 lg1].
    cbn [ZH.gs_log ZH.gs_sched32 ZH.gs_cfg ghost_of] in LG1, SG1, CG1. subst lg1 sc1 cf1.
    pose (GH1 := ZH.mkGS tk1 (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 []).
    pose (ME := fun (_ : unit) (hk : ZH.gzhooks ZH.zgS) =>
                  ZIface.sbind (GzErrorS.gz_error_h hk gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT))
                    (fun g2 => ZIface.sret (-1, g2, ef))).
     
    assert (RES0 : forall (g2 : GS.gzst) (gh : ZH.zgS),
               GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT) GH1
                 = Prog.MRet (g2, gh) ->
               WR.gz_wokwc g2 /\ (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g -> WR.gz_wokw g2)
               /\ GS.gz_avail_in g2 <= GS.gz_avail_in g).
    { intros g2 gh E.
      destruct (RUNF (ZH.gs0 d) (SCP.sys_cells_wf _ _ _ _ SC))
        as (ra' & gh2 & es & ERUN & _ & _ & _ & _ & _ & _ & _ & _ & _ & RR).
      cbv beta in ERUN. rewrite (comp_x_deflcor g ext flush d gf ef _ SZ DR0 FN0 RS0 DL) in ERUN.
      unfold ZIface.sbind in ERUN. cbv beta in ERUN.
      match type of ERUN with context [GzErrorS.gz_error_h ?h ?a ?b ?c ?s] =>
        replace (GzErrorS.gz_error_h h a b c s) with (Prog.MRet (g2, gh)) in ERUN by (symmetry; exact E) end.
      cbn in ERUN. injection ERUN as ERa _. subst ra'.
      destruct RR as (WRC & WRS & RAV & _). cbn [fst snd] in WRC, WRS, RAV.
      split; [exact (proj1 WRC)| split; [| exact RAV]].
      intros (_ & _ & _ & (WKs & _) & _). exact (proj1 (WRS WKs)). }
    unfold GW.gz_comp_z.
    rewrite (zliftS_ext_gs0 _ (fun hk => ZIface.sbind ((fun _ _ => Prog.MRet (tt, GH1)) hk) (fun a => ME a hk)) d).
    2: { cbv beta. rewrite (comp_x_deflcor g ext flush d gf ef _ SZ DR0 FN0 RS0 DL). reflexivity. }
    destruct (gz_error_ret_run gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT) (fun g2 => (-1, g2, ef)) GH1)
      as (a2' & gh2 & E2 & S2 & C2).
    destruct gh2 as [tk2 sc2 cf2 sy2 er2 lg2]. cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. unfold GH1 in S2, C2.
    cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. subst sc2 cf2.
    match goal with |- implM _ _ _ ?POST ?MS0 =>
      refine (ZK.zliftS_seq raw_malloc raw_free DI.psegsS _ _ ZHooksD.G0 (fun _ _ => Prog.MRet (tt, GH1)) ME d tt tk1 sy1
                er1 [] a2' tk2 sy2 er2 lg2 st
                (fun r s ms => implM DI.psegsS (ZH.zliftS raw_malloc raw_free ZHooksD.G0 (ME (fst r)) (snd r)) s POST ms)
                POST MS0 eq_refl _ _ (fun d1 s1 ms1 H => H))
    end.
    { intros l. exact (lfr_gz_error_ret gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT) (fun g2 => (-1, g2, ef)) _ _ _ E2 l). }
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free DI.psegsS _ ZHooksD.G0 _ d tt GH1); [reflexivity| reflexivity|].
    pose proof (@ATOP_hi rc) as HAH.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    apply (comp_defl_walk _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
             r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext FLR WH PRE SZ DR0 FN0 RS0 GPA
             EX0 NST ENDS MU1 WM1 MI1 ST1 FR1).
    -  
      intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoOk, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
    -  
      intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoWrite _, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
    -  
      intros bi bsi ki b os mk g' ext' gh'' d' m' fc' y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31
             GIN LKi EO EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa REPa XFa IBK.
      rewrite DL in EQd. injection EQd as <- <- <-.
      pose proof RP' as ((MI' & _) & _).
      apply (CW.comp_cp _ p m' F fc').
      apply CW.comp_ecall2d4.
      apply evt_done.
      cbv beta. cbn [fst snd]. unfold ME. cbv beta.
      assert (ED : ZK.zexit GH1 d = d') by (unfold GH1; rewrite GH; symmetry; exact DKE').
      rewrite ED.
      assert (DB : DState.d_blocks d' = DState.d_blocks d)
        by (clear - DKE'; rewrite DKE'; unfold ZK.zexit; destruct d; reflexivity).
      pose proof XFa as (WVf & BLf & EIf & (osf & EOf) & (nif & C136f & CBf & CAf) & GPf).
      eapply (comp_err_tail true WM.ZW_STREAM_ERROR WM.MSG_CORRUPT ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc fc'
                m st d LB LBL lo B p g gf ef j m' d' F (wz CW.COMP_MSGC) _ _ _ _ _ _ _ _ _ (wz (p + 136)));
        [exact PRE| exact WH| clear - PB; lia| clear - PB; lia| intros HE; vm_compute in HE; discriminate HE|
         unfold GS.gz_s32, WM.ZW_STREAM_ERROR; clear; lia| vm_compute; reflexivity| | | | | | exact RP'| exact DS'|
         exact DC'| exact DA'| exact DB| exact FR'| exact ST'| exact MI'| exact REPa|
         intros FBL; exact (comp_cor_msg st m m' LB LBL (Z_to_bv 64 (bv_unsigned sp - 96)) tp _ p gf HR MI' REPa FBL)|
         exact IBK].
      +  
        destruct K7 as (Km & Kh & Ks & Ki & Kg & Ke & Kf).
        exact (conj Km (conj Kh (conj Ks (conj Ki (conj Kg (conj Ke (conj BLf Kf))))))).
      +  
        intros b5 s5' E5. rewrite EO in E5. injection E5 as <- <-. exists osf. exact EOf.
      +  
        intros g2 gh E. change (ZH.gs0 d') with (ghost_of d') in E. rewrite <- GH in E. exact (RES0 g2 gh E).
      + intros q2 H2 _. exact (GPf q2 H2).
      + intros _. exists bi, bsi, ki. split; [exact EIf|]. split; [exact LKi|].
        match goal with |- context [GS.gz_next_in ?h] => destruct (GS.gz_next_in h) as [qf'|af] eqn:NQf end;
          cbn [GSP.gz_ptr_val GSP.c8];
          [destruct (CBf qf' NQf) as (NIQf & _); rewrite <- NIQf; exact C136f|
           rewrite (comp_wz_mod nif af (CAf af ltac:(first [exact NQf| reflexivity]))) in C136f; exact C136f].
  Qed.

  

  Lemma comp_path_deflWr :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (lo B : Z) (ext : list Z) (rt : Z) (gf : GS.gzst) (ef : list Z) (gh' : ZH.zgS),
      0 <= flush <= 5 ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 ->
      negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
      comp_gpat m LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ext -> comp_ext0 g ext ->
      comp_cin0 LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ->
      comp_fl_endsx flush (WM.dfuel (comp_g0 g)) (comp_g0 g) ext = true ->
      WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ghost_of d)
        = Prog.MRet ((WM.CoWrite rt, gf, ef), gh') ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6
                 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext rt gf ef gh' FLR WH PRE SZ DR0 FN0 RS0 GPA EX0 NST ENDS DL
           MU1 WM1 MI1 ST1 FR1.
    pose proof (keep7_trans _ _ _ (comp_g0_keep7 g) (dloop_keep7 _ _ _ _ _ _ _ _ _ _ DL)) as K7.
    destruct (dloop_sc _ _ _ _ _ _ _ _ DL) as (SG1 & CG1 & LG1).
    pose proof (dloop_errno _ _ _ _ _ _ _ _ _ _ DL) as ER1.
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    destruct (comp_fields m _ p g REP) as (_ & _ & _ & RGx).
    assert (AVx : 0 <= GS.gz_avail_in g) by (unfold GS.gz_ranges, GS.gz_u32, GS.gz_s32, GS.gz_s64 in RGx; lia).
    pose proof (comp_hax m LB (bv_unsigned sp) tp _ g ext GPA EX0 AVx) as HAx.
    pose proof (CRC.gz_comp_run_bufs_c g ext flush WK FLR SZ HAx EX0) as RUNF.
    destruct gh' as [tk1 sc1 cf1 sy1 er1 lg1].
    cbn [ZH.gs_log ZH.gs_sched32 ZH.gs_cfg ZH.gs_errno ghost_of] in LG1, SG1, CG1, ER1. subst lg1 sc1 cf1.
    pose (GH1 := ZH.mkGS tk1 (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 []).
    pose (G1 := comp_wrg flush rt er1 gf).
    pose (ME := fun (_ : unit) (hk : ZH.gzhooks ZH.zgS) =>
                  ZIface.sbind (GzErrorS.gz_error_h hk G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)))
                    (fun g2 => ZIface.sret (-1, g2, ef))).
     
    assert (RES0 : forall (g2 : GS.gzst) (gh : ZH.zgS),
               GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)) GH1
                 = Prog.MRet (g2, gh) ->
               WR.gz_wokwc g2 /\ (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g -> WR.gz_wokw g2)
               /\ GS.gz_avail_in g2 <= GS.gz_avail_in g).
    { intros g2 gh E.
      destruct (RUNF (ZH.gs0 d) (SCP.sys_cells_wf _ _ _ _ SC))
        as (ra' & gh2 & es & ERUN & _ & _ & _ & _ & _ & _ & _ & _ & _ & RR).
      cbv beta in ERUN. rewrite (comp_x_deflwr g ext flush d rt gf ef _ SZ DR0 FN0 RS0 DL) in ERUN.
      unfold ZIface.sbind in ERUN. cbv beta in ERUN.
      match type of ERUN with context [GzErrorS.gz_error_h ?h ?a ?b ?c ?s] =>
        replace (GzErrorS.gz_error_h h a b c s) with (Prog.MRet (g2, gh)) in ERUN by (symmetry; exact E) end.
      cbn in ERUN. injection ERUN as ERa _. subst ra'.
      destruct RR as (WRC & WRS & RAV & _). cbn [fst snd] in WRC, WRS, RAV.
      split; [exact (proj1 WRC)| split; [| exact RAV]].
      intros (_ & _ & _ & (WKs & _) & _). exact (proj1 (WRS WKs)). }
    unfold GW.gz_comp_z.
    rewrite (zliftS_ext_gs0 _ (fun hk => ZIface.sbind ((fun _ _ => Prog.MRet (tt, GH1)) hk) (fun a => ME a hk)) d).
    2: { cbv beta. rewrite (comp_x_deflwr g ext flush d rt gf ef _ SZ DR0 FN0 RS0 DL). reflexivity. }
    destruct (gz_error_ret_run G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)) (fun g2 => (-1, g2, ef)) GH1)
      as (a2' & gh2 & E2 & S2 & C2).
    destruct gh2 as [tk2 sc2 cf2 sy2 er2 lg2]. cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. unfold GH1 in S2, C2.
    cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. subst sc2 cf2.
    match goal with |- implM _ _ _ ?POST ?MS0 =>
      refine (ZK.zliftS_seq raw_malloc raw_free DI.psegsS _ _ ZHooksD.G0 (fun _ _ => Prog.MRet (tt, GH1)) ME d tt tk1 sy1
                er1 [] a2' tk2 sy2 er2 lg2 st
                (fun r s ms => implM DI.psegsS (ZH.zliftS raw_malloc raw_free ZHooksD.G0 (ME (fst r)) (snd r)) s POST ms)
                POST MS0 eq_refl _ _ (fun d1 s1 ms1 H => H))
    end.
    { intros l. exact (lfr_gz_error_ret G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)) (fun g2 => (-1, g2, ef)) _ _ _ E2 l). }
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free DI.psegsS _ ZHooksD.G0 _ d tt GH1); [reflexivity| reflexivity|].
    pose proof (@ATOP_hi rc) as HAH.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    apply (comp_defl_walk _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
             r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext FLR WH PRE SZ DR0 FN0 RS0 GPA
             EX0 NST ENDS MU1 WM1 MI1 ST1 FR1).
    -  
      intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoOk, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
    -  
      intros bi bsi ki b os mk rt' g' ext' gh'' d2 m2 fc2 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30 y31
             GIN LKi EO EQd RTR GH DKE2 DS2 DC2 DA2 RP2 FR2 ST2 WMk REPa XFa C76a IBK.
      rewrite DL in EQd. injection EQd as <- <- <- <-.
      pose proof RP2 as ((MI2 & _) & _).
      assert (ED2 : ZK.zexit GH1 d = d2) by (unfold GH1; rewrite GH; symmetry; exact DKE2).
      assert (EER : er1 = DslZlibS.zt_errno (DState.d_t d2)) by (apply (f_equal ZH.gs_errno) in GH; exact GH).
      assert (DB2 : DState.d_blocks d2 = DState.d_blocks d)
        by (clear - DKE2; rewrite DKE2; unfold ZK.zexit; destruct d; reflexivity).
      pose proof XFa as (WVf & BLf & EIf & (osf & EOf) & (nif & C136f & CBf & CAf) & GPf).
      pose proof WVf as (MDf & _ & _ & _ & _ & (zf & dsf & ESf & _ & _ & _) & (bf & osf' & qf & EOf' & _ & _ & EQf & NXf & _)
                         & _ & _).
      assert (NXq : GS.gz_next gf <= qf) by (clear - NXf; lia).
      assert (IHf : GSP.gz_in_heap (Lof d LBL) gf LBL) by exact (comp_in_heap_blks _ g gf LBL BLf HIN).
      destruct (comp_rfcells m2 _ p gf REPa MDf) as (C104a & C108a).
      assert (XIN : forall a, GSP.gzfp (Lof d LBL) p g a -> GC.gz_in_blks (LB ++ LBL) a)
        by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN Ha)).
      eapply (comp_werr_preL _ ra sp gp tp fc fc2 m st d LB LBL lo B (GSP.gzfp (Lof d LBL) p g) p flush rt _ _
                [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m2 d2 F);
        [exact PRE| exact RP2| exact XIN| intros a Ha; left; exact Ha| exact DS2| exact DC2| exact DA2|
         clear - PB; lia| clear - PB; lia| exact FR2| reflexivity| exact ST2| exact MI2| exact C76a| exact C104a|
         exact C108a| exact FLR| exact RTR| rewrite <- EER; exact ER1|].
      intros m3 m4 b0 MU3 WM3 C763 M32 M43 MR MF WM4 MI4 RP4 FR4 ST4 B1 B2 BA.
      apply CW.comp_ecall288.
      apply evt_done. cbv beta. cbn [fst snd]. rewrite ED2. unfold ME. cbv beta.
      rewrite <- EER in C763, M32, B2, BA.
       
      assert (REP3 : GSP.gzrep DI.psegsS gz_defrep gz_infrep m3 (Lof d LBL) p
                       (if er1 =? WM.EAGAIN_W then GS.gz_set_again 1 gf else gf)).
      { change WM.EAGAIN_W with 11. revert C763 M32. destruct (Z.eqb_spec er1 11) as [E11|N11]; intros C763 M32.
        - refine (comp_gzrep_again1 m2 m3 (Lof d LBL) p gf zf dsf qf REPa WM3 MDf ESf EQf NXq _ C763).
          intros a Hfp Ha. apply (munch1_agree _ _ m2 m3 MU3); [| exact Ha].
          pose proof (comp_gzfp_below_r2 st m m2 _ LB LBL p gf a HR REPa IHf Hfp) as Hb. clear - Hb HAH; lia.
        - rewrite (M32 N11). exact REPa. }
      set (g3 := if er1 =? WM.EAGAIN_W then GS.gz_set_again 1 gf else gf) in REP3.
      assert (G3F : GS.gz_mode g3 = GS.GZ_WRITE /\ GS.gz_strm g3 = GS.GzDef zf dsf /\ GS.gz_next_out g3 = GS.GpBuf qf
                    /\ GS.gz_next g3 <= qf /\ (forall a, GSP.gzfp (Lof d LBL) p g3 a -> GSP.gzfp (Lof d LBL) p gf a)).
      { unfold g3. destruct (er1 =? WM.EAGAIN_W);
          (split; [exact MDf|]); (split; [exact ESf|]); (split; [exact EQf|]); (split; [exact NXq| intros a H; exact H]). }
      assert (G1E : G1 = if flush =? 4 then (if rt =? 1 then GS.gz_set_reset 1 g3 else GS.gz_set_finish 1 g3) else g3)
        by reflexivity.
       
      assert (REP4 : GSP.gzrep DI.psegsS gz_defrep gz_infrep m4 (Lof d LBL) p G1).
      { rewrite G1E. destruct G3F as (MD3 & ES3 & EQ3 & NX3 & FP3).
        destruct (Z.eqb_spec flush 4) as [F4|F4]; [destruct (Z.eqb_spec rt 1) as [R1|R1]|].
        - destruct (MR F4 R1) as (MU4 & C4a).
          refine (comp_gzrep_reset1 m3 m4 (Lof d LBL) p g3 zf dsf qf REP3 WM4 MD3 ES3 EQ3 NX3 _ C4a).
          intros a Hfp Ha. apply (munch1_agree _ _ m3 m4 MU4); [| exact Ha].
          pose proof (comp_gzfp_below_r2 st m m2 _ LB LBL p gf a HR REPa IHf (FP3 a Hfp)) as Hb. clear - Hb HAH; lia.
        - destruct (MF F4 R1) as (MU4 & C4a).
          refine (comp_gzrep_finish1 m3 m4 (Lof d LBL) p g3 zf dsf qf REP3 WM4 MD3 ES3 EQ3 NX3 _ C4a).
          intros a Hfp Ha. apply (munch1_agree _ _ m3 m4 MU4); [| exact Ha].
          pose proof (comp_gzfp_below_r2 st m m2 _ LB LBL p gf a HR REPa IHf (FP3 a Hfp)) as Hb. clear - Hb HAH; lia.
        - rewrite (M43 F4). exact REP3. }
       
      assert (AG24 : forall a, 0 <= a < 2^64 -> ~ (p + 76 <= a < p + 112) -> m4 (wa a) = m2 (wa a)).
      { intros a Hr Ha.
        assert (E43 : m4 (wa a) = m3 (wa a)).
        { destruct (Z.eq_dec flush 4) as [F4|F4]; [destruct (Z.eq_dec rt 1) as [R1|R1]|].
          - exact (munch1_agree _ _ m3 m4 (proj1 (MR F4 R1)) a Hr ltac:(clear - Ha; lia)).
          - exact (munch1_agree _ _ m3 m4 (proj1 (MF F4 R1)) a Hr ltac:(clear - Ha; lia)).
          - rewrite (M43 F4). reflexivity. }
        rewrite E43. exact (munch1_agree _ _ m2 m3 MU3 a Hr ltac:(clear - Ha; lia)). }
      assert (C1364 : rw_cells DI.psegsS m4 (p + 136) [C8 (wz nif)]).
      { apply (GSP.rw_cells_agree DI.psegsS m2 m4 _ _ C136f (FR.wmono_trans DI.psegsS _ _ _ WM3 WM4)).
        intros a Ha. cbn [cells_size csize] in Ha. apply AG24; clear - Ha PB HAH; lia. }
      destruct (comp_wrg_fields flush rt er1 gf) as ((Wm & Wh & Ws & Wi & Wo & Wg & We & Wb & Wf) & WN & WA).
       
      assert (IBK4 : comp_ibk (Lof d LBL) g m m4).
      { apply (comp_ibk_trans _ g m m2 m4 IBK).
        apply (comp_ibk_state st m m2 m4 _ LB LBL p g HR HIN REP).
        intros a Ha Hp. apply AG24; [clear - Ha HAH; lia| clear - Hp; lia]. }
      eapply (comp_err_tail false WM.ZW_ERRNO (StrError.strerror_m er1) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                fc fc2 m st d LB LBL lo B p g G1 ef j m4 d2 F b0 _ _ _ _ _ _ _ _ _ (wz 0));
        [exact PRE| exact WH| clear - PB; lia| clear - PB; lia| intros HE; vm_compute in HE; discriminate HE|
         unfold GS.gz_s32, WM.ZW_ERRNO; clear; lia| vm_compute; reflexivity| | | | | | exact RP4| exact DS2| exact DC2|
         exact DA2| exact DB2| exact FR4| exact ST4| exact MI4| exact REP4|
         intros FBL; exact (comp_err_msg st m m4 LB LBL (Z_to_bv 64 (bv_unsigned sp - 96)) tp _ p _ b0 er1 HR MI4 REP4 FBL
                              B1 B2 BA)| exact IBK4].
      +  
        destruct K7 as (Km & Kh & Ks & Ki & Kg & Ke & Kf).
        unfold gz_samexo, G1. rewrite Wm, Wh, Ws, Wi, Wg, We, Wb, Wf.
        exact (conj Km (conj Kh (conj Ks (conj Ki (conj Kg (conj Ke (conj BLf Kf))))))).
      +  
        intros b5 s5' E5. rewrite EO in E5. injection E5 as <- <-. exists osf. unfold G1. rewrite Wo. exact EOf.
      +  
        intros g2 gh E. change (ZH.gs0 d2) with (ghost_of d2) in E. rewrite <- GH in E. exact (RES0 g2 gh E).
      + intros q2 H2 _. unfold G1. rewrite WN. exact (GPf q2 H2).
      + intros _. exists bi, bsi, ki. split; [unfold G1; rewrite Wi; exact EIf|]. split; [exact LKi|].
        unfold G1. rewrite WN.
        match goal with |- context [GS.gz_next_in ?h] => destruct (GS.gz_next_in h) as [qf'|af] eqn:NQf end;
          cbn [GSP.gz_ptr_val GSP.c8];
          [destruct (CBf qf' NQf) as (NIQf & _); rewrite <- NIQf; exact C1364|
           rewrite (comp_wz_mod nif af (CAf af ltac:(first [exact NQf| reflexivity]))) in C1364; exact C1364].
    -  
      intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoCorrupt, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
  Qed.

   
  Lemma comp_path_defl0 :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (lo B : Z) (ext : list Z),
      0 <= flush <= 5 ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 ->
      negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
      comp_gpat m LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ext -> comp_ext0 g ext ->
      comp_cin0 LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ->
      comp_fl_endsx flush (WM.dfuel (comp_g0 g)) (comp_g0 g) ext = true ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6
                 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext FLR WH PRE SZ DR0 FN0 RS0 GPA EX0 NST ENDS MU1 WM1 MI1 ST1 FR1.
    destruct (dloop_mret (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ghost_of d)) as ([[co gf] ef] & gh' & DL & _).
    destruct co as [|rt|].
    - exact (comp_path_deflOK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
               r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext gf ef gh'
               FLR WH PRE SZ DR0 FN0 RS0 GPA EX0 NST ENDS DL MU1 WM1 MI1 ST1 FR1).
    - exact (comp_path_deflWr ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
               r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext rt gf ef gh'
               FLR WH PRE SZ DR0 FN0 RS0 GPA EX0 NST ENDS DL MU1 WM1 MI1 ST1 FR1).
    - exact (comp_path_deflCor ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
               r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext gf ef gh'
               FLR WH PRE SZ DR0 FN0 RS0 GPA EX0 NST ENDS DL MU1 WM1 MI1 ST1 FR1).
  Qed.

   
  Lemma comp_whandle_c_keep : forall (st : PState) (m m' : mem) (d : DS) (LB LBL : list block) (p : Z) (g : GS.gzst),
    RHEAP st (LB ++ LBL) m -> GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
    FR.wmono DI.psegsS m m' -> (forall a, 0 <= a < ATOP -> m' (wa a) = m (wa a)) ->
    GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m' d LBL p g.
  Proof.
    intros st m m' d LB LBL p g HR WH WMo AG.
    pose proof WH as (MD & REP & HV & WI & HIN).
    assert (AGF : forall a, GSP.gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; exact (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Ha)).
    split; [exact MD|]. split; [exact (GSP.gzrep_agree _ _ _ m m' _ _ p g FDH FIH REP WMo (fun b _ => eq_refl) AGF)|].
    split; [exact HV|]. split; [| exact HIN].
    destruct WI as (WK & NI). split; [exact WK|].
    intros SZ. destruct (NI SZ) as (b & s & k & Ein & Lk & C).
    exists b, s, k. split; [exact Ein|]. split; [exact Lk|].
    apply (GSP.rw_cells_agree DI.psegsS m m' (p + 136) _ C WMo). intros a Ha. apply AGF. left.
    cbn [cells_size csize GSP.c8] in Ha. lia.
  Qed.

  

  Lemma comp_path_rstS :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z),
      0 <= flush <= 5 ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 -> GS.gz_reset g <> 0 ->
      GS.gz_avail_in g = 0 -> flush = WM.ZW_NO_FLUSH ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6
                 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B FLR WH PRE SZ DR0 FN0 RS1 AV FL0 MU1 WM1 MI1 ST1 FR1.
     
    unfold GW.gz_comp_z.
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free DI.psegsS _ ZHooksD.G0 _ d (0, g, ext) (ZH.gs0 d)).
    { unfold WM.gz_comp_x.
      destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
      cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
      rewrite DR0, FN0. cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
      unfold WM.gz_comp_tail.
      replace (GS.gz_reset g =? 0) with false by (symmetry; apply Z.eqb_neq; exact RS1).
      rewrite AV, FL0. reflexivity. }
    { reflexivity. }
    rewrite (ZK.zexit_gs0 d).
     
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & _).
    destruct (comp_fields m _ p g REP) as (C40 & C64 & C144 & RG).
    pose proof WK as ((MDW & W2 & W8 & _ & _ & _ & RSR & _ & _ & SN) & WX).
    destruct (SN SZ) as (SZW & _).
    assert (RSV : GS.gz_reset g = 1) by (destruct RSR as [H|H]; [contradiction| exact H]).
    destruct (comp_rfcells m _ p g REP MDW) as (C104 & C108).
    rewrite RSV in C104. rewrite FN0 in C108. rewrite DR0 in C64. rewrite AV in C144.
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    apply (cd_lower _ _ _ CD_GE) in LOD.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    assert (FZ : flush = 0) by (rewrite FL0; reflexivity). subst flush.
     
    assert (KP := comp_frame_keep m m1 (bv_unsigned sp) lo HATOP ltac:(clear - LOD; lia) MU1).
    assert (KPC : forall A cs, rw_cells DI.psegsS m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= ATOP ->
                    rw_cells DI.psegsS m1 A cs).
    { intros A cs C H0 H1. apply (GSP.rw_cells_agree DI.psegsS m m1 _ _ C WM1). intros a Ha. apply KP.
      clear - H0 H1 Ha. lia. }
    pose proof (KPC _ _ C64 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C64'.
    pose proof (KPC _ _ C104 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C104'.
    pose proof (KPC _ _ C108 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C108'.
    pose proof (KPC _ _ C144 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C144'.
    apply (CW.comp_dir0 _ p m1 F fc); [clear - PB; lia| clear - PB HAH; lia| exact C64'|].
    apply (CW.comp_fin0 _ p m1 F fc); [clear - PB; lia| clear - PB HAH; lia| exact C108'|].
    apply (CW.comp_rstS _ p 1 m1 F fc);
      [clear - PB; lia| clear - PB HAH; lia| clear; lia| clear; lia| exact C104'| exact C144'|].
    eapply (CW.comp_epi _ (bv_unsigned sp) lo j); [exact MI1| exact ST1| clear - LOD; lia| exact FR1|].
    intros STF. rewrite wz_unsigned.
    apply evt_done.
     
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_c_post5, GW.gz_w_post.
    do 14 eexists. exists F, fc, m1, LBL.
    split; [reflexivity|].
    split.
    { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False)); [| intros x []].
      replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in MU1 by (clear; lia).
      exact (KIT.gzk_inv_init DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               CD CT 96 m st d LB LBL ra sp tp fc lo B m1
               ltac:(clear - CD_GE; lia) PRE MU1 WM1 MI1 STF). }
    split; [intros x e H; left; exact H|].
    split; [intros x e k H1 H2 H3; exact (BMAP_IN _ _ _ _ H3)|].
    split; [exact (comp_whandle_c_keep st m m1 d LB LBL p g HR WH WM1 KP)|].
    split.
    { split; intros b s E; exists s; (split; [exact E| reflexivity]). }
    split; [intros WHs; exact (comp_whandle_keep st m m1 d LB LBL p g HR WHs WM1 KP)|].
    split; [clear; lia|].
    split; [intros q2 E _; exists q2; exact E|].
    exact (comp_ibk_state st m m m1 _ LB LBL p g HR HIN REP (fun a Ha _ => KP a Ha)).
  Qed.

  

  Lemma comp_body_f0 :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (lo B : Z) (ext : list Z),
      0 <= flush <= 5 ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 ->
      comp_gpat m LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ext -> comp_ext0 g ext ->
      comp_cin0 LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ->
      (negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
         comp_fl_endsx flush (WM.dfuel (comp_g0 g)) (comp_g0 g) ext = true) ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6
                 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext FLR WH PRE SZ DR0 FN0 GPA EX0 NST ENDS MU1 WM1 MI1 ST1 FR1.
    destruct (negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_NO_FLUSH)) eqn:RSN.
    - apply andb_true_iff in RSN. destruct RSN as (RSN & FL0). apply andb_true_iff in RSN. destruct RSN as (RS1 & AV0).
      apply negb_true_iff, Z.eqb_neq in RS1. apply Z.eqb_eq in AV0. apply Z.eqb_eq in FL0.
      exact (comp_path_rstS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
               r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B
               FLR WH PRE SZ DR0 FN0 RS1 AV0 FL0 MU1 WM1 MI1 ST1 FR1).
    - exact (comp_path_defl0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
               r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext
               FLR WH PRE SZ DR0 FN0 RSN GPA EX0 NST (ENDS ltac:(first [exact RSN| reflexivity])) MU1 WM1 MI1 ST1 FR1).
  Qed.

   
  Lemma wokwc_finish0 : forall g, WR.gz_wokwc g -> WR.gz_wokwc (GS.gz_set_finish 0 g).
  Proof.
    intros g (WC & WX). destruct g.
    destruct WC as (HM & HW & HW2 & HD & HS & HA & HR & HF & H0 & H1).
    split; [| exact WX].
    exact (conj HM (conj HW (conj HW2 (conj HD (conj HS (conj HA (conj HR (conj (or_introl eq_refl) (conj H0 H1))))))))).
  Qed.

  

  Lemma comp_path_fin1S :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (lo B : Z) (ext : list Z),
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g <> 0 -> GS.gz_avail_in g = 0 ->
      comp_gpat m LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ext -> comp_ext0 g ext ->
      comp_cin0 LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ->
      comp_fl_endsx WM.ZW_FINISH (WM.dfuel (comp_g0 (GS.gz_set_finish 0 g))) (comp_g0 (GS.gz_set_finish 0 g)) ext
        = true ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext WM.ZW_FINISH d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz WM.ZW_FINISH) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4
                 r5 r6 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g lo B ext WH PRE SZ DR0 FN1 AV0 GPA EX0 NST ENDS MU1 WM1 MI1 ST1 FR1.
    assert (FLR : 0 <= WM.ZW_FINISH <= 5) by (unfold WM.ZW_FINISH; lia).
    set (g1 := GS.gz_set_finish 0 g) in *.
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    destruct (comp_fields m _ p g REP) as (C40 & C64 & C144 & RG).
    pose proof WK as ((MDW & _ & _ & _ & _ & _ & _ & HFin & _ & WNZ) & _).
    assert (FV1 : GS.gz_finish g = 1) by (destruct HFin as [H|H]; [contradiction| exact H]).
    destruct (comp_rfcells m _ p g REP MDW) as (C104 & C108).
    rewrite FV1 in C108. rewrite DR0 in C64. rewrite AV0 in C144.
    destruct (WNZ SZ) as (_ & _ & _ & _ & WD0).
    destruct (WD0 DR0) as (bo & oso & zo & dso & qo & EOo & _ & _ & ESo & _ & _ & _ & _ & EQo & _ & NXo & _ & _).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    apply (cd_lower _ _ _ CD_GE) in LOD.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
     
    assert (KP := comp_frame_keep m m1 (bv_unsigned sp) lo HATOP ltac:(clear - LOD; lia) MU1).
    assert (KPC : forall A cs, rw_cells DI.psegsS m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= ATOP ->
                    rw_cells DI.psegsS m1 A cs).
    { intros A cs C H0 H1. apply (GSP.rw_cells_agree DI.psegsS m m1 _ _ C WM1). intros a Ha. apply KP.
      clear - H0 H1 Ha. lia. }
    pose proof (KPC _ _ C64 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C64'.
    pose proof (KPC _ _ C108 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C108'.
    pose proof (KPC _ _ C144 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C144'.
    assert (AGF1 : forall a, GSP.gzfp (Lof d LBL) p g a -> m1 (wa a) = m (wa a)).
    { intros a Ha. apply KP. exact (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Ha). }
    pose proof (GSP.gzrep_agree _ _ _ m m1 _ _ p g FDH FIH REP WM1 (fun b _ => eq_refl) AGF1) as REP1.
     
    pose proof (KIT.gzk_inv_init DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  CD CT 96 m st d LB LBL ra sp tp fc lo B m1
                  ltac:(clear - CD_GE; lia) PRE) as INIT.
    assert (STF1 : stk DI.psegsS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m1 _ _ FR1) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by (clear; lia).
      exact (FR.stk_merge DI.psegsS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SK
               ltac:(first [clear - LOD SPR; lia| lia])). }
    replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in MU1 by (clear; lia).
    specialize (INIT MU1 WM1 MI1 STF1).
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in MU1 by (clear; lia).
    set (X := fun a => GSP.gzfp (Lof d LBL) p g a /\ comp_notin (Lof d LBL) g a).
    assert (RP1 : cpost sp tp LB LBL X lo m st d m1 LBL fc B).
    { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False) X lo m st d m1 LBL fc B INIT). intros x []. }
    assert (XIN : forall a, X a -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN (proj1 Ha))).
    assert (XSB : forall a, p <= a < p + 248 -> X a)
      by (intros a Ha; split; [left; exact Ha| exact (comp_notin_state m _ p g a REP Ha)]).
     
    assert (EZ : GW.gz_comp_z g ext WM.ZW_FINISH d = GW.gz_comp_z g1 ext WM.ZW_FINISH d).
    { unfold GW.gz_comp_z. apply zliftS_ext_gs0. cbv beta.
      exact (comp_x_fin1S g ext (ZH.gs0 d) SZ DR0 FN1 AV0). }
    rewrite EZ.
     
    pose (P0 := fun ms : machine_state => exists m2 : mem,
                  ms = MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz WM.ZW_FINISH) (wz 4) a1 a2 a3 a4
                              a5 a6 a7 r2 (wz 0) r4 r5 r6 r7 r8 r9 s10 s11 t3 t4 t5 t6)
                         F (wz CW.COMP_f8) fc None m2 (seg_rom DI.psegsS)
                  /\ FR.munch [(p + 108, p + 112)] m1 m2 /\ FR.wmono DI.psegsS m1 m2 /\ mem_inv DI.psegsS m2
                  /\ rw_cells DI.psegsS m2 (p + 108) [C4 (wz 0)]).
    apply (implM_evt DI.psegsS _ _ _ P0).
    { apply (CW.comp_dir0 _ p m1 F fc); [clear - PB; lia| clear - PB HAH; lia| exact C64'|].
      apply (CW.comp_fin1S _ p 1 m1 F fc); [clear - PB; lia| clear - PB HAH; lia| clear; lia| clear; lia| exact C108'|
                                           exact C144'| exact MI1|].
      intros m2 MU2 WM2 MI2 C108z C144z.
      apply evt_done. exists m2. split; [reflexivity|]. exact (conj MU2 (conj WM2 (conj MI2 C108z))). }
    intros ms' (m2 & -> & MU2 & WM2 & MI2 & C108z).
     
    assert (MU2w : FR.munch [(p + 8, p + 172)] m1 m2).
    { apply (FR.munch_weaken [(p + 108, p + 112)] _ m1 m2); [| exact MU2].
      intros x Hx. cbn [FR.outside] in Hx |- *. destruct Hx as (Hx & _). split; [| exact I].
      intros Hx'. apply Hx. clear - Hx'; lia. }
    destruct (comp_hstore ra sp tp fc fc m st d LB LBL lo B X p
                [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m1 m2 d
                PRE RP1 XIN XSB (proj1 PB) (proj2 PB) FR1 eq_refl ST1 MU2w WM2 MI2) as (RP2 & FR2 & ST2).
     
    assert (AG2 : forall a, GSP.gzfp (Lof d LBL) p g a -> ~ (p + 108 <= a < p + 112) -> m2 (wa a) = m1 (wa a)).
    { intros a Hfp Ha. apply (munch1_agree _ _ m1 m2 MU2); [| exact Ha].
      pose proof (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Hfp) as Hb. clear - Hb HAH; lia. }
    assert (REP2 : GSP.gzrep DI.psegsS gz_defrep gz_infrep m2 (Lof d LBL) p g1)
      by exact (comp_gzrep_finish0 m1 m2 (Lof d LBL) p g zo dso qo REP1 WM2 MDW ESo EQo ltac:(clear - NXo; lia) AG2
                  C108z).
    assert (WH2 : GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m2 d LBL p g1).
    { split; [exact MD|]. split; [exact REP2|]. split; [exact HV|]. split.
      - split; [exact (wokwc_finish0 g WK)|]. intros SZ'. destruct (NI SZ) as (b0 & s0' & k0 & E0 & L0 & C0).
        exists b0, s0', k0. split; [exact E0|]. split; [exact L0|].
        pose proof (KPC _ _ C0 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C0'.
        apply (GSP.rw_cells_agree DI.psegsS m1 m2 _ _ C0' WM2). intros a Ha. cbn [cells_size csize GSP.c8] in Ha.
        apply (munch1_agree _ _ m1 m2 MU2); clear - Ha PB HAH; lia.
      - exact (comp_in_heap_blks _ g g1 LBL eq_refl HIN). }
    assert (K71 : gz_keep7 g g1) by (unfold gz_keep7; repeat split).
    assert (RS01 : negb (GS.gz_reset g1 =? 0) && (GS.gz_avail_in g1 =? 0) && (WM.ZW_FINISH =? WM.ZW_NO_FLUSH) = false)
      by (destruct (negb (GS.gz_reset g1 =? 0) && (GS.gz_avail_in g1 =? 0)); reflexivity).
     
    destruct (comp_fields m _ p g REP) as (_ & _ & _ & RGx).
    assert (AVx : 0 <= GS.gz_avail_in g) by (rewrite AV0; lia).
    pose proof (comp_hax m LB (bv_unsigned sp) tp _ g ext GPA EX0 AVx) as HAx.
    pose proof (CRC.gz_comp_run_bufs_c g ext WM.ZW_FINISH WK FLR SZ HAx EX0) as RUNF.
     
    destruct (dloop_mret (WM.dfuel (comp_g0 g1)) (comp_g0 g1) ext WM.ZW_FINISH 0 (ghost_of d))
      as ([[co gf] ef] & gh' & DL & _).
    destruct co as [|rt|].
    -  
      set (G1 := if WM.ZW_FINISH =? WM.ZW_FINISH then GS.gz_set_reset 1 gf else gf).
      assert (MODEL : WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0))
                        StrError.strerror_m g ext WM.ZW_FINISH (ZH.gs0 d) = Prog.MRet ((0, G1, ef), gh')).
      { rewrite (comp_x_fin1S g ext (ZH.gs0 d) SZ DR0 FN1 AV0).
        exact (comp_x_deflok g1 ext WM.ZW_FINISH d gf ef gh' SZ DR0 eq_refl RS01 DL). }
      destruct (RUNF (ZH.gs0 d) (SCP.sys_cells_wf _ _ _ _ SC))
        as (ra' & gh2 & es & ERUN & _ & _ & _ & _ & _ & _ & _ & _ & _ & RR).
      cbv beta in ERUN. rewrite MODEL in ERUN. injection ERUN as ERa _. subst ra'.
      destruct RR as (WRC & WRS & RAV & _ & _ & (_ & _ & RHV)).
      cbn [fst snd] in WRC, WRS, RAV, RHV.
      assert (RRG : comp_rr g G1).
      { split; [exact (proj1 WRC)|]. split; [intros H; first [exact (WRS H)| exact (proj1 (WRS H))]|].
        split; [exact RAV| first [exact RHV| symmetry; exact RHV]]. }
      exact (comp_tail_OK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               rx t0 t1 t2 (wz 4) a1 a2 a3 a4 a5 a6 a7 r2 (wz 0) r4 r5 r6 r7 r8 r9 t3 t4 t5 t6
               F fc fc m m2 j st d d LB LBL p g g1 WM.ZW_FINISH lo B ext gf ef gh'
               FLR WH PRE RP2 eq_refl eq_refl eq_refl (eq_sym (ZK.zexit_gs0 d)) FR2 ST2 WH2 eq_refl eq_refl
               (fun b s E => ex_intro _ s E) (fun q0 E => ex_intro _ q0 E) SZ DR0 eq_refl RS01 GPA EX0 NST ENDS DL RRG).
    -  
      assert (RES0 : forall (g2 : GS.gzst) (gh : ZH.zgS),
                 GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) (comp_wrg WM.ZW_FINISH rt (ZH.gs_errno gh') gf) WM.ZW_ERRNO
                   (Some (StrError.strerror_m (ZH.gs_errno gh'))) gh' = Prog.MRet (g2, gh) ->
                 WR.gz_wokwc g2 /\ (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g -> WR.gz_wokw g2)
                 /\ GS.gz_avail_in g2 <= GS.gz_avail_in g).
      { intros g2 gh E.
        destruct (RUNF (ZH.gs0 d) (SCP.sys_cells_wf _ _ _ _ SC))
          as (ra' & gh2 & es & ERUN & _ & _ & _ & _ & _ & _ & _ & _ & _ & RR).
        cbv beta in ERUN. rewrite (comp_x_fin1S g ext (ZH.gs0 d) SZ DR0 FN1 AV0) in ERUN.
        rewrite (comp_x_deflwr g1 ext WM.ZW_FINISH d rt gf ef gh' SZ DR0 eq_refl RS01 DL) in ERUN.
        unfold ZIface.sbind in ERUN. cbv beta in ERUN.
        match type of ERUN with context [GzErrorS.gz_error_h ?h ?a ?b ?c ?s] =>
          replace (GzErrorS.gz_error_h h a b c s) with (Prog.MRet (g2, gh)) in ERUN by (symmetry; exact E) end.
        cbn in ERUN. injection ERUN as ERa _. subst ra'.
        destruct RR as (WRC & WRS & RAV & _). cbn [fst snd] in WRC, WRS, RAV.
        split; [exact (proj1 WRC)| split; [| exact RAV]].
        intros (_ & _ & _ & (WKs & _) & _). first [exact (proj1 (WRS WKs))| exact (WRS WKs)]. }
      exact (comp_tail_Wr ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               rx t0 t1 t2 (wz 4) a1 a2 a3 a4 a5 a6 a7 r2 (wz 0) r4 r5 r6 r7 r8 r9 t3 t4 t5 t6
               F fc fc m m2 j st d d LB LBL p g g1 WM.ZW_FINISH lo B ext rt gf ef gh'
               FLR WH PRE RP2 eq_refl eq_refl eq_refl (eq_sym (ZK.zexit_gs0 d)) FR2 ST2 WH2 eq_refl eq_refl
               (fun b s E => ex_intro _ s E) (fun q0 E => ex_intro _ q0 E) SZ DR0 eq_refl RS01 GPA EX0 NST ENDS DL K71
               RES0).
    -  
      assert (RES0 : forall (g2 : GS.gzst) (gh : ZH.zgS),
                 GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT) gh'
                   = Prog.MRet (g2, gh) ->
                 WR.gz_wokwc g2 /\ (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g -> WR.gz_wokw g2)
                 /\ GS.gz_avail_in g2 <= GS.gz_avail_in g).
      { intros g2 gh E.
        destruct (RUNF (ZH.gs0 d) (SCP.sys_cells_wf _ _ _ _ SC))
          as (ra' & gh2 & es & ERUN & _ & _ & _ & _ & _ & _ & _ & _ & _ & RR).
        cbv beta in ERUN. rewrite (comp_x_fin1S g ext (ZH.gs0 d) SZ DR0 FN1 AV0) in ERUN.
        rewrite (comp_x_deflcor g1 ext WM.ZW_FINISH d gf ef gh' SZ DR0 eq_refl RS01 DL) in ERUN.
        unfold ZIface.sbind in ERUN. cbv beta in ERUN.
        match type of ERUN with context [GzErrorS.gz_error_h ?h ?a ?b ?c ?s] =>
          replace (GzErrorS.gz_error_h h a b c s) with (Prog.MRet (g2, gh)) in ERUN by (symmetry; exact E) end.
        cbn in ERUN. injection ERUN as ERa _. subst ra'.
        destruct RR as (WRC & WRS & RAV & _). cbn [fst snd] in WRC, WRS, RAV.
        split; [exact (proj1 WRC)| split; [| exact RAV]].
        intros (_ & _ & _ & (WKs & _) & _). first [exact (proj1 (WRS WKs))| exact (WRS WKs)]. }
      exact (comp_tail_Cor ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               rx t0 t1 t2 (wz 4) a1 a2 a3 a4 a5 a6 a7 r2 (wz 0) r4 r5 r6 r7 r8 r9 t3 t4 t5 t6
               F fc fc m m2 j st d d LB LBL p g g1 WM.ZW_FINISH lo B ext gf ef gh'
               FLR WH PRE RP2 eq_refl eq_refl eq_refl (eq_sym (ZK.zexit_gs0 d)) FR2 ST2 WH2 eq_refl eq_refl
               (fun b s E => ex_intro _ s E) (fun q0 E => ex_intro _ q0 E) SZ DR0 eq_refl RS01 GPA EX0 NST ENDS DL K71
               RES0).
  Qed.

   
  Lemma ranges_av : forall (g : GS.gzst) (v : Z), GS.gz_u32 v -> GS.gz_ranges g -> GS.gz_ranges (GS.gz_set_avail_in v g).
  Proof.
    intros g v Hv H. destruct g. unfold GS.gz_ranges in *.
    cbn -[GS.gz_bytes_ok GS.gz_posbound GS.gz_u32 GS.gz_s32 GS.gz_s64] in *.
    destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                   & H20 & H21 & H22 & H23).
    exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
             (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj Hv (conj H21 (conj H22
             H23)))))))))))))))))))))).
  Qed.
  Lemma wokc_fa0 : forall g, GzWokC.gz_wokc g -> GS.gz_size g <> 0 ->
    GzWokC.gz_wokc (GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)).
  Proof.
    intros g WC SZ. pose proof WC as (MDW & W1 & W2 & DRo & SK & AG0 & RS & FN & Z0 & ZN).
    refine (conj MDW (conj W1 (conj W2 (conj DRo (conj SK (conj AG0 (conj RS (conj (or_introl eq_refl) (conj _ _))))))))).
    - intros H. exfalso. exact (SZ H).
    - intros _. destruct (ZN SZ) as (SZW & IN & HP & D1 & D0).
      split; [exact SZW|]. split; [exact IN|]. split; [| split; [exact D1| exact D0]].
      destruct HP as [(a & Ea)|[(A0 & q & Eq & Q)|(q & Eq & Q0 & AP & QA)]].
      + left. exists a. exact Ea.
      + right. left. split; [reflexivity|]. exists q. split; [exact Eq| exact Q].
      + right. left. split; [reflexivity|]. exists q. split; [exact Eq|].
        change (0 <= q <= 2 * GS.gz_want g). clear - Q0 AP QA; lia.
  Qed.
  Lemma comp_gzrep_fa0 : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> FR.wmono DI.psegsS m m' -> GS.gz_mode g = GS.GZ_WRITE ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 108 <= a < p + 112) -> ~ (p + 144 <= a < p + 148) -> m' (wa a) = m (wa a)) ->
    rw_cells DI.psegsS m' (p + 108) [C4 (wz 0)] -> rw_cells DI.psegsS m' (p + 144) [C4 (wz 0)] ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m' L p (GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)).
  Proof.
    intros m m' L p g REP WM MDW AG C108 C144.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 108 <= a < p + 112) -> ~ (p + 144 <= a < p + 148) ->
                    m' (wa a) = m (wa a)) by (intros a Ha; apply AG; left; exact Ha).
    set (g' := GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn,
      (if GS.gz_avail_in g =? 0 then ni else GSP.gz_ptr_val ia (GS.gz_next_in g)), no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 21 cs0 ++ nth 21 cs0 (CB 0 []) :: firstn 5 (skipn 22 cs0) ++ nth 27 cs0 (CB 0 [])
                         :: skipn 28 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (RD : GSP.gz_rd g = false) by (unfold GSP.gz_rd; rewrite MDW; reflexivity).
      assert (CX : GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_finish g') fn) = C4 (wz 0)).
      { change (GSP.gz_rd g') with (GSP.gz_rd g). rewrite RD. reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 21 cs0 ++ GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_finish g') fn)
                         :: firstn 5 (skipn 22 cs0) ++ C4 (wz 0) :: skipn 28 cs0) by reflexivity end.
      rewrite CX.
      apply (cells_upd2 DI.psegsS m m' p 108 144 _ _ _ _ _ (C4 (wz 0)) (C4 (wz 0)) CL WM
               eq_refl eq_refl eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 21 cs0 (CB 0 [])))) with 4 in Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 27 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 28 cs0))) with 100 in Ha. apply AGS; clear - Ha; lia.
      - exact C108.
      - exact C144. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_av _ 0 ltac:(unfold GS.gz_u32; lia) (ranges_finish0 g RG))|].
    split.
    { assert (RS1 : GSP.gzrest DI.psegsS gz_defrep gz_infrep m' L p g pa ma ia oa).
      { apply (GSP.gzrest_munch DI.psegsS gz_defrep gz_infrep m m' L p g pa ma ia oa FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H. apply Hw. unfold GSP.gz_state_w. lia.
        + intros H. apply Hw. unfold GSP.gz_state_w. lia. }
      destruct RS1 as (Hpb & Hpc & Hmsg & Hbuf & Hs).
      split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hmsg|]. split; [| exact Hs].
      intros HB. destruct (Hbuf HB) as (BI & BO).
      assert (IL : GS.gz_in_live g' = (0, 0)).
      { unfold GS.gz_in_live. change (GS.gz_next_in g') with (GS.gz_next_in g). change (GS.gz_avail_in g') with 0.
        destruct (GS.gz_next_in g); reflexivity. }
      rewrite IL. split; [exact (GSP.buf_ok_empty _ _ _ _ _ _ _ BI)| exact BO]. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.
  Lemma comp_whandle_c_fa0 : forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : GS.gzst),
    GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
    GS.gz_size g <> 0 -> FR.wmono DI.psegsS m m' ->
    (forall a, GSP.gzfp (Lof d LBL) p g a -> ~ (p + 108 <= a < p + 112) -> ~ (p + 144 <= a < p + 148) ->
       m' (wa a) = m (wa a)) ->
    rw_cells DI.psegsS m' (p + 108) [C4 (wz 0)] -> rw_cells DI.psegsS m' (p + 144) [C4 (wz 0)] ->
    GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m' d LBL p (GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)).
  Proof.
    intros m m' d LBL p g (MD & REP & HV & (WK & NIc) & HIN) SZ WM AG C108 C144.
    pose proof WK as (WC & WX). pose proof WC as (MDW & _).
    split; [exact MD|].
    split; [exact (comp_gzrep_fa0 m m' _ p g REP WM MDW AG C108 C144)|].
    split; [exact HV|].
    split; [split|].
    - split; [exact (wokc_fa0 g WC SZ)| exact WX].
    - intros _. destruct (NIc SZ) as (b & s & k & Eb & Lk & C136). exists b, s, k. split; [exact Eb|]. split; [exact Lk|].
      apply (GSP.rw_cells_agree DI.psegsS m m' (p + 136) _ C136 WM). intros a Ha.
      cbn [cells_size csize GSP.c8] in Ha. apply AG; [left| |]; lia.
    - exact HIN.
  Qed.
  Lemma comp_gzrep_avr : forall (m m' : mem) (L : N -> option block) (p : Z) (G : GS.gzst) (v n136 : Z) (b : N)
      (s : list Z) (k : block),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p G -> FR.wmono DI.psegsS m m' -> GS.gz_mode G = GS.GZ_WRITE ->
    GS.gz_u32 v -> GS.gz_in G = Some (b, s) -> L b = Some k ->
    (forall a, GSP.gzfp L p G a -> ~ (p + 144 <= a < p + 148) -> m' (wa a) = m (wa a)) ->
    rw_cells DI.psegsS m' (p + 136) [C8 (wz n136)] -> (v <> 0 -> n136 = GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in G)) ->
    rw_cells DI.psegsS m' (p + 144) [C4 (wz v)] ->
    GSP.buf_ok DI.psegsS m' L (GS.gz_in G) (blk_addr k) (fst (GS.gz_in_live (GS.gz_set_avail_in v G)))
      (snd (GS.gz_in_live (GS.gz_set_avail_in v G))) ->
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m' L p (GS.gz_set_avail_in v G).
  Proof.
    intros m m' L p G v n136 b s k REP WM MDW U32 EIN Lk AG C136 HN C144 BOK.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (BUFS : GSP.gz_bufs G = true).
    { destruct (GSP.gz_bufs G) eqn:EB; [reflexivity|]. destruct (BF eq_refl) as (EI & _). rewrite EIN in EI.
      discriminate EI. }
    assert (IA : ia = blk_addr k).
    { destruct RS as (_ & _ & _ & Hbuf & _). destruct (Hbuf BUFS) as (BI & _). unfold GSP.buf_ok in BI. rewrite EIN in BI.
      destruct BI as ((k' & Lk' & Ak' & _) & _). rewrite Lk in Lk'. injection Lk' as <-. symmetry. exact Ak'. }
    subst ia.
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 144 <= a < p + 148) -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; left; exact Ha).
    set (G' := GS.gz_set_avail_in v G).
    exists pa, ma, (blk_addr k), oa, nx, st, jk, hw, ef, rs, fn, n136, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 26 cs0 ++ nth 26 cs0 (CB 0 []) :: [] ++ nth 27 cs0 (CB 0 []) :: skipn 28 cs0)
        by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c8 (if v =? 0 then n136 else GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in G')) = C8 (wz n136)).
      { destruct (Z.eqb_spec v 0) as [E0|E0]; [reflexivity|]. rewrite <- (HN E0). reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 26 cs0 ++ GSP.c8 (if v =? 0 then n136 else GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in G'))
                         :: [] ++ C4 (wz v) :: skipn 28 cs0) by reflexivity end.
      rewrite CX.
      apply (cells_upd2 DI.psegsS m m' p 136 144 _ _ _ _ _ (C8 (wz n136)) (C4 (wz v)) CL WM
               eq_refl eq_refl eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 26 cs0 (CB 0 [])))) with 8 in Ha. clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 27 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 28 cs0))) with 100 in Ha. apply AGS; clear - Ha; lia.
      - exact C136.
      - exact C144. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_av G v U32 RG)|].
    split.
    { assert (RS1 : GSP.gzrest DI.psegsS gz_defrep gz_infrep m' L p G pa ma (blk_addr k) oa).
      { apply (GSP.gzrest_munch DI.psegsS gz_defrep gz_infrep m m' L p G pa ma (blk_addr k) oa FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks G); [destruct Hb| right; exact Hb].
        + intros H. apply Hw. unfold GSP.gz_state_w. lia. }
      destruct RS1 as (Hpb & Hpc & Hmsg & Hbuf & Hs).
      split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hmsg|]. split; [| exact Hs].
      intros HB. destruct (Hbuf HB) as (_ & BO). split; [exact BOK| exact BO]. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.
  Lemma comp_whandle_c_restore : forall (m m' : mem) (dk : DS) (LBL1 : list block) (p : Z) (G g : GS.gzst),
    GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m dk LBL1 p G ->
    GzWokC.gz_wokc g -> GS.gz_size g <> 0 -> GS.gz_size G = GS.gz_size g -> GS.gz_want G = GS.gz_want g ->
    GS.gz_next_in G = GS.gz_next_in g -> GS.gz_u32 (GS.gz_avail_in g) -> FR.wmono DI.psegsS m m' ->
    (forall a, GSP.gzfp (Lof dk LBL1) p G a -> ~ (p + 144 <= a < p + 148) -> m' (wa a) = m (wa a)) ->
    rw_cells DI.psegsS m' (p + 144) [C4 (wz (GS.gz_avail_in g))] ->
    (forall b s k, GS.gz_in G = Some (b, s) -> Lof dk LBL1 b = Some k ->
       GSP.buf_ok DI.psegsS m' (Lof dk LBL1) (GS.gz_in G) (blk_addr k) (fst (GS.gz_in_live g)) (snd (GS.gz_in_live g))) ->
    GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m' dk LBL1 p (GS.gz_set_avail_in (GS.gz_avail_in g) G).
  Proof.
    intros m m' dk LBL1 p G g (MD & REP & HV & (WK & NIc) & HIN) Wg SZ ES EW ENI U32 WM AG C144 BOK.
    pose proof WK as (WC & WX). pose proof WC as (MDW & _).
    assert (SZG : GS.gz_size G <> 0) by (rewrite ES; exact SZ).
    destruct (NIc SZG) as (b & s & k & Eb & Lk & C136).
    assert (C136' : rw_cells DI.psegsS m' (p + 136) [GSP.c8 (GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in G))]).
    { apply (GSP.rw_cells_agree DI.psegsS m m' (p + 136) _ C136 WM). intros a Ha.
      cbn [cells_size csize GSP.c8] in Ha. apply AG; [left|]; lia. }
    assert (IL : GS.gz_in_live (GS.gz_set_avail_in (GS.gz_avail_in g) G) = GS.gz_in_live g).
    { unfold GS.gz_in_live. change (GS.gz_next_in (GS.gz_set_avail_in (GS.gz_avail_in g) G)) with (GS.gz_next_in G).
      change (GS.gz_avail_in (GS.gz_set_avail_in (GS.gz_avail_in g) G)) with (GS.gz_avail_in g).
      rewrite ENI. reflexivity. }
    split; [exact MD|].
    split.
    { apply (comp_gzrep_avr m m' _ p G (GS.gz_avail_in g) (GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in G)) b s k REP WM
               MDW U32 Eb Lk AG C136' (fun _ => eq_refl) C144).
      rewrite IL. exact (BOK b s k Eb Lk). }
    split; [exact HV|].
    split; [split|].
    - split; [exact (wokc_restore g G WC Wg SZ ES EW ENI)| exact WX].
    - intros _. exists b, s, k. split; [exact Eb|]. split; [exact Lk| exact C136'].
    - exact HIN.
  Qed.
   
  Lemma comp_whandle_fa0 : forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : GS.gzst),
    GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
    GS.gz_size g <> 0 -> FR.wmono DI.psegsS m m' ->
    (forall a, GSP.gzfp (Lof d LBL) p g a -> ~ (p + 108 <= a < p + 112) -> ~ (p + 144 <= a < p + 148) ->
       m' (wa a) = m (wa a)) ->
    rw_cells DI.psegsS m' (p + 108) [C4 (wz 0)] -> rw_cells DI.psegsS m' (p + 144) [C4 (wz 0)] ->
    GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m' d LBL p (GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)).
  Proof.
    intros m m' d LBL p g (MD & REP & HV & (WK & NIc) & HIN) SZ WM AG C108 C144.
    pose proof WK as (WG & WX).
    split; [exact MD|].
    split; [exact (comp_gzrep_fa0 m m' _ p g REP WM MD AG C108 C144)|].
    split; [exact HV|].
    split; [split|].
    - split; [exact (wok_fa0 g WG SZ)| exact WX].
    - intros _. destruct (NIc SZ) as (b & s & k & Eb & Lk & C136). exists b, s, k. split; [exact Eb|]. split; [exact Lk|].
      apply (GSP.rw_cells_agree DI.psegsS m m' (p + 136) _ C136 WM). intros a Ha.
      cbn [cells_size csize GSP.c8] in Ha. apply AG; [left| |]; lia.
    - exact HIN.
  Qed.
  Lemma comp_whandle_restore : forall (m m' : mem) (dk : DS) (LBL1 : list block) (p : Z) (G g : GS.gzst),
    GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m dk LBL1 p G ->
    WM.gz_wok g -> GS.gz_size g <> 0 -> GS.gz_size G = GS.gz_size g -> GS.gz_want G = GS.gz_want g ->
    GS.gz_next_in G = GS.gz_next_in g -> GS.gz_u32 (GS.gz_avail_in g) -> FR.wmono DI.psegsS m m' ->
    (forall a, GSP.gzfp (Lof dk LBL1) p G a -> ~ (p + 144 <= a < p + 148) -> m' (wa a) = m (wa a)) ->
    rw_cells DI.psegsS m' (p + 144) [C4 (wz (GS.gz_avail_in g))] ->
    (forall b s k, GS.gz_in G = Some (b, s) -> Lof dk LBL1 b = Some k ->
       GSP.buf_ok DI.psegsS m' (Lof dk LBL1) (GS.gz_in G) (blk_addr k) (fst (GS.gz_in_live g)) (snd (GS.gz_in_live g))) ->
    GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m' dk LBL1 p (GS.gz_set_avail_in (GS.gz_avail_in g) G).
  Proof.
    intros m m' dk LBL1 p G g (MD & REP & HV & (WK & NIc) & HIN) Wg SZ ES EW ENI U32 WM AG C144 BOK.
    pose proof WK as (WG & WX).
    assert (SZG : GS.gz_size G <> 0) by (rewrite ES; exact SZ).
    destruct (NIc SZG) as (b & s & k & Eb & Lk & C136).
    assert (C136' : rw_cells DI.psegsS m' (p + 136) [GSP.c8 (GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in G))]).
    { apply (GSP.rw_cells_agree DI.psegsS m m' (p + 136) _ C136 WM). intros a Ha.
      cbn [cells_size csize GSP.c8] in Ha. apply AG; [left|]; lia. }
    assert (IL : GS.gz_in_live (GS.gz_set_avail_in (GS.gz_avail_in g) G) = GS.gz_in_live g).
    { unfold GS.gz_in_live. change (GS.gz_next_in (GS.gz_set_avail_in (GS.gz_avail_in g) G)) with (GS.gz_next_in G).
      change (GS.gz_avail_in (GS.gz_set_avail_in (GS.gz_avail_in g) G)) with (GS.gz_avail_in g).
      rewrite ENI. reflexivity. }
    split; [exact MD|].
    split.
    { apply (comp_gzrep_avr m m' _ p G (GS.gz_avail_in g) (GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in G)) b s k REP WM
               MD U32 Eb Lk AG C136' (fun _ => eq_refl) C144).
      rewrite IL. exact (BOK b s k Eb Lk). }
    split; [exact HV|].
    split; [split|].
    - split; [exact (wok_restore g G WG Wg SZ ES EW ENI)| exact WX].
    - intros _. exists b, s, k. split; [exact Eb|]. split; [exact Lk| exact C136'].
    - exact HIN.
  Qed.

  

  Lemma comp_lof_keep : forall (st : PState) (LB LBL LBL1 : list block) (m1 : mem) (d dk : DS) (b : N) (k : block),
    lbl_relS (DState.d_blocks d) LBL -> lbl_relS (DState.d_blocks dk) LBL1 -> RHEAP st (LB ++ LBL1) m1 ->
    DState.d_blocks dk = DState.d_blocks d -> GC.gz_lkeep bmapS d dk LBL LBL1 ->
    Lof d LBL b = Some k -> Lof dk LBL1 b = Some k.
  Proof.
    intros st LB LBL LBL1 m1 d dk b k LRd LR1 RH1 DBk LKP Lb.
    pose proof (GZ_BMAP_LOOKUP _ _ b k LRd Lb) as LKb.
    assert (LKb' : ZHooksD.blk_lookup b (DState.d_blocks dk) = ZHooksD.blk_lookup b (DState.d_blocks d))
      by (rewrite DBk; reflexivity).
    assert (IK : In k LBL1) by exact (LKP b _ k LKb ltac:(rewrite LKb'; exact LKb) Lb).
    assert (NDL1 : List.NoDup (map blk_id LBL1)).
    { pose proof (GZ_RHEAP_NODUP st (LB ++ LBL1) m1 RH1) as NDA. rewrite map_app in NDA.
      exact (NoDup_app_remove_l _ _ NDA). }
    exact (GZ_BMAP_KEEP _ _ _ _ b k LRd LR1 NDL1 Lb LKb' IK).
  Qed.
   
  Lemma comp_ibk_lof : forall (L L' : N -> option block) (g g' : GS.gzst) (m m' : mem),
    (forall b k, L b = Some k -> L' b = Some k) -> GS.gz_in g' = GS.gz_in g ->
    comp_ibk L' g' m m' -> comp_ibk L g m m'.
  Proof.
    intros L L' g g' m m' HL E H b s k a Eg Lb R. apply (H b s k a); [rewrite E; exact Eg| exact (HL b k Lb)| exact R].
  Qed.
  

  Lemma comp_gzfp_sub : forall (st : PState) (LB LBL1 : list block) (m1 : mem) (L L1 : N -> option block) (p : Z)
      (g g1 : GS.gzst) (a : Z),
    RHEAP st (LB ++ LBL1) m1 -> GSP.gz_in_heap L1 g1 LBL1 ->
    GSP.blk_is L (GS.gz_self g) p 248 -> GSP.blk_is L1 (GS.gz_self g1) p 248 ->
    (forall b, In b (GS.gz_blks g1) -> In b (GS.gz_blks g)) ->
    (forall b k, L b = Some k -> L1 b = Some k) ->
    (forall b k, In b (GS.gz_blks g1) -> L1 b = Some k -> L b = Some k) ->
    GSP.gzfp L1 p g1 a -> GSP.gzfp L p g a.
  Proof.
    intros st LB LBL1 m1 L L1 p g g1 a RH1 HIN1 BS BS1 B1B LD1 LDb [Hp|(b0 & k & Hb1 & Hs1 & Lk & Hr)];
      [left; exact Hp|].
    pose proof HIN1 as (_ & HINb1 & INJ1).
    pose proof BS as (ks & Lks & Aks & Nks). pose proof BS1 as (ks1 & Lks1 & Aks1 & Nks1).
    right. exists b0, k. split; [exact (B1B b0 Hb1)|]. split; [| split; [exact (LDb b0 k Hb1 Lk)| exact Hr]].
    intros E. subst b0.
    pose proof (LD1 _ ks Lks) as Lks'. rewrite Lk in Lks'. injection Lks' as <-.
    destruct (HINb1 _ Hb1) as (k2 & Lk2 & Ik2). rewrite Lk in Lk2. injection Lk2 as <-.
    destruct (HINb1 (GS.gz_self g1) ltac:(left; reflexivity)) as (k3 & Lk3 & Ik3). rewrite Lks1 in Lk3.
    injection Lk3 as <-.
    destruct (GZ_RHEAP_GAP st (LB ++ LBL1) m1 k ks1 RH1 ltac:(apply in_or_app; right; exact Ik2)
                ltac:(apply in_or_app; right; exact Ik3)
                (fun Ekk => Hs1 (INJ1 _ (GS.gz_self g1) k ks1 Hb1 ltac:(left; reflexivity) Lk Lks1 Ekk))) as [H|H];
      clear - H Aks Nks Aks1 Nks1; lia.
  Qed.
  

  Lemma comp_post_rebase :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc0 fc : bv 32) (m m1 : mem) (st st' : PState)
           (d dk : DS) (LB LBL LBL1 : list block) (lo B p : Z) (g g1 : GS.gzst)
           (res : (Z * GS.gzst * list Z) * DS) (ms' : machine_state),
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st dk m1 LBL1 fc B ->
      comp_ibk (Lof d LBL) g m m1 ->
      GC.gz_bkeep d dk LBL (GSP.gzfp (Lof d LBL) p g) -> GC.gz_lkeep bmapS d dk LBL LBL1 ->
      dk = ZK.zexit (ghost_of dk) d ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1 ->
      Permutation (GS.gz_blks g1) (GS.gz_blks g) -> GS.gz_in g1 = GS.gz_in g ->
      (forall b s, GS.gz_out g = Some (b, s) -> exists s1, GS.gz_out g1 = Some (b, s1)) ->
      (forall q0, GS.gz_next_in g = GS.GpBuf q0 -> exists q1, GS.gz_next_in g1 = GS.GpBuf q1) ->
      GS.gz_size g1 <> 0 ->
      (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
       GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1) ->
      GS.gz_avail_in g1 <= GS.gz_avail_in g ->
      comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL1 lo B p m1 g1 dk res st' ms' ->
      comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d res st' ms'.
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fc m m1 st st' d dk LB LBL LBL1 lo B p g g1 res ms'
           WH PRE RP1 IBK1 BKP LKP DKE WH1 PERM EI1 EO1 GP1 SZ1 STR1 AV1 POST2.
    destruct res as [[[r G] e] d'].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_c_post5, GW.gz_w_post in POST2.
    destruct POST2 as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & m' & LBL' & EMS &
                       CP2 & BK2 & LK2 & (WH2 & BUF2 & STR2 & AV2 & GP2 & IBK2)).
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & LRd & _) & _).
    pose proof RP1 as ((_ & _ & _ & RH1 & LR1 & _) & _).
    pose proof WH1 as (_ & REP1 & _ & _ & HIN1).
    assert (DBk : DState.d_blocks dk = DState.d_blocks d)
      by (clear - DKE; rewrite DKE; unfold ZK.zexit; destruct d; reflexivity).
    assert (LD1 : forall b k, Lof d LBL b = Some k -> Lof dk LBL1 b = Some k)
      by (intros b k Lb; exact (comp_lof_keep st LB LBL LBL1 m1 d dk b k LRd LR1 RH1 DBk LKP Lb)).
    pose proof HIN as (_ & HINb & _).
    assert (B1B : forall b, In b (GS.gz_blks g1) -> In b (GS.gz_blks g)) by (intros b Hb; exact (Permutation_in _ PERM Hb)).
    assert (LDb : forall b k, In b (GS.gz_blks g1) -> Lof dk LBL1 b = Some k -> Lof d LBL b = Some k).
    { intros b k Hb Lb. destruct (HINb b (B1B b Hb)) as (k' & Lk' & _).
      rewrite (LD1 b k' Lk') in Lb. injection Lb as <-. exact Lk'. }
    pose proof REP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BS & _).
    pose proof REP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BS1 & _).
    assert (XSUB : forall a, GSP.gzfp (Lof dk LBL1) p g1 a -> GSP.gzfp (Lof d LBL) p g a)
      by (intros a Ha; exact (comp_gzfp_sub st LB LBL1 m1 _ _ p g g1 a RH1 HIN1 BS BS1 B1B LD1 LDb Ha)).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_c_post5, GW.gz_w_post.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m', LBL'.
    split; [exact EMS|].
     
    split.
    { pose proof RP1 as (DP1 & _). pose proof CP2 as (DP2 & XP2 & ND2 & ID2).
      pose proof DP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & R10).
      pose proof (GzDpostSeqP.gz_dpost_trans DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                    GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST sp tp LB LBL LBL1 LBL' _ _ lo B m m1 m'
                    st st' dk d' DP1 DP2 R10) as DP.
      apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun a => GSP.gzfp (Lof d LBL) p g a \/ GSP.gzfp (Lof dk LBL1) p g1 a));
        [| intros x [H|H]; [exact H| exact (XSUB x H)]].
      exact (conj DP (conj XP2 (conj ND2 ID2))). }
     
    split.
    { intros x ex Lx. destruct (BKP x ex Lx) as [Lk|Hw]; [| right; exact Hw].
      destruct (BK2 x ex Lk) as [Lk'|Hw2]; [left; exact Lk'|].
      right. intros k Ik Ek a Ha.
      pose proof RP1 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & R10) & _).
      destruct (R10 k Ik) as [Ik1|Hw]; [| exact (Hw a Ha)].
      exact (XSUB a (Hw2 k Ik1 Ek a Ha)). }
    split.
    { intros x ex k Lx Lx' Bx.
      assert (Lxk : ZHooksD.blk_lookup x (DState.d_blocks dk) = Some ex) by (rewrite DBk; exact Lx).
      exact (LK2 x ex k Lxk Lx' (LD1 x k Bx)). }
    split; [exact WH2|].
    split.
    { destruct BUF2 as (BI2 & BO2). split.
      - intros b0 s0' E0. destruct (BI2 b0 s0' ltac:(rewrite EI1; exact E0)) as (s1x & E1 & L1).
        exists s1x. split; [exact E1|].
        assert (IB : In b0 (GS.gz_blks g)).
        { pose proof (GSP.in_owned_in g b0 s0' E0) as H. unfold GSP.gz_owned in H.
          destruct (GS.gz_blks g); [destruct H| right; exact H]. }
        destruct (HINb b0 IB) as (k0 & Lk0 & _). rewrite L1, Lk0. exact (LD1 b0 k0 Lk0).
      - intros b0 s0' E0. destruct (EO1 b0 s0' E0) as (sg & Eg). destruct (BO2 b0 sg Eg) as (s1x & E1 & L1).
        exists s1x. split; [exact E1|].
        assert (IB : In b0 (GS.gz_blks g)).
        { pose proof (GSP.in_owned_out g b0 s0' E0) as H. unfold GSP.gz_owned in H.
          destruct (GS.gz_blks g); [destruct H| right; exact H]. }
        destruct (HINb b0 IB) as (k0 & Lk0 & _). rewrite L1, Lk0. exact (LD1 b0 k0 Lk0). }
    split; [intros WHs; exact (STR2 (STR1 WHs))|].
    split; [clear - AV1 AV2; lia|].
    split; [intros q2 H2 _; destruct (GP1 q2 H2) as (q3 & H3); exact (GP2 q3 H3 SZ1)|].
    exact (comp_ibk_trans _ _ _ m1 _ IBK1 (comp_ibk_lof (Lof d LBL) (Lof dk LBL1) g g1 m1 m' LD1 EI1 IBK2)).
  Qed.
   
  Lemma comp_rebase_implM :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc0 fc : bv 32) (m m1 : mem) (st st1 : PState)
           (d dk : DS) (LB LBL LBL1 : list block) (lo B p : Z) (g g1 : GS.gzst)
           (c : _) (ms : machine_state),
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st dk m1 LBL1 fc B ->
      comp_ibk (Lof d LBL) g m m1 ->
      GC.gz_bkeep d dk LBL (GSP.gzfp (Lof d LBL) p g) -> GC.gz_lkeep bmapS d dk LBL LBL1 ->
      dk = ZK.zexit (ghost_of dk) d ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1 ->
      Permutation (GS.gz_blks g1) (GS.gz_blks g) -> GS.gz_in g1 = GS.gz_in g ->
      (forall b s, GS.gz_out g = Some (b, s) -> exists s1, GS.gz_out g1 = Some (b, s1)) ->
      (forall q0, GS.gz_next_in g = GS.GpBuf q0 -> exists q1, GS.gz_next_in g1 = GS.GpBuf q1) ->
      GS.gz_size g1 <> 0 ->
      (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
       GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1) ->
      GS.gz_avail_in g1 <= GS.gz_avail_in g ->
      implM DI.psegsS c st1 (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL1 lo B p m1 g1 dk)
        ms ->
      implM DI.psegsS c st1 (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d) ms.
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fc m m1 st st1 d dk LB LBL LBL1 lo B p g g1 c ms
           WH PRE RP1 IBK1 BKP LKP DKE WH1 PERM EI1 EO1 GP1 SZ1 STR1 AV1 IM.
    eapply implM_mono; [exact IM|].
    intros res st' ms' H.
    exact (comp_post_rebase ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fc m m1 st st' d dk LB LBL LBL1 lo B p g
             g1 res ms' WH PRE RP1 IBK1 BKP LKP DKE WH1 PERM EI1 EO1 GP1 SZ1 STR1 AV1 H).
  Qed.
   
  Lemma cpre_deeper : forall (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word) (fc : bv 32)
      (lo B k : Z),
    cpre CD CT m st d LB LBL ra sp tp fc lo B -> 0 <= k -> lo <= bv_unsigned sp - k - CD ->
    cpre (CD + k) CT m st d LB LBL ra sp tp fc lo B.
  Proof.
    intros m st d LB LBL ra sp tp fc lo B k
      ((HR & HL & HND & HAUX & HSPB & (SC & ST & LOD & MI & SAP & TPR) & (EC & EAP1 & EAP2) & HSCH & HATOP & HBRK) & XP)
      K0 LK.
    pose proof XP as (HTP & _).
    assert (SEB : TS.SYS_END SYS_B <= ATOP).
    { assert (Ht : GC.gz_tsys SYS_B (Z_to_bv 64 RATPS) (TS.SYS_END SYS_B - 1))
        by (unfold GC.gz_tsys; left; unfold TS.PLAN_TAB, TS.SYS_END; lia).
      pose proof (GZ_TSYS_BELOW _ Ht). lia. }
    assert (EEB : bv_unsigned tp + -164 + 4 <= ATOP).
    { set (E := bv_unsigned tp + -164).
      assert (Ht : GC.gz_tsys SYS_B tp (E + 3)) by (unfold GC.gz_tsys; right; unfold E; lia).
      rewrite HTP in Ht. pose proof (GZ_TSYS_BELOW _ Ht). lia. }
    split; [| exact XP].
    refine (conj HR (conj HL (conj HND (conj HAUX (conj HSPB (conj _ (conj _ (conj HSCH (conj HATOP HBRK))))))))).
    - refine (conj SC (conj ST (conj _ (conj MI (conj _ TPR))))); [lia| left; lia].
    - refine (conj EC (conj _ EAP2)). left. lia.
  Qed.
   
  Lemma cpre_shallower : forall (D T k : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z),
    cpre (D + k) T m st d LB LBL ra sp tp fc lo B -> 0 <= k -> cpre D T m st d LB LBL ra sp tp fc lo B.
  Proof.
    intros D T k m st d LB LBL ra sp tp fc lo B
      ((HR & HL & HND & HAUX & HSPB & (SC & ST & LOD & MI & SAP & TPR) & (EC & EAP1 & EAP2) & HSCH & HATOP & HBRK) & XP)
      K0.
    split; [| exact XP].
    refine (conj HR (conj HL (conj HND (conj HAUX (conj HSPB (conj _ (conj _ (conj HSCH (conj HATOP HBRK))))))))).
    - refine (conj SC (conj ST (conj _ (conj MI (conj _ TPR))))); [lia|].
      destruct SAP as [H|H]; [left; lia| right; first [exact H| lia]].
    - refine (conj EC (conj _ EAP2)). destruct EAP1 as [H|H]; [left; lia| right; first [exact H| lia]].
  Qed.
  

  Lemma comp_hstore2 :
    forall (ra sp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL LBL1 : list block) (lo B : Z) (X : Z -> Prop) (p : Z) (frame : list cell) (m2 m3 : mem) (d2 : DS)
           (st2 : PState),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st2 d2 m2 LBL1 fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      (forall a, p <= a < p + 248 -> GC.gz_in_blks (LB ++ LBL1) a) ->
      0 <= p -> p + 248 <= ATOP ->
      rw_cells DI.psegsS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS m2 lo (bv_unsigned sp + -96) ->
      FR.munch [(p + 8, p + 172)] m2 m3 -> FR.wmono DI.psegsS m2 m3 -> mem_inv DI.psegsS m3 ->
      cpost sp tp LB LBL X lo m0 st2 d2 m3 LBL1 fc B /\
      rw_cells DI.psegsS m3 (bv_unsigned sp + -96) frame /\ stk DI.psegsS m3 lo (bv_unsigned sp + -96).
  Proof.
    intros ra sp tp fc0 fc m0 st0 d0 LB LBL LBL1 lo B X p frame m2 m3 d2 st2 PRE0 RPw XIN XSB XIN1 P0 PB FR FRS STk MU3 WM3
      MI3.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (_ & _ & LOD & _ & SAP & TPR) & (_ & EAP1 & EAP2) & _ & HATOP & _) &
                        (HTP & _)).
    apply (cd_lower _ _ _ CD_GE) in LOD.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 8 <= a < p + 172) -> m3 (wa a) = m2 (wa a))
      by exact (munch1_agree _ _ m2 m3 MU3).
    assert (FR3 : rw_cells DI.psegsS m3 (SP + -96) frame).
    { apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ FR WM3). intros a Ha. rewrite FRS in Ha.
      apply AG3; clear - Ha PB HATOP LOD SPR HA0; lia. }
    assert (ST3 : stk DI.psegsS m3 lo (SP + -96)).
    { apply (FR.stk_transport_disjoint DI.psegsS _ m2 m3 lo (SP + -96) STk MU3 WM3). cbn.
      clear - PB HATOP LOD; lia. }
    pose proof RPw as ((_ & _ & _ & RH2 & _ & _ & SC2 & EC2 & _) & _).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (APT : TS.SYS_END SYS_B <= p \/ p + 248 <= TS.PLAN_TAB SYS_B).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
        as [H|H]; [right| left]; clear - H; lia. }
    assert (APE : errno_addr tp + 4 <= p \/ p + 248 <= errno_addr tp).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [H|H]; rewrite <- HTP in H;
        [right| left]; clear - H; lia. }
    assert (STF3 : stk DI.psegsS m3 lo SP).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m3 _ _ FR3) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by (clear; lia).
      exact (FR.stk_merge DI.psegsS m3 lo (SP + -96) SP ST3 SK ltac:(clear - LOD; lia)). }
    pose proof (@KIT.gzk_store_cpost rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    split; [| split; [exact FR3| exact ST3]].
    apply (STORE sp tp LB LBL X lo m0 st2 d2 m2 LBL1 fc B d2 m3 RPw HTP HATOP ltac:(clear - LOD; lia) HSPB BLW WM3
             MI3 STF3);
      [| | | reflexivity| reflexivity| reflexivity| reflexivity].
    - intros x Hx1 Hx2 Hx3. apply MU3. cbn [FR.outside].
      split; [| exact I]. intros Hp. apply Hx2.
      split; [apply XSB; clear - Hp; lia| apply XIN1; clear - Hp; lia].
    - apply (SCP.sys_cells_magree DI.psegsS SYS_B _ m2 m3 _ (munch1_magree DI.psegsS _ _ m2 m3 MU3 WM3)); [| exact SC2].
      intros a Ha. unfold TS.PLAN_TAB, TS.SYS_END in *. clear - Ha APT; lia.
    - apply (GSP.rw_cells_agree DI.psegsS m2 m3 _ _ EC2 WM3). intros a Ha. cbn [cells_size csize] in Ha.
      pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
      apply AG3; clear - Ha APE TPR TPRg; lia.
  Qed.
  Lemma buf_ok_carry : forall (m m3 : mem) (L L' : N -> option block) (b : N) (s : list Z) (k : block) (lo hi : Z),
    GSP.buf_ok DI.psegsS m L (Some (b, s)) (blk_addr k) lo hi -> L b = Some k -> L' b = Some k ->
    (forall a, blk_addr k <= a < blk_addr k + Z.of_nat (length s) -> m3 (wa a) = m (wa a)) ->
    stk DI.psegsS m3 (blk_addr k) (blk_addr k + Z.of_nat (length s)) ->
    GSP.buf_ok DI.psegsS m3 L' (Some (b, s)) (blk_addr k) lo hi.
  Proof.
    intros m m3 L L' b s k lo hi ((k' & Lk' & Ak' & Sk') & RL & RH & (j1 & j2 & CL)) Lk Lk2 AG (S0 & S1 & SW).
    rewrite Lk in Lk'. injection Lk' as <-.
    split; [exists k; split; [exact Lk2| split; [reflexivity| exact Sk']]|].
    split; [exact RL|]. split; [exact RH|]. exists j1, j2.
    apply (DRA.rw_cells_magree DI.psegsS (fun a => blk_addr k <= a < blk_addr k + Z.of_nat (length s)) m m3 _ _);
      [| exact CL|].
    - intros a Ha Pa. split; [exact (AG a Pa)|]. intros _. exact (proj1 (SW a Pa)).
    - intros a Ha. cbn [cells_size csize] in Ha. clear - Ha RL RH. lia.
  Qed.
   
  Lemma zexit_ghost : forall (gh : ZH.zgS) (d : DS), ZK.zexit gh d = ZK.zexit (ghost_of (ZK.zexit gh d)) d.
  Proof. intros gh d. destruct d. destruct d_t. reflexivity. Qed.
   
  Lemma gzfp_perm : forall (L : N -> option block) (p : Z) (g1 g : GS.gzst) (x : Z),
    Permutation (GS.gz_blks g1) (GS.gz_blks g) -> GS.gz_self g1 = GS.gz_self g -> GSP.gzfp L p g1 x -> GSP.gzfp L p g x.
  Proof.
    intros L p g1 g x P S [H|(b & k & Hb & Hn & Hk & Hr)]; [left; exact H|].
    right. exists b, k. split; [exact (Permutation_in _ P Hb)|]. split; [rewrite <- S; exact Hn|].
    split; [exact Hk| exact Hr].
  Qed.
   
  Lemma comp_bytes_keep : forall (sp tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m : mem)
      (st : PState) (dk : DS) (m1 : mem) (LBL1 : list block) (fc : bv 32) (B a n : Z) (bs : list byte),
    cpost sp tp LB LBL X lo m st dk m1 LBL1 fc B ->
    (forall x, a <= x < a + n -> rclientS LB (bv_unsigned sp) x /\ ~ GC.gz_xsys SYS_B sched_fp tp x) ->
    (forall x, a <= x < a + n -> ~ X x) -> 0 < a ->
    a + n < 2^64 -> Z.of_nat (length bs) <= n -> bytes_at DI.psegsS m a bs -> bytes_at DI.psegsS m1 a bs.
  Proof.
    intros sp tp LB LBL X lo m st dk m1 LBL1 fc B a n bs CP SK NX AP AN LN BY.
    pose proof CP as ((_ & _ & _ & _ & _ & RPk & _) & _).
    apply (bytes_at_agree DI.psegsS m m1 _ _ BY). intros x Hx.
    assert (Xw : a <= x < a + n) by lia.
    destruct (SK x Xw) as (CL & NXS).
    assert (CL2 : rclientS (LB ++ LBL) (bv_unsigned sp) x).
    { pose proof GZ_RCLIENT_MONO as MONO. unfold GC.GZ_RCLIENT_MONO in MONO.
      apply (MONO LB (LB ++ LBL) (bv_unsigned sp) (bv_unsigned sp) x CL ltac:(lia)).
      intros (k & Ik & Rk). exists k. split; [apply in_or_app; left; exact Ik| exact Rk]. }
    exact (proj1 (GZ_RPRES_CLIENT _ _ _ _ _ x RPk ltac:(lia) CL2
                    ltac:(intros [H|H]; [exact (NX x Xw H)| exact (NXS H)]))).
  Qed.
  

  Lemma comp_tail_rstS :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z),
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      mem_inv DI.psegsS m -> stk DI.psegsS m lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 -> GS.gz_reset g <> 0 ->
      GS.gz_avail_in g = 0 -> flush = WM.ZW_NO_FLUSH ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17 x18
                 x19 x20 x21 x22 x23 x24 x25 s10 s11 x28 x29 x30 x31)
            F (wz CW.COMP_f8) fc None m (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31
           F fc m j st d LB LBL p g flush ext lo B WH PRE MI1 ST1 FR1 SZ DR0 FN0 RS1 AV FL0.
    unfold GW.gz_comp_z.
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free DI.psegsS _ ZHooksD.G0 _ d (0, g, ext) (ZH.gs0 d)).
    { unfold WM.gz_comp_x.
      destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
      cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
      rewrite DR0, FN0. cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
      unfold WM.gz_comp_tail.
      replace (GS.gz_reset g =? 0) with false by (symmetry; apply Z.eqb_neq; exact RS1).
      rewrite AV, FL0. reflexivity. }
    { reflexivity. }
    rewrite (ZK.zexit_gs0 d).
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & _).
    destruct (comp_fields m _ p g REP) as (C40 & C64 & C144 & RG).
    pose proof WK as ((MDW & W2 & W8 & _ & _ & _ & RSR & _ & _ & SN) & WX).
    assert (RSV : GS.gz_reset g = 1) by (destruct RSR as [H|H]; [contradiction| exact H]).
    destruct (comp_rfcells m _ p g REP MDW) as (C104 & C108).
    rewrite RSV in C104. rewrite AV in C144.
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    apply (cd_lower _ _ _ CD_GE) in LOD.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    assert (FZ : flush = 0) by (rewrite FL0; reflexivity). subst flush.
    apply (CW.comp_rstS _ p 1 m F fc);
      [clear - PB; lia| clear - PB HAH; lia| clear; lia| clear; lia| exact C104| exact C144|].
    eapply (CW.comp_epi _ (bv_unsigned sp) lo j); [exact MI1| exact ST1| clear - LOD; lia| exact FR1|].
    intros STF. rewrite wz_unsigned.
    apply evt_done.
     
    assert (KP : forall a, 0 <= a < ATOP -> m (wa a) = m (wa a)) by (intros a _; reflexivity).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_c_post5, GW.gz_w_post.
    do 14 eexists. exists F, fc, m, LBL.
    split; [reflexivity|].
    split.
    { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False)); [| intros x []].
      exact (KIT.gzk_inv_init DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               CD CT 96 m st d LB LBL ra sp tp fc lo B m
               ltac:(clear - CD_GE; lia) PRE (FR.munch_refl _ m) (FR.wmono_refl DI.psegsS m) MI1 STF). }
    split; [intros x e H; left; exact H|].
    split; [intros x e k H1 H2 H3; exact (BMAP_IN _ _ _ _ H3)|].
    split; [exact WH|].
    split.
    { split; intros b s E; exists s; (split; [exact E| reflexivity]). }
    split; [intros WHs; exact WHs|].
    split; [clear; lia|].
    split; [intros q2 E _; exists q2; exact E|].
    exact (comp_ibk_refl _ g m).
  Qed.

  

  Definition comp_fuel : Prop :=
    forall (fl : Z) (g' : GS.gzst) (ext' : list Z), 0 <= fl <= 5 -> WR.gz_wokwc g' -> GS.gz_size g' <> 0 ->
      GS.gz_direct g' = 0 -> 0 <= GS.gz_avail_in g' < 2 ^ 32 ->
      negb (GS.gz_reset g' =? 0) && (GS.gz_avail_in g' =? 0) && (fl =? WM.ZW_NO_FLUSH) = false ->
      length (WM.in_src g' ext') = Z.to_nat (GS.gz_avail_in g') -> Forall (fun b => 0 <= b < 256) (WM.in_src g' ext') ->
      comp_fl_endsx fl (WM.dfuel (comp_g0 g')) (comp_g0 g') ext' = true.

  

  Lemma comp_tail2 :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word)
           (F : bvmap 5 word) (fc0 fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d dk : DS)
           (LB LBL LBL1 : list block) (p : Z) (g g1 : GS.gzst) (flush : Z) (lo B : Z) (ext : list Z),
      0 <= flush <= 5 ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st dk m1 LBL1 fc B ->
      comp_ibk (Lof d LBL) g m m1 ->
      GC.gz_bkeep d dk LBL (GSP.gzfp (Lof d LBL) p g) -> GC.gz_lkeep bmapS d dk LBL LBL1 ->
      DState.d_sched32 dk = DState.d_sched32 d -> DState.d_cfg dk = DState.d_cfg d ->
      DState.d_alloc_n dk = DState.d_alloc_n d -> dk = ZK.zexit (ghost_of dk) d ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) -> mem_inv DI.psegsS m1 ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1 ->
      Permutation (GS.gz_blks g1) (GS.gz_blks g) -> GS.gz_in g1 = GS.gz_in g ->
      (forall b s, GS.gz_out g = Some (b, s) -> exists s1, GS.gz_out g1 = Some (b, s1)) ->
      (forall q0, GS.gz_next_in g = GS.GpBuf q0 -> exists q1, GS.gz_next_in g1 = GS.GpBuf q1) ->
      (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
       GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1) ->
      GS.gz_avail_in g1 <= GS.gz_avail_in g ->
      GS.gz_size g1 <> 0 -> GS.gz_direct g1 = 0 -> GS.gz_finish g1 = 0 ->
      comp_gpat m1 LB (bv_unsigned sp) tp (GSP.gzfp (Lof dk LBL1) p g1) g1 ext -> comp_ext0 g1 ext ->
      comp_cin0 LB (bv_unsigned sp) tp (GSP.gzfp (Lof dk LBL1) p g1) g1 ->
      comp_fuel ->
      implM DI.psegsS (GW.gz_comp_z g1 ext flush dk) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17 x18
                 x19 x20 x21 x22 x23 x24 x25 s10 s11 x28 x29 x30 x31)
            F (wz CW.COMP_f8) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31
           F fc0 fc m m1 j st d dk LB LBL LBL1 p g g1 flush lo B ext
           FLR WH PRE RP1 IBK1 BKP LKP DS DC DA DKE FR1 ST1 MI1 WH1 PERM EI1 EO1 GP1 STR1 AV1 SZ1 DR1 FN1 GPA EX0 NST FUEL.
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) &
                       (HTP & HSP16 & HRA & _)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    apply (cd_lower _ _ _ CD_GE) in LOD.
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    assert (XIN : forall a, GSP.gzfp (Lof d LBL) p g a -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN Ha)).
    assert (STF1 : stk DI.psegsS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m1 _ _ FR1) as SKf. cbn [cells_size csize] in SKf.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SKf by (clear; lia).
      exact (FR.stk_merge DI.psegsS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SKf ltac:(clear - LOD SPR; lia)). }
     
    pose proof (@KIT.gzk_pre_k rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 CD CT CD CT 0
                  m st d LB LBL ra ra sp tp fc0 lo B (GSP.gzfp (Lof d LBL) p g) st dk m1 LBL1 fc) as PRE2.
    specialize (PRE2 ltac:(clear; lia) eq_refl ltac:(pose proof CD_GE; clear - CD_GE; lia) ltac:(clear; lia)
                  ltac:(clear; lia) PRE RP1 XIN DS DC DA
                  ltac:(replace (bv_unsigned sp - 0) with (bv_unsigned sp) by (clear; lia); exact STF1) HRA).
    replace (bv_unsigned sp - 0) with (bv_unsigned sp) in PRE2 by (clear; lia).
    rewrite wz_unsigned in PRE2.
     
    pose proof (KIT.gzk_inv_init DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  CD CT 0 m1 st dk LB LBL1 ra sp tp fc lo B m1 ltac:(pose proof CD_GE; clear - CD_GE; lia) PRE2
                  (FR.munch_refl _ m1) (FR.wmono_refl DI.psegsS m1) MI1 STF1) as RP0F.
    assert (RP0 : cpost sp tp LB LBL1 (fun a => GSP.gzfp (Lof dk LBL1) p g1 a /\ comp_notin (Lof dk LBL1) g1 a) lo m1 st dk
                    m1 LBL1 fc B).
    { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL1 (fun _ => False)); [exact RP0F| intros x []]. }
    assert (DKE0 : dk = ZK.zexit (ghost_of dk) dk) by exact (eq_sym (ZK.zexit_gs0 dk)).
     
    apply (comp_rebase_implM ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fc m m1 st st d dk LB LBL LBL1 lo B p g
             g1 _ _ WH PRE RP1 IBK1 BKP LKP DKE WH1 PERM EI1 EO1 GP1 SZ1 STR1 AV1).
     
    pose proof WH1 as (MD1 & REP1 & HV1 & (WK1 & NI1) & HIN1).
    pose proof PRE2 as ((HR2 & _ & _ & _ & _ & (SC2 & _) & _) & _).
    destruct (comp_fields m1 _ p g1 REP1) as (_ & _ & _ & RG1).
    assert (AV0 : 0 <= GS.gz_avail_in g1) by (unfold GS.gz_ranges, GS.gz_u32, GS.gz_s32, GS.gz_s64 in RG1; lia).
    assert (AV32 : 0 <= GS.gz_avail_in g1 < 2 ^ 32) by (unfold GS.gz_ranges, GS.gz_u32, GS.gz_s32, GS.gz_s64 in RG1; lia).
    pose proof (comp_hax m1 LB (bv_unsigned sp) tp _ g1 ext GPA EX0 AV0) as HAx.
    assert (HAw : forall a, GS.gz_next_in g1 = GS.GpAt a -> 0 < GS.gz_avail_in g1 ->
                    Forall (fun x => 0 <= x < 256) ext /\ GS.gz_avail_in g1 <= Z.of_nat (length ext)
                    /\ GS.gz_avail_in g1 < 2^31).
    { intros a NQ AP. destruct (GPA a NQ AP) as (_ & _ & BE & AL & A31 & _). split; [exact BE|]. split; [exact AL| exact A31]. }
    pose proof (comp_winv_wokc2 g1 ext WK1 SZ1 DR1 AV0 HAw EX0) as WV1.
    assert (LEN1 : length (WM.in_src g1 ext) = Z.to_nat (GS.gz_avail_in g1)).
    { pose proof WV1 as (_ & _ & _ & _ & _ & _ & _ & _ & L). exact L. }
    pose proof (comp_winv_src_bytes g1 ext WV1) as BYT1.
    pose proof (CRC.gz_comp_run_bufs_c g1 ext flush WK1 FLR SZ1 HAx EX0) as RUNF.
    destruct (negb (GS.gz_reset g1 =? 0) && (GS.gz_avail_in g1 =? 0) && (flush =? WM.ZW_NO_FLUSH)) eqn:RSN.
    -  
      apply andb_true_iff in RSN. destruct RSN as (RSN & FL0). apply andb_true_iff in RSN. destruct RSN as (RS1 & AVz).
      apply negb_true_iff, Z.eqb_neq in RS1. apply Z.eqb_eq in AVz. apply Z.eqb_eq in FL0.
      exact (comp_tail_rstS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31
               F fc m1 j st dk LB LBL1 p g1 flush ext lo B WH1 PRE2 MI1 ST1 FR1 SZ1 DR1 FN1 RS1 AVz FL0).
    -  
      pose proof (FUEL flush g1 ext FLR WK1 SZ1 DR1 AV32 ltac:(first [exact RSN| reflexivity]) LEN1 BYT1) as ENDS.
      destruct (dloop_mret (WM.dfuel (comp_g0 g1)) (comp_g0 g1) ext flush 0 (ghost_of dk))
        as ([[co gf] ef] & gh' & DL & _).
      destruct co as [|rt|].
      + set (G1 := if flush =? WM.ZW_FINISH then GS.gz_set_reset 1 gf else gf).
        assert (MODEL : WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0))
                          StrError.strerror_m g1 ext flush (ZH.gs0 dk) = Prog.MRet ((0, G1, ef), gh'))
          by exact (comp_x_deflok g1 ext flush dk gf ef gh' SZ1 DR1 FN1 RSN DL).
        destruct (RUNF (ZH.gs0 dk) (SCP.sys_cells_wf _ _ _ _ SC2))
          as (ra' & gh2 & es & ERUN & _ & _ & _ & _ & _ & _ & _ & _ & _ & RR).
        cbv beta in ERUN. rewrite MODEL in ERUN. injection ERUN as ERa _. subst ra'.
        destruct RR as (WRC & WRS & RAV & _ & _ & (_ & _ & RHV)).
        cbn [fst snd] in WRC, WRS, RAV, RHV.
        assert (RRG : comp_rr g1 G1).
        { unfold comp_rr. split; [exact (proj1 WRC)|].
          split; [intros H; first [exact (WRS H)| exact (proj1 (WRS H))]|].
          split; [exact RAV| first [exact RHV| symmetry; exact RHV]]. }
        exact (comp_tail_OK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31
                 F fc fc m1 m1 j st dk dk LB LBL1 p g1 g1 flush lo B ext gf ef gh'
                 FLR WH1 PRE2 RP0 eq_refl eq_refl eq_refl DKE0 FR1 ST1 WH1 eq_refl eq_refl
                 (fun b s E => ex_intro _ s E) (fun q0 E => ex_intro _ q0 E) SZ1 DR1 FN1 RSN GPA EX0 NST ENDS DL RRG).
      + assert (RES0 : forall (g2 : GS.gzst) (gh : ZH.zgS),
                   GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) (comp_wrg flush rt (ZH.gs_errno gh') gf) WM.ZW_ERRNO
                     (Some (StrError.strerror_m (ZH.gs_errno gh'))) gh' = Prog.MRet (g2, gh) ->
                   WR.gz_wokwc g2 /\ (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1 -> WR.gz_wokw g2)
                   /\ GS.gz_avail_in g2 <= GS.gz_avail_in g1).
        { intros g2 gh E.
          destruct (RUNF (ZH.gs0 dk) (SCP.sys_cells_wf _ _ _ _ SC2))
            as (ra' & gh2 & es & ERUN & _ & _ & _ & _ & _ & _ & _ & _ & _ & RR).
          cbv beta in ERUN. rewrite (comp_x_deflwr g1 ext flush dk rt gf ef gh' SZ1 DR1 FN1 RSN DL) in ERUN.
          unfold ZIface.sbind in ERUN. cbv beta in ERUN.
          match type of ERUN with context [GzErrorS.gz_error_h ?h ?a ?b ?c ?s] =>
            replace (GzErrorS.gz_error_h h a b c s) with (Prog.MRet (g2, gh)) in ERUN by (symmetry; exact E) end.
          cbn in ERUN. injection ERUN as ERa _. subst ra'.
          destruct RR as (WRC & WRS & RAV & _). cbn [fst snd] in WRC, WRS, RAV.
          split; [exact (proj1 WRC)| split; [| exact RAV]].
          intros (_ & _ & _ & (WKs & _) & _). first [exact (proj1 (WRS WKs))| exact (WRS WKs)]. }
        exact (comp_tail_Wr ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31
                 F fc fc m1 m1 j st dk dk LB LBL1 p g1 g1 flush lo B ext rt gf ef gh'
                 FLR WH1 PRE2 RP0 eq_refl eq_refl eq_refl DKE0 FR1 ST1 WH1 eq_refl eq_refl
                 (fun b s E => ex_intro _ s E) (fun q0 E => ex_intro _ q0 E) SZ1 DR1 FN1 RSN GPA EX0 NST ENDS DL
                 (keep7_refl g1) RES0).
      + assert (RES0 : forall (g2 : GS.gzst) (gh : ZH.zgS),
                   GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT) gh'
                     = Prog.MRet (g2, gh) ->
                   WR.gz_wokwc g2 /\ (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1 -> WR.gz_wokw g2)
                   /\ GS.gz_avail_in g2 <= GS.gz_avail_in g1).
        { intros g2 gh E.
          destruct (RUNF (ZH.gs0 dk) (SCP.sys_cells_wf _ _ _ _ SC2))
            as (ra' & gh2 & es & ERUN & _ & _ & _ & _ & _ & _ & _ & _ & _ & RR).
          cbv beta in ERUN. rewrite (comp_x_deflcor g1 ext flush dk gf ef gh' SZ1 DR1 FN1 RSN DL) in ERUN.
          unfold ZIface.sbind in ERUN. cbv beta in ERUN.
          match type of ERUN with context [GzErrorS.gz_error_h ?h ?a ?b ?c ?s] =>
            replace (GzErrorS.gz_error_h h a b c s) with (Prog.MRet (g2, gh)) in ERUN by (symmetry; exact E) end.
          cbn in ERUN. injection ERUN as ERa _. subst ra'.
          destruct RR as (WRC & WRS & RAV & _). cbn [fst snd] in WRC, WRS, RAV.
          split; [exact (proj1 WRC)| split; [| exact RAV]].
          intros (_ & _ & _ & (WKs & _) & _). first [exact (proj1 (WRS WKs))| exact (WRS WKs)]. }
        exact (comp_tail_Cor ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31
                 F fc fc m1 m1 j st dk dk LB LBL1 p g1 g1 flush lo B ext gf ef gh'
                 FLR WH1 PRE2 RP0 eq_refl eq_refl eq_refl DKE0 FR1 ST1 WH1 eq_refl eq_refl
                 (fun b s E => ex_intro _ s E) (fun q0 E => ex_intro _ q0 E) SZ1 DR1 FN1 RSN GPA EX0 NST ENDS DL
                 (keep7_refl g1) RES0).
  Qed.

   
  Lemma comp_entry :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : GS.gzst)
           (flush : Z) (ext : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = flush -> 0 <= flush <= 5 ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 ->
      (forall (m1 : mem) (j : list byte),
         FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
         stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
         rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
           [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
         implM DI.psegsS (GW.gz_comp_z g ext flush d) st
           (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
           (MS (mkR ra (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) (wz (GS.gz_size g)) (wz flush)
                    a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS))) ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz AP.f_gz_comp) fc None m (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g flush ext lo B HA0 HA1 FLR WH PRE SZ BODY.
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    destruct (comp_fields m _ p g REP) as (C40 & _ & _ & _).
    pose proof WK as ((_ & W2 & W8 & _ & _ & _ & _ & _ & _ & SN) & _).
    destruct (SN SZ) as (SZW & _).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    apply (cd_lower _ _ _ CD_GE) in LOD.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    assert (A0 : a0 = wz p) by (rewrite <- HA0; symmetry; apply wz_unsigned). subst a0.
    assert (A1 : a1 = wz flush) by exact (comp_wz_flush a1 flush HA1 (proj1 FLR)). subst a1.
    pose (P0 := fun ms : machine_state => exists (m1 : mem) (j : list byte),
                  ms = MS (mkR ra (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) (wz (GS.gz_size g))
                             (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)
                  /\ FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 /\ FR.wmono DI.psegsS m m1
                  /\ mem_inv DI.psegsS m1 /\ stk DI.psegsS m1 lo (bv_unsigned sp + -96)
                  /\ rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
                       [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    apply (implM_evt DI.psegsS _ _ _ P0).
    - apply evt_wz_sp.
      apply (CW.comp_pro1 _ p (bv_unsigned sp) lo (GS.gz_size g));
        [clear - PB; lia| clear - PB HAH; lia| exact MI| exact ST| clear - LOD; lia| clear - PB HATOP LOD; lia| exact C40|
         clear - SZW W2 W8; lia| exact SZ|].
      intros m1 j MU1 WM1 MI1 ST1 FR1.
      apply evt_done. exists m1, j. split; [reflexivity|].
      exact (conj MU1 (conj WM1 (conj MI1 (conj ST1 FR1)))).
    - intros ms' (m1 & j & -> & MU1 & WM1 & MI1 & ST1 & FR1).
      exact (BODY m1 j MU1 WM1 MI1 ST1 FR1).
  Qed.

  

  Lemma comp_xsub : forall (ra sp tp : word) (fc0 fc : bv 32) (m m1 : mem) (st st1 : PState) (d dk : DS)
      (LB LBL LBL1 : list block) (lo B p : Z) (X : Z -> Prop) (g g1 : GS.gzst) (a : Z),
    GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
    cpre CD CT m st d LB LBL ra sp tp fc0 lo B ->
    cpost sp tp LB LBL X lo m st1 dk m1 LBL1 fc B ->
    GC.gz_lkeep bmapS d dk LBL LBL1 -> dk = ZK.zexit (ghost_of dk) d ->
    GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1 ->
    Permutation (GS.gz_blks g1) (GS.gz_blks g) ->
    GSP.gzfp (Lof dk LBL1) p g1 a -> GSP.gzfp (Lof d LBL) p g a.
  Proof.
    intros ra sp tp fc0 fc m m1 st st1 d dk LB LBL LBL1 lo B p X g g1 a WH PRE RP1 LKP DKE WH1 PERM Ha.
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & LRd & _) & _).
    pose proof RP1 as ((_ & _ & _ & RH1 & LR1 & _) & _).
    pose proof WH1 as (_ & REP1 & _ & _ & HIN1).
    assert (DBk : DState.d_blocks dk = DState.d_blocks d)
      by (clear - DKE; rewrite DKE; unfold ZK.zexit; destruct d; reflexivity).
    assert (LD1 : forall b k, Lof d LBL b = Some k -> Lof dk LBL1 b = Some k)
      by (intros b k Lb; exact (comp_lof_keep st1 LB LBL LBL1 m1 d dk b k LRd LR1 RH1 DBk LKP Lb)).
    pose proof HIN as (_ & HINb & _).
    assert (B1B : forall b, In b (GS.gz_blks g1) -> In b (GS.gz_blks g)) by (intros b Hb; exact (Permutation_in _ PERM Hb)).
    assert (LDb : forall b k, In b (GS.gz_blks g1) -> Lof dk LBL1 b = Some k -> Lof d LBL b = Some k).
    { intros b k Hb Lb. destruct (HINb b (B1B b Hb)) as (k' & Lk' & _).
      rewrite (LD1 b k' Lk') in Lb. injection Lb as <-. exact Lk'. }
    pose proof REP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BS & _).
    pose proof REP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BS1 & _).
    exact (comp_gzfp_sub st1 LB LBL1 m1 _ _ p g g1 a RH1 HIN1 BS BS1 B1B LD1 LDb Ha).
  Qed.

  

  Lemma comp_path_finN :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (lo B : Z) (ext : list Z),
      0 <= flush <= 5 ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B -> lo <= bv_unsigned sp - 96 - CD ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g <> 0 ->
      (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_FINISH) = false ->
      comp_gpat m LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ext -> comp_ext0 g ext ->
      comp_cin0 LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ->
      comp_fuel ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6
                 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext FLR WH PRE ROOM SZ DR0 FN1 NSb GPA EX0 NST FUEL
           MU1 WM1 MI1 ST1 FR1.
    set (g' := GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)).
     
    set (M1 := fun _ : ZH.gzhooks ZH.zgS =>
                 WM.gz_comp_tail (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
                   g' [] WM.ZW_FINISH).
    set (M2 := fun (rf : Z * GS.gzst * list Z) (_ : ZH.gzhooks ZH.zgS) =>
                 let '(r1, g1, _) := rf in
                 if r1 =? -1 then ZIface.sret (-1, GS.gz_set_avail_in (GS.gz_avail_in g) g1, ext)
                 else WM.gz_comp_tail (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0))
                        StrError.strerror_m (GS.gz_set_avail_in (GS.gz_avail_in g) g1) ext flush).
    replace (GW.gz_comp_z g ext flush d)
      with (ZH.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (M1 hk) (fun a => M2 a hk)) d).
    2: { unfold GW.gz_comp_z. symmetry. apply zliftS_ext_gs0.
         exact (comp_x_finN g ext flush (ZH.gs0 d) SZ DR0 FN1 NSb). }
     
    pose proof WH as (MD & REP & HV & (WK & NIc) & HIN).
    pose proof WK as (WC & WX).
    pose proof WC as (MDW & W1 & W2 & DRo & SKw & AG0 & RS & FNo & Z0 & ZN).
    assert (FV1 : GS.gz_finish g = 1) by (destruct FNo as [H|H]; [contradiction| exact H]).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof (SCP.sys_cells_wf _ _ _ _ SC) as SW.
    assert (WC' : WR.gz_wokwc g') by exact (conj (wokc_fa0 g WC SZ) WX).
     
    destruct (nest_run g' (ZH.gs0 d) WC' SZ eq_refl SW)
      as (r1 & G1 & e1 & gh1 & es & E1x & L1 & S1 & C1 & SW1 & P1 & CR1 & RR1 & WW1).
    assert (E1 : M1 (ZH.hooksS ZHooksD.G0) (ZH.gs0 d) = Prog.MRet ((r1, G1, e1), gh1)).
    { unfold M1. rewrite <- (comp_x_tail g' [] WM.ZW_FINISH (ZH.gs0 d) SZ DR0 eq_refl). exact E1x. }
     
    destruct (comp_rfcells m _ p g REP MDW) as (_ & C108).
    destruct (comp_fields m _ p g REP) as (_ & C64 & C144 & RG).
    rewrite FV1 in C108. rewrite DR0 in C64.
    pose proof (@ATOP_lo rc) as HAL. pose proof (@ATOP_hi rc) as HAH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    apply (cd_lower _ _ _ CD_GE) in LOD.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    assert (KP := comp_frame_keep m m1 (bv_unsigned sp) lo HATOP ltac:(clear - LOD; lia) MU1).
    assert (KPC : forall A cs, rw_cells DI.psegsS m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= ATOP ->
                    rw_cells DI.psegsS m1 A cs).
    { intros A cs C H0 H1. apply (GSP.rw_cells_agree DI.psegsS m m1 _ _ C WM1). intros a Ha. apply KP.
      clear - H0 H1 Ha. lia. }
    pose proof (KPC _ _ C64 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C64'.
    pose proof (KPC _ _ C108 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C108'.
    pose proof (KPC _ _ C144 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C144'.
    assert (AVR : 0 <= GS.gz_avail_in g < 2 ^ 31).
    { pose proof RG as RG0. unfold GS.gz_ranges in RG0.
      destruct RG0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AVu & _).
      unfold GS.gz_u32 in AVu.
      destruct (ZN SZ) as (SZW & _ & HP & _ & _).
      destruct HP as [(a & Ea)|[(A0 & _)|(q & Eq & Q0 & APq & QA)]].
      - destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [A0|A0]; [clear - A0; lia|].
        destruct (GPA a Ea ltac:(clear - AVu A0; lia)) as (_ & _ & _ & _ & A31 & _). clear - AVu A31; lia.
      - clear - A0; lia.
      - clear - Q0 APq QA W2; lia. }
     
    pose proof (KIT.gzk_inv_init DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  CD CT 96 m st d LB LBL ra sp tp fc lo B m1
                  ltac:(clear - CD_GE; lia) PRE) as INIT.
    assert (STF1 : stk DI.psegsS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m1 _ _ FR1) as SK1. cbn [cells_size csize] in SK1.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK1 by (clear; lia).
      exact (FR.stk_merge DI.psegsS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SK1
               ltac:(first [clear - LOD SPR; lia| lia])). }
    replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in MU1 by (clear; lia).
    specialize (INIT MU1 WM1 MI1 STF1).
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in MU1 by (clear; lia).
    set (X := GSP.gzfp (Lof d LBL) p g).
    assert (RP1 : cpost sp tp LB LBL X lo m st d m1 LBL fc B).
    { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False) X lo m st d m1 LBL fc B INIT). intros x []. }
    assert (XIN : forall a, X a -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN Ha)).
    assert (XSB : forall a, p <= a < p + 248 -> X a) by (intros a Ha; left; exact Ha).
     
    assert (USP : bv_unsigned (wz (bv_unsigned sp + -96)) = bv_unsigned sp + -96)
      by (rewrite unsigned_lit by (clear - SPR LOD HATOP HAL; lia); reflexivity).
    assert (GPn : comp_cin0 LB (bv_unsigned (wz (bv_unsigned sp + -96))) tp (GSP.gzfp (Lof d LBL) p g') g').
    { rewrite USP. exact (comp_cin0_fin m LB (bv_unsigned sp) (bv_unsigned sp + -96) tp X g ext GPA NST
                            ltac:(clear - AVR; lia) ltac:(clear; lia)). }
    set (av := GS.gz_avail_in g) in *.
    set (NF := fun m' : mem =>
                 FR.munch [(p + 108, p + 112); (p + 144, p + 148)] m1 m' /\ FR.wmono DI.psegsS m1 m' /\ mem_inv DI.psegsS m'
                 /\ rw_cells DI.psegsS m' (p + 108) [C4 (wz 0)] /\ rw_cells DI.psegsS m' (p + 144) [C4 (wz 0)]).
    set (Q1 := fun (res : (Z * GS.gzst * list Z) * DS) (st' : PState) (ms' : machine_state) =>
                 exists m' : mem, NF m' /\
                   comp_c_post5 (wz CW.COMP_ec) (wz (bv_unsigned sp + -96)) gp tp (wz p) (wz flush) r2 (wz av) r4 r5 r6
                     r7 r8 r9 s10 s11 LB LBL lo B p m' g' d res st' ms').
     
    assert (H1 : implM DI.psegsS (ZH.zliftS raw_malloc raw_free ZHooksD.G0 M1 d) st Q1
                   (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3
                            r4 r5 r6 r7 r8 r9 s10 s11 t3 t4 t5 t6)
                       F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS))).
    { set (Pf := fun ms : machine_state => exists m' : mem,
                   ms = MS (mkR (wz CW.COMP_ec) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) (wz p)
                              (wz 4) a2 a3 a4 a5 a6 a7 r2 (wz av) r4 r5 r6 r7 r8 r9 s10 s11 t3 t4 t5 t6)
                           F (wz AP.f_gz_comp) fc None m' (seg_rom DI.psegsS) /\ NF m').
      apply (implM_evt DI.psegsS _ _ _ Pf).
      - apply (CW.comp_dir0 _ p m1 F fc); [clear - PB; lia| clear - PB HAH; lia| exact C64'|].
        assert (KF : forall m' : mem, FR.munch [(p + 108, p + 112); (p + 144, p + 148)] m1 m' ->
                       FR.wmono DI.psegsS m1 m' -> mem_inv DI.psegsS m' -> rw_cells DI.psegsS m' (p + 108) [C4 (wz 0)] ->
                       rw_cells DI.psegsS m' (p + 144) [C4 (wz 0)] ->
                       evt DI.psegsS Pf (MS (mkR (wz CW.COMP_ec) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p)
                                                (wz flush) (wz p) (wz 4) a2 a3 a4 a5 a6 a7 r2 (wz av) r4 r5 r6 r7 r8 r9
                                                s10 s11 t3 t4 t5 t6)
                                           F (wz AP.f_gz_comp) fc None m' (seg_rom DI.psegsS))).
        { intros m' MU' WM' MI' D108 D144. apply evt_done. exists m'. split; [reflexivity|].
          exact (conj MU' (conj WM' (conj MI' (conj D108 D144)))). }
        destruct (Z.eq_dec flush 4) as [F4|F4].
        + assert (FW : wz flush = wz 4) by (rewrite F4; reflexivity).
          rewrite FW. rewrite FW in KF.
          apply (CW.comp_fin1B _ p 1 av m1 F fc);
            [clear - PB; lia| clear - PB HAH; lia| clear; lia| clear; lia| clear - AVR; lia| | exact C108'| exact C144'|
             exact MI1| exact KF].
          intros A0. rewrite A0, F4 in NSb. cbv in NSb. discriminate NSb.
        + apply (CW.comp_fin1A _ p 1 flush av m1 F fc);
            [clear - PB; lia| clear - PB HAH; lia| clear; lia| clear; lia| exact FLR| exact F4| clear - AVR; lia|
             exact C108'| exact C144'| exact MI1| exact KF].
      - intros ms' (m' & -> & NFm). pose proof NFm as (MU' & WM' & MI' & D108 & D144).
         
        assert (WH1 := comp_whandle_c_keep st m m1 d LB LBL p g HR WH WM1 KP).
        assert (AGf : forall a, GSP.gzfp (Lof d LBL) p g a -> ~ (p + 108 <= a < p + 112) -> ~ (p + 144 <= a < p + 148) ->
                        m' (wa a) = m1 (wa a)).
        { intros a Ha N1 N2. pose proof (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Ha) as Hb.
          exact (munch2_agree _ _ _ _ m1 m' MU' a ltac:(clear - Hb HAH; lia) N1 N2). }
        assert (WH' := comp_whandle_c_fa0 m1 m' d LBL p g WH1 SZ WM' AGf D108 D144).
         
        assert (SUB : FR.sub_fp [(p + 108, p + 112); (p + 144, p + 148)] [(p + 8, p + 172)]).
        { intros x Hx. cbn [FR.outside] in Hx |- *. destruct Hx as (Hx & _).
          split; [clear - Hx; lia| split; [clear - Hx; lia| exact I]]. }
        destruct (comp_hstore ra sp tp fc fc m st d LB LBL lo B X p
                    [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m1 m' d
                    PRE RP1 XIN XSB (proj1 PB) (proj2 PB) FR1 eq_refl ST1 (FR.munch_weaken _ _ m1 m' SUB MU') WM' MI')
          as (RP2 & FR2 & ST2).
         
        assert (CPn : cpre CD CT m' st d LB LBL (wz CW.COMP_ec) (wz (bv_unsigned sp + -96)) tp fc lo B).
        { pose proof (@KIT.gzk_pre_k rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                        rclientS GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0
                        GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 (CD + 96) CT CD CT 96
                        m st d LB LBL ra (wz CW.COMP_ec) sp tp fc lo B X st d m' LBL fc) as CP.
          specialize (CP ltac:(clear; lia) eq_refl ltac:(clear - CD_GE; lia) ltac:(clear; lia) ltac:(clear; lia)
                        (cpre_deeper m st d LB LBL ra sp tp fc lo B 96 PRE ltac:(clear; lia) ROOM) RP2 XIN eq_refl eq_refl
                        eq_refl ltac:(replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by (clear; lia); exact ST2)
                        ltac:(unfold CW.COMP_ec; rewrite unsigned_lit by lia; reflexivity)).
          replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in CP by (clear; lia). exact CP. }
         
        assert (EZ1 : ZH.zliftS raw_malloc raw_free ZHooksD.G0 M1 d = GW.gz_comp_z g' [] WM.ZW_FINISH d).
        { unfold GW.gz_comp_z. apply zliftS_ext_gs0. unfold M1. cbv beta. symmetry.
          exact (comp_x_tail g' [] WM.ZW_FINISH (ZH.gs0 d) SZ DR0 eq_refl). }
        rewrite EZ1.
        eapply implM_mono.
        + apply (comp_entry (wz CW.COMP_ec) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) (wz p) (wz 4)
                   a2 a3 a4 a5 a6 a7 r2 (wz av) r4 r5 r6 r7 r8 r9 s10 s11 t3 t4 t5 t6 F fc m' st d LB LBL p g'
                   WM.ZW_FINISH [] lo B);
            [rewrite unsigned_lit by (clear - PB HAH; lia); reflexivity|
             first [reflexivity| (unfold WM.ZW_FINISH; vm_compute; reflexivity)]|
             unfold WM.ZW_FINISH; clear; lia| exact WH'| exact CPn| exact SZ|].
          intros m2 j2 MU2 WM2 MI2 ST2' FR2'.
          apply (comp_body_f0 (wz CW.COMP_ec) (wz (bv_unsigned sp + -96)) gp tp (wz p) (wz flush) r2 (wz av) r4 r5 r6 r7
                   r8 r9 s10 s11 (wz CW.COMP_ec) t0 t1 t2 (wz (GS.gz_size g')) (wz WM.ZW_FINISH) a2 a3 a4 a5 a6 a7 r2
                   (wz av) r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m' m2 j2 st d LB LBL p g' WM.ZW_FINISH lo B []);
            [unfold WM.ZW_FINISH; clear; lia| exact WH'| exact CPn| exact SZ| exact DR0| reflexivity| | | exact GPn| |
             exact MU2| exact WM2| exact MI2| exact ST2'| exact FR2'].
          *  
            intros a _ AP0. exfalso. change (0 < 0) in AP0. clear - AP0; lia.
          * intros _. reflexivity.
          *  
            intros RSN'.
            assert (HAw' : forall a, GS.gz_next_in g' = GS.GpAt a -> 0 < GS.gz_avail_in g' ->
                             Forall (fun x => 0 <= x < 256) (@nil Z) /\ GS.gz_avail_in g' <= Z.of_nat (length (@nil Z))
                             /\ GS.gz_avail_in g' < 2^31).
            { intros a _ AP0. exfalso. change (0 < 0) in AP0. clear - AP0; lia. }
            pose proof (comp_winv_wokc2 g' [] WC' SZ DR0 ltac:(change (0 <= 0); clear; lia) HAw' (fun _ => eq_refl))
              as WV'.
            assert (LEN' : length (WM.in_src g' []) = Z.to_nat (GS.gz_avail_in g')).
            { pose proof WV' as (_ & _ & _ & _ & _ & _ & _ & _ & L). exact L. }
            exact (FUEL WM.ZW_FINISH g' [] ltac:(unfold WM.ZW_FINISH; clear; lia) WC' SZ DR0
                     ltac:(change (0 <= 0 < 2 ^ 32); clear; lia) RSN' LEN' (comp_winv_src_bytes g' [] WV')).
        + intros res st' ms'' HQ. exists m'. exact (conj NFm HQ). }
     
    pose proof CR1 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & Ep & Eh).
    assert (NX1 : GS.gz_next_in G1 = GS.gz_next_in g) by exact (Nx eq_refl).
    set (G1r := GS.gz_set_avail_in av G1).
    assert (U32 : GS.gz_u32 av).
    { pose proof RG as RG0. unfold GS.gz_ranges in RG0.
      destruct RG0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AVu & _). exact AVu. }
    

    assert (COMMON : forall (d1 : DS) (sx : PState) (ms1 : machine_state), Q1 ((r1, G1, e1), d1) sx ms1 ->
      exists (y0 y1 y2 c1 c2 c3 c4 c5 c6 c7 y3 y4 y5 y6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m'' : mem)
             (LBL' : list block),
        ms1 = MS (mkR (wz CW.COMP_ec) (wz (bv_unsigned sp + -96)) gp tp y0 y1 y2 (wz p) (wz flush) (wz r1) c1 c2 c3 c4
                      c5 c6 c7 r2 (wz av) r4 r5 r6 r7 r8 r9 s10 s11 y3 y4 y5 y6)
                 F' (wz CW.COMP_ec) fc' None m'' (seg_rom DI.psegsS)
        /\ mem_inv DI.psegsS m'' /\ rw_cells DI.psegsS m'' (p + 144) [C4 (wz (GS.gz_avail_in G1))]
        /\ GC.gz_bkeep d d1 LBL (GSP.gzfp (Lof d LBL) p g) /\ GC.gz_lkeep bmapS d d1 LBL LBL'
        /\ GW.gz_bufkeep (Lof d LBL) (Lof d1 LBL') g G1r
        /\ forall m3 : mem, FR.munch [(p + 144, p + 148)] m'' m3 -> FR.wmono DI.psegsS m'' m3 -> mem_inv DI.psegsS m3 ->
             rw_cells DI.psegsS m3 (p + 144) [C4 (wz av)] ->
             cpost sp tp LB LBL X lo m sx d1 m3 LBL' fc' B
             /\ rw_cells DI.psegsS m3 (bv_unsigned sp + -96)
                  [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
             /\ stk DI.psegsS m3 lo (bv_unsigned sp + -96)
             /\ comp_ibk (Lof d LBL) g m m3
             /\ GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m3 d1 LBL' p G1r
             /\ (GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
                 GW.gz_whandle DI.psegsS bmapS gz_defrep gz_infrep m3 d1 LBL' p G1r)).
    { intros d1 sx ms1 (m' & NFm & HQ). pose proof NFm as (MU' & WM' & MI' & D108 & D144).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_c_post5, GW.gz_w_post in HQ.
      destruct HQ as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m'' & LBL' & EMS & CP
                      & BK & LK & HP).
      destruct HP as (WH2 & BUFK & WSTR & _ & _ & IBK2).
      pose proof WH2 as (MD2 & REP2 & HV2 & (WK2 & NIc2) & HIN2).
      destruct (comp_fields m'' _ p G1 REP2) as (_ & _ & C144b & _).
      pose proof CP as ((MI2 & STK2 & _ & RH2 & _) & _).
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m'', LBL'.
      split; [rewrite EMS, (ret_pc_even CW.COMP_ec) by (unfold CW.COMP_ec; first [lia| reflexivity]); reflexivity|].
      split; [exact MI2|]. split; [exact C144b|]. split; [exact BK|]. split; [exact LK|]. split; [exact BUFK|].
      intros m3 MU3 WM3 MI3 C3.
       
      assert (SUB : FR.sub_fp [(p + 108, p + 112); (p + 144, p + 148)] [(p + 8, p + 172)]).
      { intros x Hx. cbn [FR.outside] in Hx |- *. destruct Hx as (Hx & _).
        split; [clear - Hx; lia| split; [clear - Hx; lia| exact I]]. }
      destruct (comp_hstore ra sp tp fc fc m st d LB LBL lo B X p
                  [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m1 m' d
                  PRE RP1 XIN XSB (proj1 PB) (proj2 PB) FR1 eq_refl ST1 (FR.munch_weaken _ _ m1 m' SUB MU') WM' MI')
        as (RP2 & FR2 & ST2).
       
      assert (HXF : forall a, bv_unsigned sp + -96 <= a <
                      bv_unsigned sp + -96 + Z.of_nat (cells_size [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3;
                                                                    C8 s2; C8 s1; C8 s0; C8 ra]) ->
                      ~ GSP.gzfp (Lof d LBL) p g' a /\ ~ GC.gz_xsys SYS_B sched_fp tp a).
      { intros a Ha. change (Z.of_nat (cells_size [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1;
                                                    C8 s0; C8 ra])) with 96 in Ha.
        split.
        - intros Hf. pose proof (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Hf) as Hb.
          clear - Hb Ha LOD HATOP; lia.
        - exact (KIT.gzk_frame_not_xsys DI.psegsS SYS_B RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                   GZ_SCHED_BELOW CD CT 96 m st d LB LBL ra sp tp fc lo B ltac:(clear - CD_GE; lia) PRE a
                   ltac:(clear - Ha; lia)). }
      assert (FR3 : rw_cells DI.psegsS m'' (bv_unsigned sp + -96)
                      [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
        by exact (KIT.gzk_keep_frame DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
                    GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE LB LBL (wz (bv_unsigned sp + -96)) tp (GSP.gzfp (Lof d LBL) p g') lo m'
                    sx d1 m'' LBL' fc' B (bv_unsigned sp + -96) _ CP USP HXF FR2).
      assert (STK3 : stk DI.psegsS m'' (bv_unsigned sp - 96) (bv_unsigned sp)).
      { pose proof (FR.stk_of_rw_cells DI.psegsS m'' _ _ FR3) as SK. cbn [cells_size csize] in SK.
        replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by (clear; lia).
        replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by (clear; lia). exact SK. }
      rewrite USP in STK2.
       
      assert (CPw : cpost (wz (bv_unsigned sp - 96)) tp LB LBL (GSP.gzfp (Lof d LBL) p g') lo m' sx d1 m'' LBL' fc' B).
      { replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by (clear; lia). exact CP. }
      pose proof (@KIT.gzk_inv_extend rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                    rclientS GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                    GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT
                    CD CT 96 m st d LB LBL ra sp tp fc lo B X (GSP.gzfp (Lof d LBL) p g')
                    st d m' LBL fc sx d1 m'' LBL' fc' ltac:(clear - CD_GE; lia) PRE RP2 XIN
                    (KIT.gzk_tls_ok RHEAP RATPS GZ_RHEAP_TLS0 st (LB ++ LBL) m tp X HR HTP XIN) eq_refl eq_refl eq_refl CPw
                    STK3) as RP3.
      assert (RP4 : cpost sp tp LB LBL X lo m sx d1 m'' LBL' fc' B).
      { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
                 sp tp LB LBL (fun a => X a \/ GSP.gzfp (Lof d LBL) p g' a) X lo m sx d1 m'' LBL' fc' B RP3).
        intros x [H|H]; exact H. }
       
      assert (XIN1 : forall a, p <= a < p + 248 -> GC.gz_in_blks (LB ++ LBL') a).
      { intros a Ha.
        pose proof REP2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (k & Lk & Ak & Sk) & _).
        pose proof HIN2 as (_ & HINB & _). destruct (HINB (GS.gz_self G1) (or_introl eq_refl)) as (k' & Lk' & Ik').
        rewrite Lk in Lk'. injection Lk' as <-. exists k. split; [apply in_or_app; right; exact Ik'|].
        clear - Ha Ak Sk. lia. }
      assert (SUB2 : FR.sub_fp [(p + 144, p + 148)] [(p + 8, p + 172)]).
      { intros x Hx. cbn [FR.outside] in Hx |- *. destruct Hx as (Hx & _). split; [clear - Hx; lia| exact I]. }
      destruct (comp_hstore2 ra sp tp fc fc' m st d LB LBL LBL' lo B X p
                  [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m'' m3 d1 sx
                  PRE RP4 XIN XSB XIN1 (proj1 PB) (proj2 PB) FR3 eq_refl STK2 (FR.munch_weaken _ _ m'' m3 SUB2 MU3) WM3 MI3)
        as (RP5 & FR5 & ST5).
       
      assert (IBK : comp_ibk (Lof d LBL) g m m3).
      { apply (comp_ibk_trans _ g m m'' m3).
        - apply (comp_ibk_trans _ g m m' m'').
          + apply (comp_ibk_trans _ g m m1 m').
            * exact (comp_ibk_state st m m m1 _ LB LBL p g HR HIN REP (fun a Ha _ => KP a Ha)).
            * apply (comp_ibk_state st m m1 m' _ LB LBL p g HR HIN REP).
              intros a Ha Hp. apply (munch2_agree _ _ _ _ m1 m' MU' a); [clear - Ha HAH; lia| |]; clear - Hp; lia.
          + exact IBK2.
        - apply (comp_ibk_state st m m'' m3 _ LB LBL p g HR HIN REP).
          intros a Ha Hp. apply (munch1_agree _ _ m'' m3 MU3 a); [clear - Ha HAH; lia| clear - Hp; lia]. }
       
      assert (AG3 : forall a, GSP.gzfp (Lof d1 LBL') p G1 a -> ~ (p + 144 <= a < p + 148) -> m3 (wa a) = m'' (wa a)).
      { intros a Ha Hn. pose proof (comp_gzfp_below_r sx m'' _ LB LBL' p G1 a RH2 REP2 HIN2 Ha) as Hb.
        exact (munch1_agree _ _ m'' m3 MU3 a ltac:(clear - Hb HAH; lia) Hn). }
      assert (BOKF : forall b s k, GS.gz_in G1 = Some (b, s) -> Lof d1 LBL' b = Some k ->
                       GSP.buf_ok DI.psegsS m3 (Lof d1 LBL') (GS.gz_in G1) (blk_addr k) (fst (GS.gz_in_live g))
                         (snd (GS.gz_in_live g))).
      { intros b s k EinG1 Lk'.
        assert (EinG : GS.gz_in g = Some (b, s)).
        { change (GS.gz_in g') with (GS.gz_in g) in Ei. rewrite <- Ei. exact EinG1. }
        destruct (proj1 BUFK b s EinG) as (s1' & _ & LL).
        assert (Lk : Lof d LBL b = Some k) by (rewrite <- LL; exact Lk').
         
        pose proof REP as (par & mar & ia & oar & nxr & str & jkr & hwr & efr & rsr & fnr & nir & nor & aor & pd1r & pd2r
                           & zr1r & zr2r & BSr & CLr & LP1r & LP2r & LZ1r & LZ2r & RGr & RSr & BFr & MDr & APTr).
        assert (BUFS : GSP.gz_bufs g = true).
        { destruct (GSP.gz_bufs g) eqn:EB; [reflexivity|]. destruct (BFr eq_refl) as (EI & _). rewrite EinG in EI.
          discriminate EI. }
        destruct RSr as (_ & _ & _ & Hbuf & _). destruct (Hbuf BUFS) as (BI & _). rewrite EinG in BI.
        assert (IA : ia = blk_addr k).
        { destruct BI as ((k0 & Lk0 & Ak0 & _) & _). rewrite Lk in Lk0. injection Lk0 as <-. symmetry. exact Ak0. }
        subst ia.
        pose proof BI as ((k0 & Lk0 & _ & Sk0) & _). rewrite Lk in Lk0. injection Lk0 as <-.
        pose proof (APTr b k (GSP.in_owned_in g b s EinG) Lk) as APk.
         
        pose proof REP2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & pd1 & pd2 & zz1
                            & zz2 & BS2 & CL2 & _ & _ & _ & _ & _ & RS2 & BF2 & _ & _).
        assert (BUFS2 : GSP.gz_bufs G1 = true).
        { destruct (GSP.gz_bufs G1) eqn:EB; [reflexivity|]. destruct (BF2 eq_refl) as (EI & _). rewrite EinG1 in EI.
          discriminate EI. }
        destruct RS2 as (_ & _ & _ & Hbuf2 & _). destruct (Hbuf2 BUFS2) as (BI2 & _). rewrite EinG1 in BI2.
        destruct BI2 as ((k2 & Lk2 & Ak2 & _) & RL2 & RH2' & (j1 & j2 & CL3)).
        rewrite Lk' in Lk2. injection Lk2 as <-. subst ia2.
        pose proof (FR.stk_of_rw_cells DI.psegsS m'' _ _ CL3) as SK2. cbn [cells_size csize] in SK2.
        assert (SK3 : stk DI.psegsS m'' (blk_addr k) (blk_addr k + Z.of_nat (length s))).
        { replace (blk_addr k + Z.of_nat (length s)) with
            (blk_addr k + Z.of_nat (Z.to_nat (fst (GS.gz_in_live G1)) + (Z.to_nat (snd (GS.gz_in_live G1) - fst (GS.gz_in_live G1))
                                      + (length s - Z.to_nat (snd (GS.gz_in_live G1)) + 0))))
            by (clear - RL2 RH2'; lia).
          exact SK2. }
        assert (SK4 : stk DI.psegsS m3 (blk_addr k) (blk_addr k + Z.of_nat (length s))).
        { apply (FR.stk_transport_disjoint DI.psegsS _ m'' m3 _ _ SK3 MU3 WM3). cbn. clear - APk Sk0; lia. }
        rewrite EinG1.
        apply (buf_ok_carry m m3 (Lof d LBL) (Lof d1 LBL') b s k _ _ BI Lk Lk').
        - intros a Ha. exact (IBK b s k a EinG Lk ltac:(clear - Ha Sk0; lia)).
        - exact SK4. }
      split; [exact RP5|]. split; [exact FR5|]. split; [exact ST5|]. split; [exact IBK|].
      split; [exact (comp_whandle_c_restore m'' m3 d1 LBL' p G1 g WH2 WC SZ Ez Ew NX1 U32 WM3 AG3 C3 BOKF)|].
       
      intros WHs.
      assert (WHs1 := comp_whandle_keep st m m1 d LB LBL p g HR WHs WM1 KP).
      assert (AGf : forall a, GSP.gzfp (Lof d LBL) p g a -> ~ (p + 108 <= a < p + 112) -> ~ (p + 144 <= a < p + 148) ->
                      m' (wa a) = m1 (wa a)).
      { intros a Ha N1 N2. pose proof (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Ha) as Hb.
        exact (munch2_agree _ _ _ _ m1 m' MU' a ltac:(clear - Hb HAH; lia) N1 N2). }
      pose proof (WSTR (comp_whandle_fa0 m1 m' d LBL p g WHs1 SZ WM' AGf D108 D144)) as WHs2.
      pose proof WHs as (_ & _ & _ & ((WOK & _) & _) & _).
      exact (comp_whandle_restore m'' m3 d1 LBL' p G1 g WHs2 WOK SZ Ez Ew NX1 U32 WM3 AG3 C3 BOKF). }
    destruct (Z.eq_dec r1 (-1)) as [RE|RN].
    {  
      subst r1.
      assert (EG : gh1 = ZH.mkGS (ZH.gs_tick gh1) (DState.d_sched32 d) (DState.d_cfg d) (ZH.gs_sys gh1) (ZH.gs_errno gh1)
                           (ZH.gs_log gh1)).
      { destruct gh1. cbn in S1, C1 |- *. rewrite S1, C1. reflexivity. }
      rewrite EG in E1.
      apply (ZK.zliftS_seq raw_malloc raw_free DI.psegsS _ _ ZHooksD.G0 M1 M2 d (-1, G1, e1) _ _ _ _ (-1, G1r, ext)
               (ZH.gs_tick gh1) (ZH.gs_sys gh1) (ZH.gs_errno gh1) [] st Q1 _ _ E1 (fun l => eq_refl) H1).
      intros d1 sx ms1 HQ1.
      destruct (COMMON d1 sx ms1 HQ1) as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                                          & m'' & LBL' & -> & MI2 & C144b & BK & LK & BUFK & AFT).
      replace (M2 (-1, G1, e1)) with (fun _ : ZH.gzhooks ZH.zgS => ZIface.sret (St := ZH.zgS) (-1, G1r, ext))
        by reflexivity.
      apply (proj2 (ZK.zliftS_ret raw_malloc raw_free DI.psegsS _ ZHooksD.G0 (-1, G1r, ext) d1 sx _ _)).
      apply implMD_ret.
       
      apply (CW.comp_nestF _ p av (wz (GS.gz_avail_in G1)) m'' F' fc');
        [clear - PB; lia| clear - PB HAH; lia| clear - AVR; lia| exact C144b| exact MI2|].
      intros m3 MU3 WM3 MI3 C3.
      destruct (AFT m3 MU3 WM3 MI3 C3) as (RP5 & FR5 & ST5 & IBK & WH3 & WS3).
      eapply (CW.comp_epi _ (bv_unsigned sp) lo j); [exact MI3| exact ST5| clear - LOD; lia| exact FR5|].
      intros STF. rewrite wz_unsigned. apply evt_done.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_c_post5, GW.gz_w_post.
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m3, LBL'.
      split; [reflexivity|].
      split; [exact RP5|]. split; [exact BK|]. split; [exact LK|].
      split; [exact WH3|]. split; [exact BUFK|]. split; [exact WS3|].
      split; [change (av <= av); clear; lia|].
      split; [intros q E _; exists q; change (GS.gz_next_in G1 = GS.GpBuf q); rewrite NX1; exact E|].
      exact IBK. }
     
    destruct (nest_ok g' d r1 G1 e1 gh1 SZ DR0 eq_refl E1 RN) as (R0 & L0 & T0 & S0 & C0 & FG1).
    subst r1.
    assert (PERM1 : Permutation (GS.gz_blks G1) (GS.gz_blks g)).
    { destruct RR1 as [(_ & K)|R1]; [| exfalso; clear - R1; lia]. rewrite K in P1. exact P1. }
    apply (zliftS_seq0 raw_malloc raw_free DI.psegsS _ _ ZHooksD.G0 M1 M2 d (0, G1, e1) gh1 st Q1 _ _ E1 S0 C0 L0 H1).
    intros ms1 HQ1.
    set (dk := ZK.zexit gh1 d) in *.
    destruct (COMMON dk st ms1 HQ1) as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc'
                                        & m'' & LBL' & -> & MI2 & C144b & BK & LK & BUFK & AFT).
    assert (SZ1 : GS.gz_size G1r <> 0) by (change (GS.gz_size G1 <> 0); rewrite Ez; exact SZ).
    assert (DR1 : GS.gz_direct G1r = 0) by (change (GS.gz_direct G1 = 0); rewrite Ed; exact DR0).
    replace (M2 (0, G1, e1))
      with (fun _ : ZH.gzhooks ZH.zgS => WM.gz_comp_tail (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0))
                                          StrError.strerror_m G1r ext flush) by reflexivity.
    replace (ZH.zliftS raw_malloc raw_free ZHooksD.G0
               (fun _ : ZH.gzhooks ZH.zgS => WM.gz_comp_tail (ZH.hooksS ZHooksD.G0)
                  (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m G1r ext flush) dk)
      with (GW.gz_comp_z G1r ext flush dk).
    2: { unfold GW.gz_comp_z. apply zliftS_ext_gs0. exact (comp_x_tail G1r ext flush (ZH.gs0 dk) SZ1 DR1 FG1). }
     
    set (P3 := fun ms : machine_state => exists m3 : mem,
                 ms = MS (mkR (wz CW.COMP_ec) (wz (bv_unsigned sp + -96)) gp tp u0 u1 u2 (wz p) (wz flush) (wz 0) b1 b2
                            b3 b4 b5 b6 b7 (wz (-1)) (wz av) r4 r5 r6 r7 r8 r9 s10 s11 u3 u4 u5 u6)
                         F' (wz CW.COMP_f8) fc' None m3 (seg_rom DI.psegsS)
                 /\ FR.munch [(p + 144, p + 148)] m'' m3 /\ FR.wmono DI.psegsS m'' m3 /\ mem_inv DI.psegsS m3
                 /\ rw_cells DI.psegsS m3 (p + 144) [C4 (wz av)]).
    apply (implM_evt DI.psegsS _ _ _ P3).
    { apply (CW.comp_nestK _ p av (wz (GS.gz_avail_in G1)) m'' F' fc');
        [clear - PB; lia| clear - PB HAH; lia| clear - AVR; lia| exact C144b| exact MI2|].
      intros m3 MU3 WM3 MI3 C3. apply evt_done. exists m3. split; [reflexivity|].
      exact (conj MU3 (conj WM3 (conj MI3 C3))). }
    intros ms3 (m3 & -> & MU3 & WM3 & MI3 & C3).
    destruct (AFT m3 MU3 WM3 MI3 C3) as (RP5 & FR5 & ST5 & IBK & WH3 & WS3).
     
    assert (XS : forall x, GSP.gzfp (Lof dk LBL') p G1r x -> X x)
      by (intros x Hx; exact (comp_xsub ra sp tp fc fc' m m3 st st d dk LB LBL LBL' lo B p X g G1r x WH PRE RP5 LK
                                (zexit_ghost gh1 d) WH3 PERM1 Hx)).
    apply (comp_tail2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             (wz CW.COMP_ec) u0 u1 u2 (wz 0) b1 b2 b3 b4 b5 b6 b7 (wz (-1)) (wz av) r4 r5 r6 r7 r8 r9 u3 u4 u5 u6
             F' fc fc' m m3 j st d dk LB LBL LBL' p g G1r flush lo B ext);
      [exact FLR| exact WH| exact PRE| exact RP5| exact IBK| exact BK| exact LK| reflexivity| reflexivity| exact T0|
       exact (zexit_ghost gh1 d)| exact FR5| exact ST5| exact MI3| exact WH3| exact PERM1| exact Ei| | | exact WS3|
       change (av <= av); clear; lia| exact SZ1| exact DR1| exact FG1| | | | exact FUEL].
    - intros b0 s0' E. destruct (proj2 BUFK b0 s0' E) as (s1' & E1' & _). exists s1'. exact E1'.
    - intros q0 E. exists q0. change (GS.gz_next_in G1 = GS.GpBuf q0). rewrite NX1. exact E.
    -  
      intros a E HAV. change (GS.gz_next_in G1 = GS.GpAt a) in E. rewrite NX1 in E.
      change (GS.gz_avail_in G1r) with av in HAV |- *.
      destruct (GPA a E HAV) as (A0 & BY & BE & AL & A31 & A63 & CL).
      change (GS.gz_avail_in g) with av in BY, AL, A31, A63, CL.
      split; [exact A0|].
      split.
      { apply (comp_bytes_keep sp tp LB LBL X lo m st dk m3 LBL' fc' B a av _ RP5).
        - intros x Hx. destruct (CL x Hx) as (H1x & H2x & _). exact (conj H1x H2x).
        - intros x Hx. exact (proj2 (proj2 (CL x Hx))).
        - exact A0.
        - clear - A63; lia.
        - rewrite length_map. unfold WM.zfirst. rewrite length_firstn. clear - AVR; lia.
        - exact BY. }
      split; [exact BE|]. split; [exact AL|]. split; [exact A31|]. split; [exact A63|].
      intros x Hx. destruct (CL x Hx) as (H1x & H2x & H3x). split; [exact H1x|]. split; [exact H2x|].
      intros Hf. exact (H3x (XS x Hf)).
    - intros H. apply EX0. destruct H as [H|H]; [left| right; exact H].
      intros a E. apply (H a). change (GS.gz_next_in G1 = GS.GpAt a). rewrite NX1. exact E.
    - apply (comp_cin0_weaken LB (bv_unsigned sp) tp _ X G1r XS).
      intros a E A0. change (GS.gz_next_in G1 = GS.GpAt a) in E. rewrite NX1 in E. exact (NST a E A0).
  Qed.

  

  Lemma comp_path_dirA0_c :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z),
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g <> 0 -> GS.gz_avail_in g = 0 ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6
                 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B WH PRE SZ DR AV MU1 WM1 MI1 ST1 FR1.
    unfold GW.gz_comp_z.
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free DI.psegsS _ ZHooksD.G0 _ d (0, g, ext) (ZH.gs0 d)).
    { unfold WM.gz_comp_x.
      destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
      cbn -[WM.wr_direct WM.gz_comp_tail].
      destruct (Z.eqb_spec (GS.gz_direct g) 0) as [E|_]; [contradiction|].
      cbn -[WM.gz_comp_tail]. rewrite AV. reflexivity. }
    { reflexivity. }
    rewrite (ZK.zexit_gs0 d).
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    destruct (comp_fields m _ p g REP) as (C40 & C64 & C144 & RG).
    destruct WK as ((MDW & W2 & W8 & DIR & SK & AG & RS & FN & S0 & SN) & WX).
    destruct (SN SZ) as (SZW & _).
    assert (DR1 : GS.gz_direct g = 1) by lia.
    rewrite AV in C144. rewrite DR1 in C64.
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & _).
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    apply (cd_lower _ _ _ CD_GE) in LOD.
    assert (KP := comp_frame_keep m m1 (bv_unsigned sp) lo HATOP ltac:(lia) MU1).
    assert (C64' : rw_cells DI.psegsS m1 (p + 64) [C4 (wz 1)]).
    { apply (GSP.rw_cells_agree DI.psegsS m m1 _ _ C64 WM1). intros a Ha. apply KP. cbn [cells_size csize] in Ha. lia. }
    assert (C144' : rw_cells DI.psegsS m1 (p + 144) [C4 (wz 0)]).
    { apply (GSP.rw_cells_agree DI.psegsS m m1 _ _ C144 WM1). intros a Ha. apply KP. cbn [cells_size csize] in Ha. lia. }
    apply (CW.comp_dirA0 _ p 1); [lia| lia| lia| lia| exact C64'| exact C144'|].
    eapply (CW.comp_epi _ (bv_unsigned sp) lo j); [exact MI1| exact ST1| lia| exact FR1|].
    intros STF. rewrite wz_unsigned.
    apply evt_done.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_c_post5, GW.gz_w_post.
    do 14 eexists. exists F, fc, m1, LBL.
    split; [reflexivity|].
    split.
    { apply (KIT.gzk_cpost_weaken DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False)); [| intros x []].
      replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in MU1 by lia.
      exact (KIT.gzk_inv_init DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               CD CT 96 m st d LB LBL ra sp tp fc lo B m1
               ltac:(pose proof CD_GE; lia) PRE MU1 WM1 MI1 STF). }
    split; [intros x e H; left; exact H|].
    split; [intros x e k H1 H2 H3; exact (BMAP_IN _ _ _ _ H3)|].
    split; [exact (comp_whandle_c_keep st m m1 d LB LBL p g HR WH WM1 KP)|].
    split.
    { split; intros b s E; exists s; (split; [exact E| reflexivity]). }
    split; [intros WHs; exact (comp_whandle_keep st m m1 d LB LBL p g HR WHs WM1 KP)|].
    split; [clear; lia|].
    split; [intros q2 E _; exists q2; exact E|].
    exact (comp_ibk_state st m m m1 _ LB LBL p g HR HIN REP (fun a Ha _ => KP a Ha)).
  Qed.

   
  Definition comp_inb_c (m : mem) (d : DS) (LB LBL : list block) (sp tp : word) (p : Z) (g : GS.gzst) (ext : list Z)
      : Prop :=
    forall a, GS.gz_next_in g = GS.GpAt a -> 0 < GS.gz_avail_in g ->
      0 < a /\ bytes_at DI.psegsS m a (GSP.zbytes ext) /\ WM.byte_list ext
      /\ GS.gz_avail_in g <= Z.of_nat (length ext) /\ GS.gz_avail_in g < 2^31 /\ a + GS.gz_avail_in g < 2^63
      /\ GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (Z.of_nat (length ext))
      /\ (forall x, a <= x < a + Z.of_nat (length ext) -> ~ GSP.gzfp (Lof d LBL) p g x).
   
  Lemma comp_gpat_of_inb : forall m d LB LBL sp tp p g ext, comp_inb_c m d LB LBL sp tp p g ext ->
    comp_gpat m LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g ext.
  Proof.
    intros m d LB LBL sp tp p g ext H a NQ AP0.
    destruct (H a NQ AP0) as (A0 & BY & BL & AL & A31 & A63 & SK & NX).
    split; [exact A0|].
    split; [unfold WM.zfirst; rewrite <- firstn_map_comm; apply bytes_at_firstn; exact BY|].
    split; [exact BL|]. split; [exact AL|]. split; [exact A31|]. split; [exact A63|].
    intros x Hx. destruct (SK x ltac:(lia)) as (H1 & H2). split; [exact H1|]. split; [exact H2|].
    exact (NX x ltac:(lia)).
  Qed.

   
  Definition comp_dirat_stmt (ok : bool) : Prop :=
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (ext : list Z) (lo B a : Z) (gf : GS.gzst) (ef : list Z) (gh' : ZH.zgS),
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g <> 0 -> GS.gz_avail_in g <> 0 -> GS.gz_next_in g = GS.GpAt a ->
      0 < a -> bytes_at DI.psegsS m a (GSP.zbytes ext) -> WM.byte_list ext ->
      GS.gz_avail_in g <= Z.of_nat (length ext) -> GS.gz_avail_in g < 2^31 -> a + GS.gz_avail_in g < 2^63 ->
      GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (Z.of_nat (length ext)) ->
      (forall x, a <= x < a + Z.of_nat (length ext) -> ~ GSP.gzfp (Lof d LBL) p g x) ->
      WM.wr_direct (ZH.hooksS ZHooksD.G0) (S (Z.to_nat (GS.gz_avail_in g))) g ext (ghost_of d)
        = Prog.MRet ((ok, gf, ef), gh') ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6
                 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).

  

  Lemma comp_body_disp :
    comp_dirat_stmt true -> comp_dirat_stmt false -> comp_fuel ->
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z),
      0 <= flush <= 5 ->
      GW.gz_whandle_c DI.psegsS bmapS gz_defrep gz_infrep m d LBL p g -> GS.gz_size g <> 0 ->
      comp_inb_c m d LB LBL sp tp p g ext ->
      (forall a, GS.gz_next_in g = GS.GpAt a -> GS.gz_avail_in g = 0 -> a = 0) ->
      ((forall a, GS.gz_next_in g <> GS.GpAt a) \/ GS.gz_avail_in g = 0 -> ext = []) ->
      cpre CD CT m st d LB LBL ra sp tp fc lo B -> lo <= bv_unsigned sp - 96 - CD ->
      FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 -> FR.wmono DI.psegsS m m1 -> mem_inv DI.psegsS m1 ->
      stk DI.psegsS m1 lo (bv_unsigned sp + -96) ->
      rw_cells DI.psegsS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      implM DI.psegsS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR rx (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6
                 r7 r8 r9 s10 s11 t3 t4 t5 t6)
            F (wz CW.COMP_50) fc None m1 (seg_rom DI.psegsS)).
  Proof.
    intros DOK DERR FUEL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
           r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B
           FLR WH SZ INB NS EX0 PRE ROOM MU1 WM1 MI1 ST1 FR1.
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    destruct (comp_fields m _ p g REP) as (_ & _ & _ & RG).
    assert (AV32 : 0 <= GS.gz_avail_in g < 2 ^ 32) by (unfold GS.gz_ranges, GS.gz_u32, GS.gz_s32, GS.gz_s64 in RG; lia).
    pose proof (comp_gpat_of_inb m d LB LBL sp tp p g ext INB) as GPA.
    pose proof (comp_nostale_cin0 LB (bv_unsigned sp) tp (GSP.gzfp (Lof d LBL) p g) g NS) as NST.
    assert (HAw : forall a, GS.gz_next_in g = GS.GpAt a -> 0 < GS.gz_avail_in g ->
                    Forall (fun x => 0 <= x < 256) ext /\ GS.gz_avail_in g <= Z.of_nat (length ext)
                    /\ GS.gz_avail_in g < 2^31).
    { intros a NQ AP0. destruct (GPA a NQ AP0) as (_ & _ & BE & AL & A31 & _). split; [exact BE|]. split; [exact AL| exact A31]. }
    destruct (Z.eq_dec (GS.gz_direct g) 0) as [DR0|DRN].
    -  
      pose proof (comp_winv_wokc2 g ext WK SZ DR0 ltac:(clear - AV32; lia) HAw EX0) as WV.
      assert (LEN : length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g)).
      { pose proof WV as (_ & _ & _ & _ & _ & _ & _ & _ & L). exact L. }
      pose proof (comp_winv_src_bytes g ext WV) as BYT.
      destruct (Z.eq_dec (GS.gz_finish g) 0) as [FN0|FN1].
      + exact (comp_body_f0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext
                 FLR WH PRE SZ DR0 FN0 GPA EX0 NST (fun RSN => FUEL flush g ext FLR WK SZ DR0 AV32 RSN LEN BYT)
                 MU1 WM1 MI1 ST1 FR1).
      + destruct ((GS.gz_avail_in g =? 0) && (flush =? WM.ZW_FINISH)) eqn:NSb.
        *  
          apply andb_true_iff in NSb. destruct NSb as (AV0 & FLb). apply Z.eqb_eq in AV0. apply Z.eqb_eq in FLb.
          subst flush.
          pose proof (comp_winv_wokc2 (GS.gz_set_finish 0 g) ext (wokwc_finish0 g WK) SZ DR0
                        ltac:(change (0 <= GS.gz_avail_in g); clear - AV32; lia) HAw EX0) as WV1.
          assert (LEN1 : length (WM.in_src (GS.gz_set_finish 0 g) ext) = Z.to_nat (GS.gz_avail_in (GS.gz_set_finish 0 g))).
          { pose proof WV1 as (_ & _ & _ & _ & _ & _ & _ & _ & L). exact L. }
          assert (RS01 : negb (GS.gz_reset (GS.gz_set_finish 0 g) =? 0) && (GS.gz_avail_in (GS.gz_set_finish 0 g) =? 0)
                           && (WM.ZW_FINISH =? WM.ZW_NO_FLUSH) = false)
            by (destruct (negb (GS.gz_reset (GS.gz_set_finish 0 g) =? 0) && (GS.gz_avail_in (GS.gz_set_finish 0 g) =? 0));
                reflexivity).
          exact (comp_path_fin1S ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                   r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g lo B ext
                   WH PRE SZ DR0 FN1 AV0 GPA EX0 NST
                   (FUEL WM.ZW_FINISH (GS.gz_set_finish 0 g) ext ltac:(unfold WM.ZW_FINISH; clear; lia) (wokwc_finish0 g WK)
                      SZ DR0 AV32 RS01 LEN1 (comp_winv_src_bytes _ ext WV1))
                   MU1 WM1 MI1 ST1 FR1).
        *  
          exact (comp_path_finN ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                   r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush lo B ext
                   FLR WH PRE ROOM SZ DR0 FN1 NSb GPA EX0 NST FUEL MU1 WM1 MI1 ST1 FR1).
    -  
      destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [AV0|AVN].
      + exact (comp_path_dirA0_c ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                 r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B
                 WH PRE SZ DRN AV0 MU1 WM1 MI1 ST1 FR1).
      + destruct (wr_direct_mret (S (Z.to_nat (GS.gz_avail_in g))) g ext (ghost_of d)) as (ok & gf & ef & gh' & WD & _).
        destruct (GS.gz_next_in g) as [q|a] eqn:NQ.
        * destruct ok.
          -- exact (comp_path_dirOK_c ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                      r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B q gf ef gh'
                      WH PRE SZ DRN AVN NQ WD MU1 WM1 MI1 ST1 FR1).
          -- exact (comp_path_dirErr ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                      r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B q gf ef gh'
                      WH PRE SZ DRN AVN NQ WD MU1 WM1 MI1 ST1 FR1).
        * destruct (INB a NQ ltac:(clear - AV32 AVN; lia)) as (A0 & BY & BL & AL & A31 & A63 & SK & NX).
          destruct ok.
          -- exact (DOK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                      r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B a gf ef gh'
                      WH PRE SZ DRN AVN NQ A0 BY BL AL A31 A63 SK NX WD MU1 WM1 MI1 ST1 FR1).
          -- exact (DERR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                      r2 r3 r4 r5 r6 r7 r8 r9 t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B a gf ef gh'
                      WH PRE SZ DRN AVN NQ A0 BY BL AL A31 A63 SK NX WD MU1 WM1 MI1 ST1 FR1).
  Qed.
End GzCompPaths_4.
