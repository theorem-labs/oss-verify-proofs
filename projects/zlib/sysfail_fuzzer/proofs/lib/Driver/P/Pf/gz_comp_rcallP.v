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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import gz_comp_proofP gz_comp_dcallP.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section GzCompPaths_2.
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
  Local Notation comp_owned_blks := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_owned_blks).
  Local Notation comp_listed_apart := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_listed_apart SYS_B RHEAP sched_fp RATPS GZ_HEAP_APART_XSYS).
  Local Notation comp_in_notin_strm := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_dcallP.comp_in_notin_strm).

  

  Lemma comp_rcall_step :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p : Z) (g : GS.gzst)
           (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q ni ai no ao : Z)
           (frame : list cell) (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      cpre CD CT m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      (forall b0 k a, In b0 (GSP.gz_owned g) -> (forall s0, GS.gz_in g <> Some (b0, s0)) -> Lof dk LBL b0 = Some k ->
         blk_addr k <= a < blk_addr k + blk_size k -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 ->
      rw_cells DI.psegsS mk (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk DI.psegsS mk lo (bv_unsigned sp + -96) ->
      GSP.gzrep DI.psegsS gz_defrep gz_infrep mk (Lof dk LBL) p g -> GSP.gz_in_heap (Lof dk LBL) g LBL ->
      GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 ->
      GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> GS.gz_next_out g = GS.GpBuf q ->
      GS.gz_avail_out g = WM.zlen os - q ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds = false ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zs_cursors mk (p + 136) ni ai no ao ->
      (forall (ds' : DeflateState.deflate_state) (zr : ZIface.ZRet) (m' : mem) (fc' : bv 32)
              (t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 : word),
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m ds (ZIface.mkZCall [] 0 z) = (ds', zr) ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv (ZIface.zr_strm zr) ds' ->
         DeflateState.ds_gzhead ds' = 0 ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds' = false ->
         GS.gz_def_blks ds' = GS.gz_def_blks ds ->
         cpost sp tp LB LBL X lo m0 st0 dk m' LBL fc' B ->
         rw_cells DI.psegsS m' (bv_unsigned sp + -96) frame -> stk DI.psegsS m' lo (bv_unsigned sp + -96) ->
         FR.wmono DI.psegsS mk m' -> LM.mem_inv DI.psegsS m' ->
         GSP.gzrep DI.psegsS gz_defrep gz_infrep m' (Lof dk LBL) p (GS.gz_set_strm (GS.GzDef (ZIface.zr_strm zr) ds') g) ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zs_cursors m' (p + 136) ni ai no ao ->
         evt DI.psegsS Q (MS (mkR (wz CW.COMP_118) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) x9
                                  (wz (ZIface.zr_rc zr)) b1 b2 b3 b4 b5 b6 b7 (wz (p + 136)) x19 x20 x21 x22 x23 x24
                                  x25 x26 x27 t3 t4 t5 t6)
                           F (wz CW.COMP_118) fc' None m' (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) x9 (wz (p + 136)) x11
                               x12 x13 x14 x15 x16 x17 (wz (p + 136)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz CW.COMP_114) fc None mk (seg_rom DI.psegsS)).
  Proof.
    intros Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p g z ds b os q ni ai no ao frame mk dk F
           x1 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB XOWN DS DC DA FR FRS STk REP GIH MDW SZ ES EO EQ AOEQ DINV GH0 CK CUR K.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (SC0 & ST0 & LOD & MI0 & SAP & TPR) & (EC0 & EAP1 & EAP2) & _ &
                         HATOP & _) & (HTP & HSP16 & _ & _ & HB47 & _)).
    pose proof RP as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
    apply (cd_lower _ _ _ CD_GE) in LOD.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    set (SP := bv_unsigned sp) in *.
    set (L := Lof dk LBL) in *.
    assert (USP : bv_unsigned (wz (SP + -96)) = SP + -96) by (rewrite unsigned_lit by zlia; reflexivity).
     
    pose proof REP as (pa & ma & ia0 & oa & nx & st & jk & hw & ef & rs & fn & ni0 & no0 & ao0 & pad1 & pad2 & zr1 & zr2
                       & BS & _ & _ & _ & _ & _ & _ & _ & _ & _ & APTg).
    pose proof BS as (ks & Lks & Aks & Nks).
    pose proof GIH as (ND0 & HIN & INJ).
    assert (ND : List.NoDup (GS.gz_blks g)) by (apply NoDup_ListNoDup; exact ND0).
    assert (GIH2 : GSP.gz_in_heap L g (LB ++ LBL)).
    { split; [exact ND0|]. split; [| exact INJ].
      intros x Ix. destruct (HIN x Ix) as (k & Lk & Ik). exists k. split; [exact Lk| apply in_or_app; right; exact Ik]. }
    assert (LBLK : forall x k, In x (GS.gz_blks g) -> L x = Some k ->
                     In k (LB ++ LBL) /\ 0 < blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP).
    { intros x k Ix Lx. destruct (HIN x Ix) as (k' & Lk' & Ik'). rewrite Lx in Lk'. injection Lk' as <-.
      assert (Ik : In k (LB ++ LBL)) by (apply in_or_app; right; exact Ik').
      destruct (GZ_RHEAP_BELOW st0 (LB ++ LBL) mk k RHk Ik) as (A0 & S0 & AB).
      pose proof (GZ_RHEAP_POS st0 (LB ++ LBL) mk k RHk Ik) as POS.
      split; [exact Ik| zlia]. }
    assert (OBB : In b (GS.gz_blks g)) by exact (comp_owned_blks g b (GSP.in_owned_out g b os EO)).
     
    destruct (BR_DCALL_PRE mk L p g z ds b os q REP MDW SZ ES EO EQ AOEQ)
      as (ia & NI & kout & j2 & LK & DREP & DSK & _ & _ & _ & Q0 & OSZ & _).
    destruct (LBLK b kout OBB LK) as (IKo & KOP & KOS & KOB).
    destruct (LBLK (GS.gz_self g) ks ltac:(left; reflexivity) Lks) as (IKs & KSP & KSS & KSB).
    pose proof (GZ_RHEAP_IMG st0 (LB ++ LBL) mk ks RHk IKs) as IMGs.
     
    pose proof (@KIT.gzk_pre_k rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 CD CT
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.ZD_STACK_P 0 96
                  m0 st0 d0 LB LBL ra (wz CW.COMP_118) sp tp fc0 lo B X st0 dk mk LBL fc) as CP1.
    specialize (CP1 ltac:(clear; lia) eq_refl
                  ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.ZD_STACK_P; clear; lia)
                  ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.ZD_STACK_P; clear - CD_GE; lia)
                  ltac:(clear - CT_GE; lia)
                  PRE0 RP XIN DS DC DA ltac:(replace (SP - 96) with (SP + -96) by (clear; lia); exact STk)
                  ltac:(unfold CW.COMP_118; rewrite unsigned_lit by (clear; lia); reflexivity)).
    replace (SP - 96) with (SP + -96) in CP1 by (clear; lia).
    pose proof CP1 as ((_ & _ & _ & _ & _ & (_ & STc & LODc & MIc & _ & _) & _ & _ & _ & _) &
                       (_ & HSP16c & HRAc & HFRMc & _ & HPRLc & _)).
     
    apply CW.comp_rcall114.
    eapply evt_cut.
    { apply (H_DRST L mk F fc (wz CW.COMP_118) (wz (SP + -96)) gp tp x5 x6 x7 (wz p) x9 x11 x12 x13 x14 x15 x16 x17
               (wz (p + 136)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 lo (p + 136) ni ai no ao z ds).
      - exact DREP.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zd_pre.
        split; [exact MIc|]. split; [exact STc|].
        split; [clear - LODc USP; rewrite ?USP in *;
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.ZD_STACK_P in *; zlia|].
        split; [exact HSP16c|]. split; [exact HRAc| exact HFRMc].
      - exact (BR_STK st0 (LB ++ LBL) mk L p g z ds lo (wz (SP + -96)) GIH2 RHk BS ES HATOP).
      - exact (GZ_PRELRO_IS mk HPRLc).
      - exact HATOP.
      - first [clear - IMGs Aks Nks; lia| zlia].
      - exact CUR. }
     
    intros ms' POST. revert POST.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m ds (ZIface.mkZCall [] 0 z))
      as [ds' zr] eqn:DG.
    intros POST.
    destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc' & m' & EMS & FRM' & RCR &
                      MU & WMm & MI' & ST' & (DREP' & CUR')).
    subst ms'.
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [unfold CW.COMP_118; zlia| reflexivity]) end.
    rewrite USP in MU, ST'.
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvFacts.reset14m_keep z ds DINV GH0 CK) as RK.
    rewrite DG in RK. cbn [fst snd] in RK. destruct RK as (DV' & GH' & CK' & _ & DBLKS).
    assert (DSK' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds').
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiSymLoU.blk_reset14 ds
                    (ZIface.mkZCall [] 0 z) DSK) as H.
      rewrite DG in H. exact H. }
     
    set (W := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.strm_ivls L (p + 136) ds) in MU.
    assert (OUTS : forall a, ~ (lo <= a < SP + -96) -> ~ (X a /\ GC.gz_in_blks (LB ++ LBL) a) ->
                     FR.outside (W ++ [(lo, SP + -96)]) a).
    { intros a Hs Hx. apply comp_outside_app.
      - unfold W, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.strm_ivls. cbn [FR.outside]. split.
        + intros Hp. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.ZSTRM_SIZE in Hp.
          apply Hx. split; [apply XSB; first [clear - Hp; lia| zlia]| apply XIN, XSB; first [clear - Hp; lia| zlia]].
        + apply comp_outside_blk_ivls. intros d kd Hd Ld Hr. apply Hx.
          assert (Id : In d (GSP.gz_owned g)) by (apply GSP.in_owned_strm; rewrite ES; exact Hd).
          assert (NId : forall s0, GS.gz_in g <> Some (d, s0))
            by (intros s0 E0; apply (comp_in_notin_strm g d s0 ND E0); rewrite ES; exact Hd).
          split; [exact (XOWN d kd a Id NId Ld Hr)| apply XIN; exact (XOWN d kd a Id NId Ld Hr)].
      - cbn [FR.outside]. split; [| exact I]. exact Hs. }
    assert (LSTD : forall a, GC.gz_in_blks (LB ++ LBL) a -> a < ATOP).
    { intros a (k & Ik & Rk). pose proof (proj2 (proj2 (GZ_RHEAP_BELOW st0 (LB ++ LBL) mk k RHk Ik))). zlia. }
    assert (AGm : forall a, 0 <= a < 2^64 -> ~ (lo <= a < SP + -96) -> ~ (X a /\ GC.gz_in_blks (LB ++ LBL) a) ->
                    m' (wa a) = mk (wa a)).
    { intros a Ha Hs Hx. apply MU. rewrite (LM.wa_unsigned a) by zlia. exact (OUTS a Hs Hx). }
     
    assert (FR' : rw_cells DI.psegsS m' (SP + -96) frame).
    { apply (GSP.rw_cells_agree DI.psegsS mk m' _ _ FR WMm). intros a Ha. rewrite FRS in Ha.
      apply AGm; [first [clear - Ha SPR LOD HATOP HA0; lia| zlia]| first [clear - Ha; lia| zlia]|
                  intros (_ & Hl); pose proof (LSTD a Hl) as HL; first [clear - Ha HATOP LOD HL; lia| zlia]]. }
    assert (STF' : stk DI.psegsS m' lo SP).
    { pose proof (FR.stk_of_rw_cells DI.psegsS m' _ _ FR') as SKf. rewrite FRS in SKf.
      replace (SP + -96 + Z.of_nat 96) with SP in SKf by (clear; lia).
      exact (FR.stk_merge DI.psegsS m' lo (SP + -96) SP ST' SKf ltac:(first [clear - LOD SPR HATOP HA0; lia| zlia])). }
     
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    pose proof (@KIT.gzk_store_cpost rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    assert (RPd : cpost sp tp LB LBL X lo m0 st0 dk m' LBL fc B).
    { apply (STORE sp tp LB LBL X lo m0 st0 dk mk LBL fc B dk m' RP HTP HATOP ltac:(first [clear - LOD; lia| zlia]) HSPB BLW
               WMm MI' STF');
        [| | | reflexivity| reflexivity| reflexivity| reflexivity].
      - intros x Hx1 Hx2 Hx3. apply MU. apply OUTS; [first [clear - Hx1; lia| zlia]| exact Hx2].
      - apply (SCP.sys_cells_magree DI.psegsS SYS_B (fun a => FR.outside (W ++ [(lo, SP + -96)]) a) mk m' _);
          [| | exact SCk].
        + intros a Ha HP. split; [apply MU; rewrite (LM.wa_unsigned a) by first [clear - Ha; unfold TS.PLAN_TAB, TS.SYS_END in *;
                                                                               lia| zlia]; exact HP| apply WMm].
        + intros a Ha. apply OUTS.
          * intros Hs. assert (Ht : GC.gz_tsys SYS_B tp a) by (unfold GC.gz_tsys; left; exact Ha).
            rewrite HTP in Ht. pose proof (GZ_TSYS_BELOW _ Ht) as TB. first [clear - Hs TB HATOP; lia| zlia].
          * intros (_ & Hl).
            destruct (comp_listed_apart st0 (LB ++ LBL) m0 a 1 HR0
                        ltac:(intros y Hy; replace y with a by (clear - Hy; lia); exact Hl) ltac:(clear; lia)
                        (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
              as [Hap|Hap];
              first [clear - Hap Ha; unfold TS.PLAN_TAB, TS.SYS_END in *; lia|
                     unfold TS.PLAN_TAB, TS.SYS_END in *; zlia].
      - apply (GSP.rw_cells_agree DI.psegsS mk m' _ _ ECk WMm). intros a Ha. cbn [cells_size csize] in Ha.
        assert (Ht : GC.gz_tsys SYS_B tp a)
          by (unfold GC.gz_tsys; right; first [clear - Ha; lia| zlia| unfold errno_addr in Ha |- *; zlia]).
        pose proof Ht as Ht0. rewrite HTP in Ht0. pose proof (GZ_TSYS_BELOW _ Ht0) as HtB.
        apply AGm; [first [zlia| unfold errno_addr in Ha; zlia]| first [clear - HtB HATOP; lia| zlia]|].
        intros (_ & Hl).
        destruct (comp_listed_apart st0 (LB ++ LBL) m0 a 1 HR0
                    ltac:(intros y Hy; replace y with a by (clear - Hy; lia); exact Hl) ltac:(clear; lia)
                    (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [Hap|Hap];
          first [clear - Hap Ha HTP; rewrite <- HTP in Hap; lia| rewrite <- HTP in *; zlia]. }
    assert (RPf : cpost sp tp LB LBL X lo m0 st0 dk m' LBL fc' B).
    { destruct RPd as (DPd & (_ & BRKd) & NDd & IDSd). exact (conj DPd (conj (conj FRM' BRKd) (conj NDd IDSd))). }
     
    destruct (BR_DWIN st0 (LB ++ LBL) mk L p g z ds b os kout (blk_size kout) 0 lo (SP + -96) GIH2 RHk APTg BS ES EO LK
                ltac:(first [clear - KS0; lia| zlia]) ltac:(clear; lia) ltac:(clear; lia) HATOP)
      as (DJS & DJP & DJI & DJM & DJO).
    pose proof (BR_DRST mk m' L p g z ds (ZIface.zr_strm zr) ds' (W ++ [(lo, SP + -96)]) ni ai no ao
                  REP MDW ES DBLKS DSK' MU WMm ltac:(first [clear - IMGs Aks Nks; lia| zlia])
                  (comp_disj_drop_mid _ _ _ _ _ DJS)
                  (fun k Lk => comp_disj_drop_mid _ _ _ _ _ (DJP k Lk))
                  (fun bi si k E Lk => comp_disj_drop_mid _ _ _ _ _ (DJI bi si k E Lk))
                  (fun bm sm k E Lk => comp_disj_drop_mid _ _ _ _ _ (DJM bm sm k E Lk))) as REP'.
    specialize (REP' ltac:(intros bo so k Eo Lo; rewrite EO in Eo; injection Eo as <- <-; rewrite LK in Lo;
                           injection Lo as <-; exact (comp_disj_drop_mid _ _ _ _ _ DJO))).
    specialize (REP' CUR CUR' DREP').
    exact (K ds' zr m' fc' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ltac:(first [exact DG| reflexivity])
             DV' GH' CK' DBLKS RPf FR' ST' WMm MI' REP'
             CUR').
  Qed.

   
  Lemma comp_cell104 : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> exists c, rw_cells DI.psegsS m (p + 104) [C4 c].
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & _ & CL & _).
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 20 CL ltac:(cbn; zlia)) as C.
    cbn [GSP.gz_cells firstn nth cells_size csize GSP.c4 GSP.c8] in C.
    eexists. exact C.
  Qed.
   
  Lemma comp_rfcells : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> GS.gz_mode g = GS.GZ_WRITE ->
    rw_cells DI.psegsS m (p + 104) [C4 (wz (GS.gz_reset g))] /\ rw_cells DI.psegsS m (p + 108) [C4 (wz (GS.gz_finish g))].
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & _ & CL & _)
      MD.
    assert (RD : GSP.gz_rd g = false) by (unfold GSP.gz_rd; rewrite MD; reflexivity).
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 20 CL ltac:(cbn; zlia)) as C1.
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 21 CL ltac:(cbn; zlia)) as C2.
    cbn [GSP.gz_cells firstn nth cells_size csize GSP.c4 GSP.c8] in C1, C2.
    rewrite RD in C1, C2. cbn [negb GSP.pick] in C1, C2.
    split; [exact C1| exact C2].
  Qed.
   
  Lemma comp_wcells : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q : Z) (kout : block),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_strm g = GS.GzDef z ds ->
    GS.gz_out g = Some (b, os) -> L b = Some kout -> GS.gz_next_out g = GS.GpBuf q ->
    rw_cells DI.psegsS m (p + 8) [C8 (wz (blk_addr kout + GS.gz_next g))]
    /\ rw_cells DI.psegsS m (p + 28) [C4 (wz (GS.gz_fd g))]
    /\ rw_cells DI.psegsS m (p + 56) [C8 (wz (blk_addr kout))]
    /\ rw_cells DI.psegsS m (p + 76) [C4 (wz (GS.gz_again g))]
    /\ rw_cells DI.psegsS m (p + 160) [C8 (wz (blk_addr kout + q))]
    /\ rw_cells DI.psegsS m (p + 168) [C4 (wz (GS.gz_avail_out g))]
    /\ 0 <= GS.gz_next g <= q /\ q <= WM.zlen os /\ WM.zlen os <= blk_size kout
    /\ length (wsrc g) = Z.to_nat (wno g - wnx g)
    /\ bytes_at DI.psegsS m (blk_addr kout + GS.gz_next g) (map (Z_to_bv 8) (wsrc g)).
  Proof.
    intros m L p g z ds b os q kout REP MD SZ DR ES EO LK EQ.
    pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & BS & CL & _ & _ & _ & _ & _ & (Hpb & Hpc & Hmsg & Hbuf & Hs) & _ & _ & APT).
    assert (BU : GSP.gz_bufs g = true) by (unfold GSP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
    destruct (Hbuf BU) as (_ & BOUT).
    assert (OLV : GS.gz_out_live g = (GS.gz_next g, q)).
    { unfold GS.gz_out_live. rewrite MD, ES, EQ. reflexivity. }
    rewrite OLV, EO in BOUT. cbn [fst snd] in BOUT.
    destruct BOUT as ((k' & Lk' & HA' & Hn') & Hlh & Hh & j1 & j2 & COUT).
    rewrite LK in Lk'. injection Lk' as <-. subst oa.
    assert (NL : GSP.gz_next_live g = true).
    { unfold GSP.gz_next_live, GSP.gz_rd, GSP.gz_bufs. rewrite MD, DR, (proj2 (Z.eqb_neq _ _) SZ). reflexivity. }
    assert (HD : GSP.gz_has_def g = true) by (unfold GSP.gz_has_def; rewrite ES; reflexivity).
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 2 CL ltac:(cbn; zlia)) as C8.
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 5 CL ltac:(cbn; zlia)) as C28.
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 10 CL ltac:(cbn; zlia)) as C56.
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 14 CL ltac:(cbn; zlia)) as C76.
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 29 CL ltac:(cbn; zlia)) as C160.
    pose proof (KIT.gzk_cells_nth DI.psegsS m p _ 30 CL ltac:(cbn; zlia)) as C168.
    cbn [GSP.gz_cells firstn nth cells_size csize GSP.c4 GSP.c8] in C8, C28, C56, C76, C160, C168.
    cbn [Nat.add] in C8, C28, C56, C76, C160, C168.
    rewrite NL in C8. rewrite HD, EQ in C160. cbn [GSP.gz_ptr_val] in C160. rewrite HD in C168.
    cbn [GSP.pick] in C168.
    assert (WSE : wsrc g = GS.gz_slice os (GS.gz_next g) q).
    { unfold wsrc, wnx, wno, WM.zfirst, WM.zskip, GS.gz_slice. rewrite EQ, EO. cbn [WM.buf_bytes WM.ptr_off].
      reflexivity. }
    destruct (KIT.gzk_cells_split DI.psegsS m (blk_addr kout) [CB (Z.to_nat (GS.gz_next g)) j1] _ _ COUT)
      as (_ & CMID & _).
    cbn [cells_size csize] in CMID. rewrite Nat.add_0_r, Z2Nat.id in CMID by zlia.
    pose proof (rw_cells_bytes_at _ _ _ _ CMID) as BAm. cbn [cells_bytes cbytes app] in BAm. rewrite app_nil_r in BAm.
    split; [exact C8|]. split; [exact C28|]. split; [exact C56|]. split; [exact C76|]. split; [exact C160|].
    split; [exact C168|]. split; [zlia|]. split; [unfold WM.zlen; zlia|]. split; [unfold WM.zlen; zlia|].
    split.
    { rewrite WSE. unfold GS.gz_slice, wno, wnx. rewrite EQ. cbn [WM.ptr_off].
      rewrite length_firstn, length_skipn. zlia. }
    rewrite WSE. exact BAm.
  Qed.

   
  Lemma comp_inb : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (ext : list Z) (bi : N)
      (bsi : list Z) (qi : Z) (ki : block),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> GS.gz_size g <> 0 ->
    GS.gz_next_in g = GS.GpBuf qi -> GS.gz_in g = Some (bi, bsi) -> L bi = Some ki -> GS.gz_avail_in g <> 0 ->
    bytes_at DI.psegsS m (blk_addr ki + qi) (map (Z_to_bv 8) (WM.in_src g ext)).
  Proof.
    intros m L p g ext bi bsi qi ki REP SZ NIQ GIN LK AVN.
    pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & BS & CL & _ & _ & _ & _ & _ & (Hpb & Hpc & Hmsg & Hbuf & Hs) & _ & _ & APT).
    assert (BU : GSP.gz_bufs g = true) by (unfold GSP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
    destruct (Hbuf BU) as (BI & _).
    assert (ILV : GS.gz_in_live g = (qi, qi + GS.gz_avail_in g)).
    { unfold GS.gz_in_live. rewrite NIQ.
      replace (GS.gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; exact AVN). reflexivity. }
    rewrite ILV, GIN in BI. cbn [fst snd] in BI.
    destruct BI as ((k' & Lk' & HA' & Hn') & Hlh & Hh & j1 & j2 & CINa).
    rewrite LK in Lk'. injection Lk' as <-. subst ia.
    destruct (KIT.gzk_cells_split DI.psegsS m (blk_addr ki) [CB (Z.to_nat qi) j1] _ _ CINa) as (_ & CMID & _).
    cbn [cells_size csize] in CMID. rewrite Nat.add_0_r, Z2Nat.id in CMID by zlia.
    replace (qi + GS.gz_avail_in g - qi) with (GS.gz_avail_in g) in CMID by ring.
    pose proof (rw_cells_bytes_at _ _ _ _ CMID) as BAm. cbn [cells_bytes cbytes app] in BAm. rewrite app_nil_r in BAm.
    assert (SRCE : WM.in_src g ext = GS.gz_slice bsi qi (qi + GS.gz_avail_in g)).
    { unfold WM.in_src, WM.zfirst, WM.zskip, GS.gz_slice. rewrite NIQ, GIN. cbn [WM.buf_bytes].
      replace (qi + GS.gz_avail_in g - qi) with (GS.gz_avail_in g) by ring. reflexivity. }
    rewrite SRCE. exact BAm.
  Qed.

   
  Lemma cpre_fc : forall (D T : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc0 fc : bv 32) (lo B : Z) (sp' tp' : word) (LB' LBL' : list block) (X : Z -> Prop) (lo' : Z) (m' : mem)
      (st' : PState) (d' : DS) (m'' : mem) (LBL'' : list block) (B' : Z),
    cpre D T m st d LB LBL ra sp tp fc0 lo B -> cpost sp' tp' LB' LBL' X lo' m' st' d' m'' LBL'' fc B' ->
    cpre D T m st d LB LBL ra sp tp fc lo B.
  Proof.
    intros until B'. intros (DP & (A1 & A2 & A3 & _ & A5)) (_ & (FRM & _) & _).
    exact (conj DP (conj A1 (conj A2 (conj A3 (conj FRM A5))))).
  Qed.
End GzCompPaths_2.
