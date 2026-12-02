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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import gz_comp_proofP.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section GzCompPaths_1.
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
  Local Notation comp_xown_fp := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_xown_fp gz_defrep gz_infrep).
  Local Notation comp_listed_apart := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_listed_apart SYS_B RHEAP sched_fp RATPS GZ_HEAP_APART_XSYS).
  Local Notation comp_client_run := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.comp_client_run rc RHEAP rclientS GZ_RHEAP_BELOW GZ_RCLIENT_IMG).
   
   
   
  

   
  

   
   
   
  


   
  Lemma comp_in_notin_strm : forall g bi si, List.NoDup (GS.gz_blks g) -> GS.gz_in g = Some (bi, si) ->
    ~ In bi (GS.gz_strm_blks (GS.gz_strm g)).
  Proof.
    intros g bi si ND EI H. unfold GS.gz_blks in ND. rewrite EI in ND. cbn [app] in ND.
    apply NoDup_cons_iff in ND. destruct ND as [_ ND]. apply NoDup_cons_iff in ND. destruct ND as [_ ND].
    apply NoDup_cons_iff in ND. destruct ND as [N _].
    apply N. apply in_or_app. right. apply in_or_app. right. exact H.
  Qed.
  Lemma comp_strm_in_blks : forall g x, In x (GS.gz_strm_blks (GS.gz_strm g)) -> In x (GS.gz_blks g).
  Proof. intros g x H. unfold GS.gz_blks. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. right. exact H. Qed.

  

  Lemma comp_inp_below : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z)
      (g : GS.gzst) (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (bi : N) (si : list Z) (ki : block) (q av : Z),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.blk_is L (GS.gz_self g) p 248 ->
    GS.gz_strm g = GS.GzDef z ds -> GS.gz_in g = Some (bi, si) -> L bi = Some ki ->
    0 <= q -> 0 <= av -> q + av <= blk_size ki ->
    forall a, blk_addr ki + q - 1 <= a < blk_addr ki + q + av ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm (p + 136) a
      /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a.
  Proof.
    intros st LB m L p g z ds bi si ki q av GIH RH BIS ES EI LK Q0 A0 QA a Ha.
    pose proof GIH as (ND0 & HIN & INJ).
    assert (ND : List.NoDup (GS.gz_blks g)) by (apply NoDup_ListNoDup; exact ND0).
    pose proof BIS as (ks & Lks & Aks & Nks).
    assert (GAP2 : forall b1 b2 k1 k2, In b1 (GS.gz_blks g) -> In b2 (GS.gz_blks g) -> b1 <> b2 ->
                     L b1 = Some k1 -> L b2 = Some k2 ->
                     blk_addr k1 + blk_size k1 < blk_addr k2 \/ blk_addr k2 + blk_size k2 < blk_addr k1).
    { intros b1 b2 k1 k2 I1 I2 NE L1 L2.
      destruct (HIN b1 I1) as (k1' & L1' & In1). rewrite L1 in L1'. injection L1' as <-.
      destruct (HIN b2 I2) as (k2' & L2' & In2). rewrite L2 in L2'. injection L2' as <-.
      apply (GZ_RHEAP_GAP st LB m k1 k2 RH In1 In2). intros E. exact (NE (INJ b1 b2 k1 k2 I1 I2 L1 L2 E)). }
    assert (IIN : In bi (GS.gz_blks g)) by (unfold GS.gz_blks; rewrite EI; cbn [app]; right; right; left; reflexivity).
    assert (NS : bi <> GS.gz_self g).
    { intros E. unfold GS.gz_blks in ND. rewrite EI in ND. cbn [app] in ND. apply NoDup_cons_iff in ND.
      destruct ND as [N _]. apply N. rewrite <- E. right. left. reflexivity. }
    split.
    - intros FS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm in FS.
      match type of FS with context [Z.of_N ?s] => assert (E112 : Z.of_N s = 112) by reflexivity end.
      rewrite E112 in FS.
      destruct (GAP2 bi (GS.gz_self g) ki ks IIN ltac:(left; reflexivity) NS LK Lks); lia.
    - intros (d & kd & Hd & Ld & Hr).
      assert (DS : In d (GS.gz_strm_blks (GS.gz_strm g))) by (rewrite ES; exact Hd).
      assert (NE : bi <> d) by (intros E; subst d; exact (comp_in_notin_strm g bi si ND EI DS)).
      destruct (GAP2 bi d ki kd IIN (comp_strm_in_blks g d DS) NE LK Ld); lia.
  Qed.
   
  Lemma comp_inp_neg : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z)
      (g : GS.gzst) (z : ZIface.zstrm) (ds : DeflateState.deflate_state),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.blk_is L (GS.gz_self g) p 248 -> GS.gz_strm g = GS.GzDef z ds ->
    forall a, a < 0 ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm (p + 136) a
      /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a.
  Proof.
    intros st LB m L p g z ds GIH RH BIS ES a Ha.
    pose proof GIH as (ND0 & HIN & INJ).
    pose proof BIS as (ks & Lks & Aks & Nks).
    destruct (HIN (GS.gz_self g) ltac:(left; reflexivity)) as (ks' & Lks' & Iks).
    rewrite Lks in Lks'. injection Lks' as <-.
    pose proof (GZ_RHEAP_POS st LB m ks RH Iks) as POSs.
    split.
    - intros FS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm in FS.
      match type of FS with context [Z.of_N ?s] => assert (E112 : Z.of_N s = 112) by reflexivity end.
      rewrite E112 in FS. first [clear - FS Ha POSs Aks; lia| zlia].
    - intros (d & kd & Hd & Ld & Hr).
      assert (DS : In d (GS.gz_strm_blks (GS.gz_strm g))) by (rewrite ES; exact Hd).
      destruct (HIN d (comp_strm_in_blks g d DS)) as (kd' & Ld' & Ikd).
      rewrite Ld in Ld'. injection Ld' as <-.
      pose proof (GZ_RHEAP_POS st LB m kd RH Ikd) as POSd.
      first [clear - Hr Ha POSd; lia| zlia].
  Qed.

   
  Lemma comp_nfp_strm : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (x : Z),
    GSP.gzrep DI.psegsS gz_defrep gz_infrep m L p g -> GS.gz_strm g = GS.GzDef z ds -> ~ GSP.gzfp L p g x ->
    ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm (p + 136) x
    /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) x.
  Proof.
    intros m L p g z ds x REP ES NF. split.
    - intros FS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm in FS.
      match type of FS with context [Z.of_N ?s] => assert (E112 : Z.of_N s = 112) by reflexivity end.
      rewrite E112 in FS. apply NF. left. lia.
    - intros (d & kd & Hd & Ld & Hr). apply NF.
      assert (Id : In d (GSP.gz_owned g)) by (apply GSP.in_owned_strm; rewrite ES; exact Hd).
      exact (comp_xown_fp m L p g REP d kd x Id Ld Hr).
  Qed.

  

  Lemma comp_client_below : forall (st : PState) (LBr LBs : list block) (m : mem) (SP y : Z) (k : block),
    RHEAP st LBr m -> (forall k', In k' LBs -> In k' LBr) -> In k LBr -> rclientS LBs SP y -> ATOP < SP ->
    ~ (blk_addr k <= y < blk_addr k + blk_size k) -> ~ (blk_addr k <= y - 1 < blk_addr k + blk_size k).
  Proof.
    intros st LBr LBs m SP y k RH SUB Ik CL HS Ny Hy.
    destruct (GZ_RHEAP_BELOW st LBr m k RH Ik) as (KA & KS & KB).
    destruct (GZ_RCLIENT_IMG LBs SP y CL) as [Hs|[Hi|(k' & Ik' & Hk')]].
    - lia.
    - destruct (GZ_RHEAP_IMG st LBr m k RH Ik); lia.
    - assert (NE : blk_id k <> blk_id k').
      { intros E. apply Ny.
        rewrite (nodup_map_eq blk_id LBr k k' (GZ_RHEAP_NODUP st LBr m RH) Ik (SUB k' Ik') E). exact Hk'. }
      destruct (GZ_RHEAP_GAP st LBr m k k' RH Ik (SUB k' Ik') NE); lia.
  Qed.

   
  Lemma comp_client_above : forall (st : PState) (LBr LBs : list block) (m : mem) (SP y : Z) (k : block),
    RHEAP st LBr m -> (forall k', In k' LBs -> In k' LBr) -> In k LBr -> rclientS LBs SP y -> ATOP < SP ->
    ~ (blk_addr k <= y < blk_addr k + blk_size k) -> y + 1 <> blk_addr k.
  Proof.
    intros st LBr LBs m SP y k RH SUB Ik CL HS Ny E.
    destruct (GZ_RHEAP_BELOW st LBr m k RH Ik) as (KA & KS & KB).
    destruct (GZ_RCLIENT_IMG LBs SP y CL) as [Hs|[Hi|(k' & Ik' & Hk')]].
    - lia.
    - destruct (GZ_RHEAP_IMG_S0 st LBr m k RH Ik); lia.
    - assert (NE : blk_id k <> blk_id k').
      { intros E'. apply Ny.
        rewrite (nodup_map_eq blk_id LBr k k' (GZ_RHEAP_NODUP st LBr m RH) Ik (SUB k' Ik') E'). exact Hk'. }
      destruct (GZ_RHEAP_GAP st LBr m k k' RH Ik (SUB k' Ik') NE); lia.
  Qed.

   
  Lemma comp_client_notlbl : forall (st : PState) (LB LBL : list block) (m : mem) (SP y : Z) (k : block),
    RHEAP st (LB ++ LBL) m -> In k LBL -> rclientS LB SP y -> ATOP < SP ->
    ~ (blk_addr k <= y < blk_addr k + blk_size k).
  Proof.
    intros st LB LBL m SP y k RH Ik CL HS Hy.
    assert (Ik2 : In k (LB ++ LBL)) by (apply in_or_app; right; exact Ik).
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k RH Ik2) as (KA & KS & KB).
    destruct (GZ_RCLIENT_IMG LB SP y CL) as [Hs|[Hi|(k' & Ik' & Hk')]].
    - lia.
    - destruct (GZ_RHEAP_IMG st (LB ++ LBL) m k RH Ik2); lia.
    - assert (Ik'2 : In k' (LB ++ LBL)) by (apply in_or_app; left; exact Ik').
      assert (NE : blk_id k <> blk_id k').
      { intros E.
        pose proof (GZ_RHEAP_NODUP st (LB ++ LBL) m RH) as ND.
        rewrite <- (nodup_map_eq blk_id (LB ++ LBL) k k' ND Ik2 Ik'2 E) in Ik'.
        rewrite map_app in ND.
        exact (nodup_app_both _ _ (blk_id k) ND (in_map blk_id LB k Ik') (in_map blk_id LBL k Ik)). }
      destruct (GZ_RHEAP_DISJ st (LB ++ LBL) m k k' RH Ik2 Ik'2 NE); lia.
  Qed.

   
  Lemma comp_in_ne_out : forall g bi si b os, List.NoDup (GS.gz_blks g) -> GS.gz_in g = Some (bi, si) ->
    GS.gz_out g = Some (b, os) -> bi <> b.
  Proof.
    intros g bi si b os ND EI EO E. subst b. unfold GS.gz_blks in ND. rewrite EI, EO in ND. cbn [app] in ND.
    apply NoDup_cons_iff in ND. destruct ND as [_ ND]. apply NoDup_cons_iff in ND. destruct ND as [_ ND].
    apply NoDup_cons_iff in ND. destruct ND as [N _]. apply N. left. reflexivity.
  Qed.

   
  Definition comp_cbuf (g : GS.gzst) (ia ni sz : Z) : Prop :=
    forall q0, GS.gz_next_in g = GS.GpBuf q0 -> ni = ia + q0 /\ 0 <= q0 /\ q0 + GS.gz_avail_in g <= sz.
  

  Definition comp_cin (m0 : mem) (LBs : list block) (SP : Z) (tp : word) (X : Z -> Prop) (g : GS.gzst) (ext : list Z)
      (ni : Z) : Prop :=
    forall a, GS.gz_next_in g = GS.GpAt a ->
      ni mod 2^64 = a mod 2^64
      /\ ((a = 0 /\ GS.gz_avail_in g = 0)
          \/ (exists A0 W, 0 < A0 <= a /\ a + GS.gz_avail_in g <= W /\ A0 < W /\ a + GS.gz_avail_in g < 2^63 /\ ni = a
              /\ (forall x, A0 <= x < W -> rclientS LBs SP x /\ ~ GC.gz_xsys SYS_B sched_fp tp x /\ ~ X x)))
      /\ (GS.gz_avail_in g <> 0 -> bytes_at DI.psegsS m0 a (map (Z_to_bv 8) (WM.in_src g ext))).

   
  Lemma comp_cin_pos : forall m0 LBs SP tp X g ext ni a, comp_cin m0 LBs SP tp X g ext ni ->
    GS.gz_next_in g = GS.GpAt a -> GS.gz_avail_in g <> 0 ->
    ni = a /\ 0 < a /\ a + GS.gz_avail_in g < 2^63
    /\ bytes_at DI.psegsS m0 a (map (Z_to_bv 8) (WM.in_src g ext))
    /\ (forall x, a <= x < a + GS.gz_avail_in g -> rclientS LBs SP x /\ ~ GC.gz_xsys SYS_B sched_fp tp x /\ ~ X x).
  Proof.
    intros m0 LBs SP tp X g ext ni a CI NQ AN.
    destruct (CI a NQ) as (_ & [(_ & A0)|(A0w & Ww & (P1 & P2) & WA & AW & AT & NIA & CL)] & BY); [contradiction|].
    split; [exact NIA|]. split; [lia|]. split; [exact AT|]. split; [exact (BY AN)|].
    intros x Hx. apply CL. lia.
  Qed.

   
  Lemma comp_cin_eq : forall m0 LBs SP tp X g g' ext ni,
    GS.gz_next_in g' = GS.gz_next_in g -> GS.gz_avail_in g' = GS.gz_avail_in g -> WM.in_src g' ext = WM.in_src g ext ->
    comp_cin m0 LBs SP tp X g ext ni -> comp_cin m0 LBs SP tp X g' ext ni.
  Proof.
    intros m0 LBs SP tp X g g' ext ni NQ AV IS CI a NQ'. rewrite NQ in NQ'. rewrite AV, IS. exact (CI a NQ').
  Qed.

   
  Definition comp_gpat (m0 : mem) (LBs : list block) (SP : Z) (tp : word) (X : Z -> Prop) (g : GS.gzst)
      (ext : list Z) : Prop :=
    forall a, GS.gz_next_in g = GS.GpAt a -> 0 < GS.gz_avail_in g ->
      0 < a /\ bytes_at DI.psegsS m0 a (map (Z_to_bv 8) (WM.zfirst (GS.gz_avail_in g) ext))
      /\ Forall (fun x => 0 <= x < 256) ext
      /\ GS.gz_avail_in g <= Z.of_nat (length ext) /\ GS.gz_avail_in g < 2^31 /\ a + GS.gz_avail_in g < 2^63
      /\ (forall x, a <= x < a + GS.gz_avail_in g ->
            rclientS LBs SP x /\ ~ GC.gz_xsys SYS_B sched_fp tp x /\ ~ X x).
   
  Definition comp_ext0 (g : GS.gzst) (ext : list Z) : Prop :=
    (forall a, GS.gz_next_in g <> GS.GpAt a) \/ GS.gz_avail_in g = 0 -> ext = [].
  

  Definition comp_nostale (g : GS.gzst) : Prop :=
    forall a, GS.gz_next_in g = GS.GpAt a -> GS.gz_avail_in g = 0 -> a = 0.
  

  Definition comp_cin0 (LBs : list block) (SP : Z) (tp : word) (X : Z -> Prop) (g : GS.gzst) : Prop :=
    forall a, GS.gz_next_in g = GS.GpAt a -> GS.gz_avail_in g = 0 ->
      a = 0 \/ (0 < a < 2^63 /\ exists W, a < W
                                 /\ (forall x, a <= x < W ->
                                       rclientS LBs SP x /\ ~ GC.gz_xsys SYS_B sched_fp tp x /\ ~ X x)).
  Lemma comp_nostale_cin0 : forall LBs SP tp X g, comp_nostale g -> comp_cin0 LBs SP tp X g.
  Proof. intros LBs SP tp X g NS a NQ A0. left. exact (NS a NQ A0). Qed.
  Lemma comp_cin0_weaken : forall LBs SP tp (X Y : Z -> Prop) g, (forall x, X x -> Y x) ->
    comp_cin0 LBs SP tp Y g -> comp_cin0 LBs SP tp X g.
  Proof.
    intros LBs SP tp X Y g XY C a NQ A0. destruct (C a NQ A0) as [Az|(AP & W & AW & CL)]; [left; exact Az|].
    right. split; [exact AP|]. exists W. split; [exact AW|]. intros x Hx. destruct (CL x Hx) as (H1 & H2 & H3).
    split; [exact H1|]. split; [exact H2|]. intros HX. exact (H3 (XY x HX)).
  Qed.

  

  Lemma comp_cin0_fin : forall m0 LBs SP SP' tp X g ext,
    comp_gpat m0 LBs SP tp X g ext -> comp_cin0 LBs SP tp X g -> 0 <= GS.gz_avail_in g -> SP' <= SP ->
    comp_cin0 LBs SP' tp X (GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)).
  Proof.
    intros m0 LBs SP SP' tp X g ext GPA NS AV0 SPL a NQ _.
    cbn [GS.gz_next_in GS.gz_set_avail_in GS.gz_set_finish] in NQ.
    pose proof GZ_RCLIENT_MONO as MONO. unfold GC.GZ_RCLIENT_MONO in MONO.
    destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [A0|AN].
    - destruct (NS a NQ A0) as [Az|(AP & W & AW & CL)]; [left; exact Az|].
      right. split; [exact AP|]. exists W. split; [exact AW|].
      intros x Hx. destruct (CL x Hx) as (H1 & H2 & H3). split; [| split; [exact H2| exact H3]].
      eapply MONO; [exact H1| exact SPL| exact (fun H => H)].
    - destruct (GPA a NQ ltac:(lia)) as (AP & _ & _ & AL & _ & AT & CL).
      right. split; [lia|]. exists (a + GS.gz_avail_in g). split; [lia|].
      intros x Hx. destruct (CL x ltac:(lia)) as (H1 & H2 & H3). split; [| split; [exact H2| exact H3]].
      eapply MONO; [exact H1| exact SPL| exact (fun H => H)].
  Qed.

   
  Lemma comp_hax : forall m0 LBs SP tp X g ext, comp_gpat m0 LBs SP tp X g ext -> comp_ext0 g ext ->
    0 <= GS.gz_avail_in g ->
    forall a, GS.gz_next_in g = GS.GpAt a ->
      0 <= GS.gz_avail_in g < 2 ^ 31 /\ GS.gz_avail_in g <= WM.zlen ext /\ WM.byte_list ext.
  Proof.
    intros m0 LBs SP tp X g ext GP EX AV0 a NQ.
    destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [A0|AN].
    - rewrite (EX (or_intror A0)), A0. split; [lia|]. split; [unfold WM.zlen; cbn; lia| constructor].
    - destruct (GP a NQ ltac:(lia)) as (_ & _ & BE & AL & AT & _).
      split; [lia|]. split; [unfold WM.zlen; lia| exact BE].
  Qed.

   
  Lemma comp_gpat_weaken : forall m0 LBs SP tp (X Y : Z -> Prop) g ext, (forall x, X x -> Y x) ->
    comp_gpat m0 LBs SP tp Y g ext -> comp_gpat m0 LBs SP tp X g ext.
  Proof.
    intros m0 LBs SP tp X Y g ext XY GP a NQ AP. destruct (GP a NQ AP) as (A0 & BY & BE & AL & AT & A63 & CL).
    repeat (split; [assumption|]). intros x Hx. destruct (CL x Hx) as (H1 & H2 & H3).
    split; [exact H1|]. split; [exact H2|]. intros HX. exact (H3 (XY x HX)).
  Qed.

   
  Lemma comp_gpat_cin : forall m0 LBs SP tp X g ext ia sz cv,
    comp_gpat m0 LBs SP tp X g ext -> 0 <= GS.gz_avail_in g -> comp_cin0 LBs SP tp X g ->
    (forall q, GS.gz_next_in g = GS.GpBuf q -> 0 <= ia + q /\ 0 <= q /\ q + GS.gz_avail_in g <= sz /\ ia + sz < 2^64) ->
    cv = GSP.gz_ptr_val ia (GS.gz_next_in g) ->
    comp_cbuf g ia (cv mod 2^64) sz /\ comp_cin m0 LBs SP tp X g ext (cv mod 2^64).
  Proof.
    intros m0 LBs SP tp X g ext ia sz cv GPA AV0 AT0 QB CV. split.
    - intros q NQ. destruct (QB q NQ) as (H0 & Q0 & QS & IS). rewrite CV, NQ. cbn [GSP.gz_ptr_val].
      rewrite Z.mod_small by lia. split; [reflexivity| lia].
    - intros a NQ. rewrite CV, NQ. cbn [GSP.gz_ptr_val]. split; [apply Z.mod_mod; lia|].
      destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [A0|AN].
      + split; [| intros AN; contradiction].
        destruct (AT0 a NQ A0) as [Az|(AP & Wa & AWa & CLW)]; [left; split; [exact Az| exact A0]|].
        right. rewrite Z.mod_small by lia. exists a, Wa.
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity| exact CLW].
      + destruct (GPA a NQ ltac:(lia)) as (APos & BY & BE & AL & AT & A63 & CL).
        rewrite Z.mod_small by lia. split.
        * right. exists a, (a + GS.gz_avail_in g). split; [lia|]. split; [lia|]. split; [lia|]. split; [exact A63|].
          split; [reflexivity|]. intros x Hx. apply CL. lia.
        * intros _. unfold WM.in_src. rewrite NQ. cbv beta iota. exact BY.
  Qed.

  

  Lemma comp_dcall_step2 :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p fl : Z) (g : GS.gzst) (ext : list Z)
           (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q ni : Z) (bi : N)
           (bsi : list Z) (ki : block) (frame : list cell) (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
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
      GS.gz_avail_out g = WM.zlen os - q -> 0 < GS.gz_avail_out g < 2^31 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 ->
      GS.gz_in g = Some (bi, bsi) -> Lof dk LBL bi = Some ki ->
      rw_cells DI.psegsS mk (p + 136) [C8 (wz ni)] -> 0 <= ni < 2^64 ->
      comp_cbuf g (blk_addr ki) ni (blk_size ki) ->
      comp_cin m0 LB (bv_unsigned sp) tp X g ext ni ->
      0 <= GS.gz_avail_in g < 2^31 ->
      length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g) -> Forall (fun x => 0 <= x < 256) (WM.in_src g ext) ->
      (forall q0, GS.gz_next_in g = GS.GpBuf q0 -> GS.gz_avail_in g <> 0 ->
         bytes_at DI.psegsS mk ni (map (Z_to_bv 8) (WM.in_src g ext))) ->
      0 <= fl <= 5 ->
      (forall (ds' : DeflateState.deflate_state) (zr : ZIface.ZRet),
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds
           (ZIface.mkZCall (WM.in_src g ext) (GS.gz_avail_out g) z) fl = (ds', zr) ->
         GS.gz_def_blks ds' = GS.gz_def_blks ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds') ->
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
                                  (wz (ZIface.zr_rc zr)) b1 b2 b3 b4 b5 b6 b7 (wz (p + 136)) x19 x20 x21 x22 x23 x24
                                  x25 x26 x27 t3 t4 t5 t6)
                           F (wz CW.COMP_1f0) fc' None m' (seg_rom DI.psegsS))) ->
      evt DI.psegsS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz fl) (wz (p + 136)) (wz fl)
                               x12 x13 x14 x15 x16 x17 (wz (p + 136)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz CW.COMP_1ec) fc None mk (seg_rom DI.psegsS)).
  Proof.
    intros Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl g ext z ds b os q ni bi bsi ki frame mk dk F
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB XOWN DS DC DA FR FRS STk REP GIH MDW SZ ES EO EQ AOEQ AOB DINV GH0
           GIN LKi C136 NIR CBUF CIN AVB LBS BYT INB FLR DKEEP K.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (SC0 & ST0 & LOD & MI0 & SAP & TPR) & (EC0 & EAP1 & EAP2) & _ &
                         HATOP & _) & (HTP & HSP16 & _ & _ & HB47 & _)).
    pose proof RP as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
    apply (cd_lower _ _ _ CD_GE) in LOD.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    set (SP := bv_unsigned sp) in *.
    set (L := Lof dk LBL) in *.
    set (av := GS.gz_avail_in g) in *.
    set (ao := GS.gz_avail_out g) in *.
    assert (USP : bv_unsigned (wz (SP + -96)) = SP + -96) by (rewrite unsigned_lit by zlia; reflexivity).
     
    pose proof REP as (pa & ma & ia0 & oa & nx & st & jk & hw & ef & rs & fn & nirep & no & ao0 & pad1 & pad2 & zr1
                       & zr2 & BS & _ & _ & _ & _ & _ & _ & _ & _ & _ & APTg).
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
    assert (IBB : In bi (GS.gz_blks g)).
    { pose proof (GSP.in_owned_in g bi bsi GIN) as H. unfold GSP.gz_owned in H.
      destruct (GS.gz_blks g); [destruct H| right; exact H]. }
    assert (OBB : In b (GS.gz_blks g)).
    { pose proof (GSP.in_owned_out g b os EO) as H. unfold GSP.gz_owned in H.
      destruct (GS.gz_blks g); [destruct H| right; exact H]. }
     
    destruct (BR_DCALL_PRE mk L p g z ds b os q REP MDW SZ ES EO EQ AOEQ)
      as (ia & NI & kout & j2 & LK & DREP & DSK & CUR & NIE & OUTC & Q0 & OSZ & INA).
    destruct CUR as (_ & CAI & CNO & CAO).
    destruct (LBLK bi ki IBB LKi) as (IKi & KIP & KIS & KIB).
    destruct (LBLK b kout OBB LK) as (IKo & KOP & KOS & KOB).
    destruct (LBLK (GS.gz_self g) ks ltac:(left; reflexivity) Lks) as (IKs & KSP & KSS & KSB).
    pose proof (GZ_RHEAP_IMG st0 (LB ++ LBL) mk ks RHk IKs) as IMGs.
    pose proof (GZ_RHEAP_IMG st0 (LB ++ LBL) mk kout RHk IKo) as IMGo.
    assert (NEio : bi <> b) by exact (comp_in_ne_out g bi bsi b os ND GIN EO).
    assert (GAPio : blk_addr ki + blk_size ki < blk_addr kout \/ blk_addr kout + blk_size kout < blk_addr ki).
    { apply (GZ_RHEAP_GAP st0 (LB ++ LBL) mk ki kout RHk IKi IKo).
      intros E. exact (NEio (INJ bi b ki kout IBB OBB LKi LK E)). }
    assert (ZL : Prelim.zlength (WM.in_src g ext) = av) by (unfold Prelim.zlength; rewrite LBS; zlia).
    assert (QAO : q + ao <= blk_size kout) by (unfold WM.zlen in *; zlia).
     
    assert (NI0 : 0 <= ni) by (clear - NIR; lia).
    assert (EIN0 : av = 0 -> WM.in_src g ext = [])
      by (intros A0; destruct (WM.in_src g ext); [reflexivity| cbn in LBS; first [clear - LBS A0; lia| zlia]]).
    assert (HAS : ATOP < SP) by (clear - HATOP LOD; zlia).
    assert (SUBL : forall k', In k' LB -> In k' (LB ++ LBL)) by (intros k' Hk'; apply in_or_app; left; exact Hk').
    assert (INP : av <> 0 ->
              bytes_at DI.psegsS mk ni (map (Z_to_bv 8) (WM.in_src g ext)) /\ 0 < ni
              /\ (SP + -96 <= ni \/ ni + av <= lo)
              /\ (forall a, ni - 1 <= a < ni + av ->
                    ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm (p + 136) a
                    /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a)
              /\ (forall a, blk_addr kout + q - 1 <= a < blk_addr kout + q + ao -> ~ (ni - 1 <= a < ni + av))
              /\ ni + av < 2^63).
    { intros AN.
      destruct (GS.gz_next_in g) as [q0|a0] eqn:NQ.
      -  
        destruct (CBUF q0 NQ) as (NIQ & Q0I & QIB).
        change (GS.gz_avail_in g) with av in QIB.
        split; [exact (INB q0 ltac:(first [exact NQ| reflexivity]) AN)|].
        split; [clear - NIQ KIP Q0I; lia|].
        split; [right; clear - NIQ QIB KIB HATOP; lia|].
        split.
        { intros a Ha. rewrite NIQ in Ha.
          exact (comp_inp_below st0 (LB ++ LBL) mk L p g z ds bi bsi ki q0 av GIH2 RHk BS ES GIN LKi Q0I
                   ltac:(clear - AVB; lia) QIB a Ha). }
        split.
        { intros a Ha Hi. rewrite NIQ in Hi.
          first [clear - Ha Hi GAPio QAO Q0 Q0I QIB AOB; destruct GAPio; lia| destruct GAPio; zlia]. }
        clear - NIQ QIB KIB HA1. lia.
      -  
        destruct (comp_cin_pos _ _ _ _ _ _ _ _ a0 CIN NQ AN) as (NIA & A0P & A0T & BY0 & CLX).
        change (GS.gz_avail_in g) with av in A0T, CLX.
        subst ni.
        assert (CL1 : forall x, a0 <= x < a0 + av -> rclientS LB SP x) by (intros x Hx; exact (proj1 (CLX x Hx))).
         
        assert (NBLK : forall d kd x, In d (GS.gz_blks g) -> L d = Some kd -> a0 <= x < a0 + av ->
                         ~ (blk_addr kd <= x < blk_addr kd + blk_size kd)).
        { intros d kd x Id Ld Hx. destruct (HIN d Id) as (kd' & Ld' & Ikd). rewrite Ld in Ld'. injection Ld' as <-.
          exact (comp_client_notlbl st0 LB LBL mk SP x kd RHk Ikd (CL1 x Hx) HAS). }
        assert (NOWN : forall d kd x, In d (GSP.gz_owned g) -> L d = Some kd -> a0 <= x < a0 + av ->
                         ~ (blk_addr kd <= x < blk_addr kd + blk_size kd))
          by (intros d kd x Id; exact (NBLK d kd x (comp_owned_blks g d Id))).
        assert (NSELF : ~ (blk_addr ks <= a0 < blk_addr ks + blk_size ks)).
        { apply (NBLK (GS.gz_self g) ks a0 ltac:(left; reflexivity) Lks). clear - AN AVB; lia. }
        assert (NF : forall x, a0 <= x < a0 + av -> ~ GSP.gzfp L p g x).
        { intros x Hx [Hp|(d & kd & Id & _ & Ld & Hr)].
          - apply (NBLK (GS.gz_self g) ks x ltac:(left; reflexivity) Lks Hx). clear - Hp Aks Nks; lia.
          - exact (NBLK d kd x Id Ld Hx Hr). }
        assert (HA0' : a0 <= a0 < a0 + av) by (clear - AN AVB; lia).
        split.
        { apply (bytes_at_agree DI.psegsS m0 mk a0 _ BY0). intros x Hx.
          rewrite length_map, LBS, Z2Nat.id in Hx by (clear - AVB; lia).
          destruct (CLX x Hx) as (H1 & H2 & H3).
          assert (H1' : rclientS (LB ++ LBL) SP x).
          { pose proof GZ_RCLIENT_MONO as MONO. unfold GC.GZ_RCLIENT_MONO in MONO.
            eapply MONO; [exact H1| lia|].
            intros (k & Ik & Hk). exists k. split; [apply in_or_app; left; exact Ik| exact Hk]. }
          refine (proj1 (GZ_RPRES_CLIENT (LB ++ LBL) SP (fun a => X a \/ GC.gz_xsys SYS_B sched_fp tp a) m0 mk x
                           RPk ltac:(clear - Hx A0P A0T; lia) H1' _)).
          intros [Hx'|Hx']; [exact (H3 Hx')| exact (H2 Hx')]. }
        split; [exact A0P|].
        split.
        { destruct (comp_client_run st0 (LB ++ LBL) LB mk SP a0 av RHk SUBL CL1 ltac:(clear - AN AVB; lia) HAS)
            as [H|H]; [left; clear - H; lia| right; clear - H HATOP; lia]. }
        split.
        { intros a Ha. destruct (Z.eq_dec a (a0 - 1)) as [->|Ne].
          - split.
            + intros FS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm in FS.
              match type of FS with context [Z.of_N ?s] => assert (E112 : Z.of_N s = 112) by reflexivity end.
              rewrite E112 in FS.
              apply (comp_client_below st0 (LB ++ LBL) LB mk SP a0 ks RHk SUBL IKs (CL1 a0 HA0') HAS NSELF).
              clear - FS Aks Nks; lia.
            + intros (d & kd & Hd & Ld & Hr).
              assert (Id : In d (GSP.gz_owned g)) by (apply GSP.in_owned_strm; rewrite ES; exact Hd).
              destruct (LBLK d kd (comp_owned_blks g d Id) Ld) as (IKd & _).
              exact (comp_client_below st0 (LB ++ LBL) LB mk SP a0 kd RHk SUBL IKd (CL1 a0 HA0') HAS
                       (NOWN d kd a0 Id Ld HA0') Hr).
          - exact (comp_nfp_strm mk L p g z ds a REP ES (NF a ltac:(clear - Ha Ne; lia))). }
        split.
        { intros a Ha Hi.
          pose proof (GSP.in_owned_out g b os EO) as OBO.
          destruct (Z.eq_dec a (a0 - 1)) as [->|Ne].
          - destruct (Z_le_gt_dec (blk_addr kout) (a0 - 1)) as [Hk|Hk].
            + apply (comp_client_below st0 (LB ++ LBL) LB mk SP a0 kout RHk SUBL IKo (CL1 a0 HA0') HAS
                       (NOWN b kout a0 OBO LK HA0')).
              clear - Hk Ha Q0 QAO AOB; lia.
            + apply (NOWN b kout a0 OBO LK HA0'). clear - Hk Ha Q0 QAO AOB; lia.
          - assert (Hx : a0 <= a < a0 + av) by (clear - Hi Ne; lia).
            destruct (Z_le_gt_dec (blk_addr kout) a) as [Hk|Hk].
            + apply (NOWN b kout a OBO LK Hx). clear - Hk Ha Q0 QAO AOB; lia.
            + apply (comp_client_above st0 (LB ++ LBL) LB mk SP a kout RHk SUBL IKo (CL1 a Hx) HAS
                       (NOWN b kout a OBO LK Hx)).
              clear - Hk Ha Q0; lia. }
        exact A0T. }
     
    pose proof (@KIT.gzk_pre_k rc DI.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 CD CT
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.ZD_STACK_P 0 96
                  m0 st0 d0 LB LBL ra (wz CW.COMP_1f0) sp tp fc0 lo B X st0 dk mk LBL fc) as CP1.
    specialize (CP1 ltac:(clear; lia) eq_refl
                  ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.ZD_STACK_P; clear; lia)
                  ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.ZD_STACK_P; clear - CD_GE; lia)
                  ltac:(clear - CT_GE; lia)
                  PRE0 RP XIN DS DC DA ltac:(replace (SP - 96) with (SP + -96) by (clear; lia); exact STk)
                  ltac:(unfold CW.COMP_1f0; rewrite unsigned_lit by (clear; lia); reflexivity)).
    replace (SP - 96) with (SP + -96) in CP1 by (clear; lia).
    pose proof CP1 as ((_ & _ & _ & _ & _ & (_ & STc & LODc & MIc & _ & _) & _ & _ & _ & _) &
                       (_ & HSP16c & HRAc & HFRMc & _ & HPRLc & _)).
     
    apply CW.comp_dcall1ec.
    eapply evt_cut.
    { destruct (Z.eq_dec av 0) as [A0|AN].
      2: {  
           destruct (INP AN) as (INB' & QP' & SPL & LOW & OUTW & TOP).
           apply (H_DEFL L mk F fc (wz CW.COMP_1f0) (wz (SP + -96)) gp tp x5 x6 x7 (wz p) (wz fl) x12 x13 x14 x15 x16
                    x17 (wz (p + 136)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                    lo (p + 136) fl ni (blk_addr kout + q) ao (WM.in_src g ext) z ds j2).
           - exact DREP.
           - exact DINV.
           - exact GH0.
           - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zd_pre.
             split; [exact MIc|]. split; [exact STc|].
             split; [clear - LODc USP; rewrite ?USP in *;
                     unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.ZD_STACK_P in *; zlia|].
             split; [exact HSP16c|]. split; [exact HRAc| exact HFRMc].
           - exact (BR_STK st0 (LB ++ LBL) mk L p g z ds lo (wz (SP + -96)) GIH2 RHk BS ES HATOP).
           - exact (GZ_PRELRO_IS mk HPRLc).
           - exact HATOP.
           - first [clear - IMGs Aks Nks; lia| zlia].
           - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zs_cursors.
             split; [| split; [| split]].
             + match goal with |- rw_cells _ _ ?a _ => replace a with (p + 136) by (cbn; zlia) end. exact C136.
             + rewrite ZL. exact CAI.
             + exact CNO.
             + exact CAO.
           - exact INB'.
           - exact BYT.
           - zlia.
           - exact OUTC.
           - first [clear - AOB; lia| zlia].
           - first [clear - IMGo Q0 QAO AOB; lia| zlia].
           - first [clear - KOP Q0; lia| zlia].
           - right. first [clear - KOB QAO HATOP; lia| zlia].
           - match goal with |- ?a <= fl <= ?c => change a with 0; change c with 5 end. exact FLR.
           - intros _. exact QP'.
           - exact NI0.
           - rewrite ZL, USP. exact SPL.
           - intros a Ha. rewrite ZL in Ha. exact (LOW a Ha).
           - intros a Ha.
             destruct (BR_OUTP st0 (LB ++ LBL) mk L p g z ds b os kout q ao GIH2 RHk BS ES EO LK Q0 ltac:(zlia) QAO a
                         Ha) as (H1 & H2).
             split; [exact H1| split; [exact H2|]]. rewrite ZL. exact (OUTW a Ha).
           - rewrite USP. zlia.
           - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.ZSTRM_SIZE. zlia.
           - rewrite ZL. exact TOP.
           - zlia. }
      

      assert (INP0 : (SP + -96 <= ni \/ ni <= lo)
                     /\ (forall a, ni - 1 <= a < ni ->
                           ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm (p + 136) a
                           /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a)
                     /\ (forall a, blk_addr kout + q - 1 <= a < blk_addr kout + q + ao -> ~ (ni - 1 <= a < ni))
                     /\ ni < 2^63).
      { assert (NQx : exists v, GS.gz_next_in g = v) by (eexists; reflexivity).
        destruct NQx as (v & NQ). destruct v as [q0|a0].
        -  
          destruct (CBUF q0 NQ) as (NIQ & Q0I & QIB). change (GS.gz_avail_in g) with av in QIB.
          split; [right; clear - NIQ QIB KIB HATOP A0; lia|].
          split.
          { intros a Ha.
            exact (comp_inp_below st0 (LB ++ LBL) mk L p g z ds bi bsi ki q0 av GIH2 RHk BS ES GIN LKi Q0I
                     ltac:(clear - AVB; lia) QIB a ltac:(clear - Ha NIQ A0; lia)). }
          split.
          { intros a Ha Hi.
            first [clear - Ha Hi GAPio QAO Q0 Q0I QIB AOB NIQ A0; destruct GAPio; lia| destruct GAPio; zlia]. }
          clear - NIQ QIB KIB HA1 A0. lia.
        -  
          destruct (CIN a0 NQ) as (NM & CASE & _).
          destruct CASE as [(Aa & AVz)|(A0w & Ww & (P1 & P2) & WA & AW & AT & NIA & CL)].
          +  
            assert (NI00 : ni = 0).
            { rewrite Aa, Z.mod_0_l in NM by lia. rewrite Z.mod_small in NM by lia. exact NM. }
            split; [right; clear - NI00 HATOP HA0; lia|].
            split.
            { intros a Ha. exact (comp_inp_neg st0 (LB ++ LBL) mk L p g z ds GIH2 RHk BS ES a ltac:(clear - Ha NI00; lia)). }
            split; [intros a Ha Hi; clear - Ha Hi NI00 KOP Q0; lia|].
            clear - NI00; lia.
          + 

            change (GS.gz_avail_in g) with av in WA, AT.
            rewrite A0 in WA, AT. rewrite Z.add_0_r in WA, AT.
            assert (CL1 : forall x, A0w <= x < A0w + (Ww - A0w) -> rclientS LB SP x)
              by (intros x Hx; exact (proj1 (CL x ltac:(clear - Hx; lia)))).
             
            assert (NBLK : forall d kd y, In d (GS.gz_blks g) -> L d = Some kd -> A0w <= y < Ww ->
                             ~ (blk_addr kd <= y < blk_addr kd + blk_size kd)).
            { intros d kd y Id Ld Hy. destruct (HIN d Id) as (kd' & Ld' & Ikd). rewrite Ld in Ld'. injection Ld' as <-.
              exact (comp_client_notlbl st0 LB LBL mk SP y kd RHk Ikd (proj1 (CL y Hy)) HAS). }
             
            assert (NLBL : forall d kd, In d (GS.gz_blks g) -> L d = Some kd ->
                             ~ (blk_addr kd <= a0 - 1 < blk_addr kd + blk_size kd)).
            { intros d kd Id Ld. destruct (Z.eq_dec A0w a0) as [E|Ne].
              - subst A0w. assert (HA : a0 <= a0 < Ww) by (clear - AW; lia).
                destruct (LBLK d kd Id Ld) as (IKd & _).
                exact (comp_client_below st0 (LB ++ LBL) LB mk SP a0 kd RHk SUBL IKd (proj1 (CL a0 HA)) HAS
                         (NBLK d kd a0 Id Ld HA)).
              - assert (HB : A0w <= a0 - 1 < Ww) by (clear - Ne P2 WA; lia).
                exact (NBLK d kd (a0 - 1) Id Ld HB). }
             
            assert (NOB : a0 <> blk_addr kout).
            { intros E. destruct (Z.eq_dec A0w a0) as [E'|Ne].
              - assert (HA : A0w <= a0 < Ww) by (clear - E' AW; lia).
                apply (NBLK b kout a0 OBB LK HA). clear - E Q0 QAO AOB; lia.
              - assert (HB : A0w <= a0 - 1 < Ww) by (clear - Ne P2 WA; lia).
                apply (comp_client_above st0 (LB ++ LBL) LB mk SP (a0 - 1) kout RHk SUBL IKo (proj1 (CL (a0 - 1) HB))
                         HAS (NBLK b kout (a0 - 1) OBB LK HB)).
                clear - E; lia. }
            split.
            { destruct (comp_client_run st0 (LB ++ LBL) LB mk SP A0w (Ww - A0w) RHk SUBL CL1
                          ltac:(clear - AW; lia) HAS) as [H|H];
                [left; clear - H P2 NIA; lia| right; clear - H HATOP NIA WA; lia]. }
            split.
            { intros a Ha. assert (EA : a = a0 - 1) by (clear - Ha NIA; lia). subst a. split.
              - intros FS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm in FS.
                match type of FS with context [Z.of_N ?s] => assert (E112 : Z.of_N s = 112) by reflexivity end.
                rewrite E112 in FS.
                apply (NLBL (GS.gz_self g) ks ltac:(left; reflexivity) Lks). clear - FS Aks Nks; lia.
              - intros (d & kd & Hd & Ld & Hr).
                assert (Id : In d (GSP.gz_owned g)) by (apply GSP.in_owned_strm; rewrite ES; exact Hd).
                exact (NLBL d kd (comp_owned_blks g d Id) Ld Hr). }
            split.
            { intros a Ha Hi. assert (EA : a = a0 - 1) by (clear - Hi NIA; lia). subst a.
              destruct (Z_le_gt_dec (blk_addr kout) (a0 - 1)) as [Hk|Hk].
              - apply (NLBL b kout OBB LK). clear - Hk Ha Q0 QAO AOB; lia.
              - apply NOB. clear - Hk Ha Q0; lia. }
            clear - AT NIA. lia. }
      destruct INP0 as (SPL0 & LOW0 & OUTW0 & TOP0).
      rewrite (EIN0 A0).
      apply (H_DEFL L mk F fc (wz CW.COMP_1f0) (wz (SP + -96)) gp tp x5 x6 x7 (wz p) (wz fl) x12 x13 x14 x15 x16 x17
               (wz (p + 136)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
               lo (p + 136) fl ni (blk_addr kout + q) ao [] z ds j2).
      - exact DREP.
      - exact DINV.
      - exact GH0.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zd_pre.
        split; [exact MIc|]. split; [exact STc|].
        split; [clear - LODc USP; rewrite ?USP in *;
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.ZD_STACK_P in *; zlia|].
        split; [exact HSP16c|]. split; [exact HRAc| exact HFRMc].
      - exact (BR_STK st0 (LB ++ LBL) mk L p g z ds lo (wz (SP + -96)) GIH2 RHk BS ES HATOP).
      - exact (GZ_PRELRO_IS mk HPRLc).
      - exact HATOP.
      - first [clear - IMGs Aks Nks; lia| zlia].
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zs_cursors.
        split; [| split; [| split]].
        + match goal with |- rw_cells _ _ ?a _ => replace a with (p + 136) by (cbn; zlia) end. exact C136.
        + change (Prelim.zlength (@nil Z)) with 0.
          first [rewrite A0 in CAI| rewrite (A0 : GS.gz_avail_in g = 0) in CAI]. exact CAI.
        + exact CNO.
        + exact CAO.
      - apply LM.bytes_at_nil. first [clear - NIR; lia| zlia].
      - constructor.
      - change (Prelim.zlength (@nil Z)) with 0. lia.
      - exact OUTC.
      - first [clear - AOB; lia| zlia].
      - first [clear - IMGo Q0 QAO AOB; lia| zlia].
      - first [clear - KOP Q0; lia| zlia].
      - right. first [clear - KOB QAO HATOP; lia| zlia].
      - match goal with |- ?a <= fl <= ?c => change a with 0; change c with 5 end. exact FLR.
      - intros H. exfalso. apply H. reflexivity.
      - exact NI0.
      - change (Prelim.zlength (@nil Z)) with 0. rewrite USP, Z.add_0_r. exact SPL0.
      - intros a Ha. change (Prelim.zlength (@nil Z)) with 0 in Ha. rewrite Z.add_0_r in Ha. exact (LOW0 a Ha).
      - intros a Ha.
        destruct (BR_OUTP st0 (LB ++ LBL) mk L p g z ds b os kout q ao GIH2 RHk BS ES EO LK Q0 ltac:(zlia) QAO a
                    Ha) as (H1 & H2).
        split; [exact H1| split; [exact H2|]]. change (Prelim.zlength (@nil Z)) with 0. rewrite Z.add_0_r.
        exact (OUTW0 a Ha).
      - rewrite USP. zlia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.ZSTRM_SIZE. zlia.
      - change (Prelim.zlength (@nil Z)) with 0. rewrite Z.add_0_r. exact TOP0.
      - zlia. }
     
    intros ms' POST. revert POST.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds
                (ZIface.mkZCall (WM.in_src g ext) ao z) fl) as [ds' zr] eqn:DG.
    intros POST.
    destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc' & m' & EMS & FRM' & RCR &
                      MU & WMm & MI' & ST' & (DREP' & CUR' & (junk' & OUT') & C0 & OL & OB)).
    subst ms'.
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [unfold CW.COMP_1f0; zlia| reflexivity]) end.
    rewrite USP in MU, ST'.
    rewrite ZL in CUR', C0.
    destruct (DKEEP ds' zr ltac:(first [exact DG| reflexivity])) as (DBLKS & DSK').
     
    set (W := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.strm_ivls L (p + 136) ds
                ++ [(blk_addr kout + q, blk_addr kout + q + ao)]) in MU.
    assert (OUTS : forall a, ~ (lo <= a < SP + -96) -> ~ (X a /\ GC.gz_in_blks (LB ++ LBL) a) ->
                     FR.outside (W ++ [(lo, SP + -96)]) a).
    { intros a Hs Hx. apply comp_outside_app; [apply comp_outside_app|].
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.strm_ivls. cbn [FR.outside]. split.
        + intros Hp. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.ZSTRM_SIZE in Hp.
          apply Hx. split; [apply XSB; first [clear - Hp; lia| zlia]| apply XIN, XSB; first [clear - Hp; lia| zlia]].
        + apply comp_outside_blk_ivls. intros d kd Hd Ld Hr. apply Hx.
          assert (Id : In d (GSP.gz_owned g)) by (apply GSP.in_owned_strm; rewrite ES; exact Hd).
          assert (NId : forall s0, GS.gz_in g <> Some (d, s0))
            by (intros s0 E0; apply (comp_in_notin_strm g d s0 ND E0); rewrite ES; exact Hd).
          split; [exact (XOWN d kd a Id NId Ld Hr)| apply XIN; exact (XOWN d kd a Id NId Ld Hr)].
      - cbn [FR.outside]. split; [| exact I]. intros Ho. apply Hx.
        pose proof (GSP.in_owned_out g b os EO) as OBO.
        assert (NOb : forall s0, GS.gz_in g <> Some (b, s0))
          by (intros s0 E0; exact (comp_in_ne_out g b s0 b os ND E0 EO eq_refl)).
        assert (HoK : blk_addr kout <= a < blk_addr kout + blk_size kout) by first [clear - Ho Q0 QAO; lia| zlia].
        split; [exact (XOWN b kout a OBO NOb LK HoK)| apply XIN; exact (XOWN b kout a OBO NOb LK HoK)].
      - cbn [FR.outside]. split; [| exact I]. exact Hs. }
    assert (LSTD : forall a, GC.gz_in_blks (LB ++ LBL) a -> a < ATOP).
    { intros a (k & Ik & Rk). pose proof (proj2 (proj2 (GZ_RHEAP_BELOW st0 (LB ++ LBL) mk k RHk Ik))) as KB.
      first [clear - Rk KB; lia| zlia]. }
    assert (AGm : forall a, 0 <= a < 2^64 -> ~ (lo <= a < SP + -96) -> ~ (X a /\ GC.gz_in_blks (LB ++ LBL) a) ->
                    m' (wa a) = mk (wa a)).
    { intros a Ha Hs Hx. apply MU. rewrite (LM.wa_unsigned a) by (clear - Ha; lia). exact (OUTS a Hs Hx). }
     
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
     
    destruct (BR_DWIN st0 (LB ++ LBL) mk L p g z ds b os kout q ao lo (SP + -96) GIH2 RHk APTg BS ES EO LK Q0
                ltac:(first [clear - AOB; lia| zlia]) QAO HATOP) as (DJS & DJP & DJI & DJM & DJO).
    destruct CUR' as (CNI' & CAI' & CNO' & CAO').
    assert (C136' : rw_cells DI.psegsS m' (p + 136) [C8 (wz (ni + ZIface.zr_consumed zr))]).
    { match type of CNI' with rw_cells _ _ ?a _ => replace (p + 136) with a by (cbn; zlia) end. exact CNI'. }
    assert (C144' : rw_cells DI.psegsS m' (p + 144) [C4 (wz (av - ZIface.zr_consumed zr))]).
    { match type of CAI' with rw_cells _ _ ?a _ => replace (p + 144) with a by (cbn; zlia) end. exact CAI'. }
    assert (C160' : rw_cells DI.psegsS m' (p + 160) [C8 (wz (blk_addr kout + q + WM.zlen (ZIface.zr_output zr)))]).
    { match type of CNO' with rw_cells _ _ ?a _ => replace (p + 160) with a by (cbn; zlia) end. exact CNO'. }
    assert (C168' : rw_cells DI.psegsS m' (p + 168) [C4 (wz (ao - WM.zlen (ZIface.zr_output zr)))]).
    { match type of CAO' with rw_cells _ _ ?a _ => replace (p + 168) with a by (cbn; zlia) end. exact CAO'. }
    assert (MU2 : FR.munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.strm_ivls L (p + 136) ds
                              ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, SP + -96)]) mk m').
    { unfold W in MU. rewrite <- app_assoc in MU. exact MU. }
    pose proof (BR_DUPD mk m' L p g z ds (ZIface.zr_strm zr) ds' (ZIface.zr_output zr) (ZIface.zr_consumed zr)
                  b os q kout _ (ni + ZIface.zr_consumed zr) junk'
                  REP MDW SZ ES EO EQ AOEQ LK C0 OL OB DBLKS DSK' MU2 WMm
                  ltac:(first [clear - IMGs Aks Nks; lia| zlia]) DJS DJP DJI DJM DJO DREP'
                  C136' C144' C160' C168') as REP'.
    specialize (REP' ltac:(intros AC; exists bi, bsi, ki; split; [exact GIN| split; [exact LKi|]];
                           assert (AVN : av <> 0) by (clear - AC C0; lia);
                           destruct (GS.gz_next_in g) as [q0|a0] eqn:NQ; cbn [WM.ptr_add GSP.gz_ptr_val];
                           [destruct (CBUF q0 NQ) as (NIQ & _ & _); rewrite NIQ; first [reflexivity| ring| zlia]|
                            destruct (comp_cin_pos _ _ _ _ _ _ _ _ a0 CIN NQ AVN) as (NIA & _); rewrite NIA;
                            first [reflexivity| ring| zlia]])).
    specialize (REP' OUT').
    exact (K ds' zr m' fc' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ltac:(first [exact DG| reflexivity]) RCR C0 OL OB
             RPf FR' ST' WMm REP' C136'
             C168'  ).
  Qed.

End GzCompPaths_1.
