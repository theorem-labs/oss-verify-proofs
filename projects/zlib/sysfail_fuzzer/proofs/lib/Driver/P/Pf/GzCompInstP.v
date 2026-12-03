(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem RunConst FP Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg GzOpenS TrampSysStmt StrErrorStmt GzCallP GzStateP
  GzDpostSeqP GzDeflCallS GzBmapLawsP GzRheapGapP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC GzReadFrameP GzRheapRoP GzBmapLawsInstP
  GzDeflBridgeP GzDrstBridgeP GzRheapApart GzRheapApartP GzRheapApartS GzRheapApartSP F_tramp_sys_write F_strerror
  RF_mallocE RF_freeE RMalloc_iface ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzErrorSpecDP GzDeflCallPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdLib3DP ZdC1P ZdRdiProjP ZdRdiBsP ZdPblSmallP ZdLib2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck Require CkLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRdiDeflU ZdRdiPostTPU ZdRdiRkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiPostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require SnprintfDynSL_proof strlen_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Module GO := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzOpenS.
Module TS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.
Module SE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.StrErrorStmt.
Module AP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.
Module DI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.
Module GD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzDeflCallS.
Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.
Module GSP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.
Module GS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.
Module WM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.
Module FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.
Module LM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.
Module CC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.
Module GRC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.

Section GzCompInstP.
  Context {rc : runConstT}.

   
  Lemma inst_rheap_below : @GC.GZ_RHEAP_BELOW rc CC.gzc_RHEAP.
  Proof. exact CC.gzc_rheap_below. Qed.
  Lemma inst_rheap_frame : @GC.GZ_RHEAP_FRAME rc DI.psegsS CC.gzc_RHEAP.
  Proof. exact CC.gzc_rheap_frame. Qed.
  Lemma inst_rauxv_frame : @GC.GZ_RAUXV_FRAME rc DI.psegsS CC.gzc_rauxv_ok.
  Proof. exact CC.gzc_rauxv_frame. Qed.
  Lemma inst_sched_frame : GC.GZ_SCHED_FRAME DI.psegsS CC.gzc_sched_rep CC.gzc_sched_fp.
  Proof. exact CC.gzc_sched_frame. Qed.
  Lemma inst_sched_below : @GC.GZ_SCHED_BELOW rc CC.gzc_sched_fp.
  Proof. exact CC.gzc_sched_below. Qed.
  Lemma inst_rpres_stk : @GC.GZ_RPRES_STK rc DI.psegsS CC.gzc_rpres.
  Proof. exact CC.gzc_rpres_stk. Qed.
  Lemma inst_rpres_weaken : GzDpostSeqP.GZ_RPRES_WEAKEN CC.gzc_rpres.
  Proof. exact CC.gzc_rpres_weaken. Qed.
  Lemma inst_prelro_frame : @GC.GZ_PRELRO_FRAME rc DI.psegsS CC.gzc_prelro0.
  Proof. exact CC.gzc_prelro_frame. Qed.
  Lemma inst_rpres_trans : GzDpostSeqP.GZ_RPRES_TRANS CC.gzc_rpres.
  Proof. exact CC.gzc_rpres_trans. Qed.
  Lemma inst_rpres_list : GzDpostSeqP.GZ_RPRES_LIST CC.gzc_rpres.
  Proof. exact CC.gzc_rpres_list. Qed.
  Lemma inst_rpres_client : GC.GZ_RPRES_CLIENT DI.psegsS CC.gzc_rpres CC.gzc_rclient.
  Proof. exact CC.gzc_rpres_client. Qed.
  Lemma inst_rclient_above : GC.GZ_RCLIENT_ABOVE CC.gzc_rclient.
  Proof. exact CC.gzc_rclient_above. Qed.
  Lemma inst_gz_rclient_mono : GC.GZ_RCLIENT_MONO CC.gzc_rclient.
  Proof. exact CC.gzc_rclient_mono. Qed.
  Lemma inst_prelro_rpres : GC.GZ_PRELRO_RPRES CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_sched_fp CC.gzc_RATP CC.gzc_prelro0.
  Proof. exact CC.gzc_prelro_rpres. Qed.
  Lemma inst_tls_client : GC.GZ_TLS_CLIENT CC.gzc_SYS_B CC.gzc_sched_fp CC.gzc_RATP CC.gzc_rclient.
  Proof. exact CC.gzc_tls_client. Qed.
  Lemma inst_rpres_blk : GC.GZ_RPRES_BLK DI.psegsS CC.gzc_rpres.
  Proof. exact CC.gzc_rpres_blk. Qed.
  Lemma inst_heap_apart_xsys : GC.GZ_HEAP_APART_XSYS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_sched_fp CC.gzc_RATP.
  Proof. exact CC.gzc_heap_apart_xsys. Qed.
  Lemma inst_rheap_disj : @GC.GZ_RHEAP_DISJ CC.gzc_RHEAP.
  Proof. exact CC.gzc_rheap_disj. Qed.
  Lemma inst_rheap_tsys : GC.GZ_RHEAP_TSYS DI.psegsS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_RATP.
  Proof. exact CC.gzc_rheap_tsys. Qed.
  Lemma inst_rauxv_tsys : GC.GZ_RAUXV_TSYS DI.psegsS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rauxv_ok CC.gzc_RATP.
  Proof. exact CC.gzc_rauxv_tsys. Qed.
  Lemma inst_rpres_x : @GC.GZ_RPRES_X rc DI.psegsS CC.gzc_rpres.
  Proof. exact CC.gzc_rpres_x. Qed.
  Lemma inst_sched_apart_tsys : GC.GZ_SCHED_APART_TSYS CC.gzc_SYS_B CC.gzc_sched_fp CC.gzc_RATP.
  Proof. exact CC.gzc_sched_apart_tsys. Qed.
  Lemma inst_sched_dstate : GC.GZ_SCHED_DSTATE CC.gzc_sched_rep.
  Proof. exact CC.gzc_sched_dstate. Qed.
  Lemma inst_tsys_below : @GC.GZ_TSYS_BELOW rc CC.gzc_SYS_B CC.gzc_RATP.
  Proof. exact CC.gzc_tsys_below. Qed.
  Lemma inst_rheap_pos : GC.GZ_RHEAP_POS CC.gzc_RHEAP.
  Proof. exact CC.gzc_rheap_pos. Qed.
  Lemma inst_bmap_keep : GC.GZ_BMAP_KEEP CC.gzc_lbl_rel CC.gzc_bmap.
  Proof. exact CC.gzc_bmap_keep. Qed.

   
  Lemma inst_fdh : GSP.GZ_DEFREP_HEAP_FRAME DI.psegsS GRC.gz_defrepC.
  Proof. exact GzReadFrameP.gz_defrepC_heap_frame. Qed.
  Lemma inst_fih : GSP.GZ_INFREP_HEAP_FRAME DI.psegsS GRC.gz_infrepC.
  Proof. exact GzReadFrameP.gz_infrepC_heap_frame. Qed.
  Lemma inst_bmap_in : GC.BMAP_IN CC.gzc_bmap.
  Proof. exact LibBlkMap.bmap_In. Qed.
  Lemma inst_tls_below : @GC.GZ_TLS_BELOW rc CC.gzc_RATP.
  Proof. exact GzRpresLawsP.gz_tls_belowP. Qed.
  Lemma inst_rheap_tls : GC.GZ_RHEAP_TLS CC.gzc_RHEAP CC.gzc_RATP.
  Proof. exact GzRpresLawsP.gz_rheap_tls_P. Qed.
  Lemma inst_h_write : TS.tramp_sys_write_stmt DI.psegsS CC.gzc_SYS_B AP.f_tramp_sys_write.
  Proof. exact F_tramp_sys_write.tramp_sys_write_spec. Qed.
  Lemma inst_h_strerr : SE.strerror_stmt.
  Proof. exact F_strerror.strerror_spec. Qed.
  Lemma inst_rheap_not_ro : forall (st : PState) (LB : list block) (m : mem) (a : Z),
    CC.gzc_RHEAP st LB m -> GC.gz_in_blks LB a -> LM.ro_addr DI.psegsS (Z_to_bv 64 a) = false.
  Proof. exact GzRheapRoP.gzc_rheap_not_ro. Qed.
  Lemma inst_bmap_lookup : GzBmapLawsP.GZ_BMAP_LOOKUP CC.gzc_lbl_rel CC.gzc_bmap.
  Proof. exact GzBmapLawsInstP.bmap_lookup_inst. Qed.
  Lemma inst_rheap_nodup : GzBmapLawsP.GZ_RHEAP_NODUP CC.gzc_RHEAP.
  Proof. exact GzBmapLawsInstP.rheap_nodup_P. Qed.
  

  Definition inst_h_defl_of := @GzDeflCallPf.gz_deflate_stmtP_ok.
  Definition inst_h_drst_of := @GzDeflCallPf.gz_deflateReset_stmtP_ok.
   
  Lemma inst_h_defl : GD.gz_deflate_stmtP GRC.gz_defrepC.
  Proof.
    exact (@inst_h_defl_of rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLib3DP.SAFEP3
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLib3DP.DRGP3
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdC1P.dfacts0_zcP
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRdiProjP.mi0_zcP
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdRdiBsP.bslibv0_zcP
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdPblSmallP.pbl_small0_ZcP)
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiDeflU.rdi_deflate_ok).
  Qed.
  

  Lemma inst_h_drst : GD.gz_deflateReset_stmtP GRC.gz_defrepC.
  Proof.
    exact (@inst_h_drst_of rc
             (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiPostTPU.rdi_tune
               (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiPostU.rdi_sethdr
                 (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiRkU.rdi_resetkeep
                   (conj OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiRkU.rdi_reset
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdRdiPostTPU.rdi_prime))))
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd.ZdLib2DP.deq_reset14_okP
             (fun F fc => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Ck.CkLibP.ck_libP)).
  Qed.
  Lemma inst_rheap_gap : GzRheapGapP.GZ_RHEAP_GAP CC.gzc_RHEAP.
  Proof. exact GzRheapGapP.GZ_RHEAP_GAP_P. Qed.

   
  Lemma inst_h_err : forall (str_out : Z -> Z -> Prop) (D : Z), 8240 <= D ->
    @GO.gz_error_spec_s_stmtD rc DI.psegsS CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_sched_rep
      CC.gzc_sched_fp CC.gzc_rauxv_ok str_out CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient AP.f_gz_error CC.gzc_bmap
      GRC.gz_defrepC GRC.gz_infrepC D.
  Proof.
    intros str_out D HD.
    exact (GzErrorSpecDP.gz_error_spec_s_stmtD_P strlen_spec_r2_proof.strlen_spec_r2 RF_mallocE.rmalloc_spec_e
             SnprintfDynSL_proof.snprintf_dyn_proofSL RF_freeE.rfree_spec_e str_out D HD).
  Qed.
   
  Lemma inst_gzerr_depth : forall CD, 16480 <= CD -> 0 <= 8240 /\ 8240 + 96 <= CD.
  Proof. intros CD H. lia. Qed.
   
  Lemma inst_str_out_ro : forall (F : ArmStmtS.actxS) (LA : list block) (a n : Z), 0 <= n ->
    (forall x, a <= x < a + n -> LM.ro_addr DI.psegsS (Z_to_bv 64 x) = true) -> CC.gzc_str_out F LA a n.
  Proof.
    intros F LA a n N0 RO. unfold ArmStmtS.str_out. split; [exact N0|].
    intros x Hx. right; right; right. exact (RO x Hx).
  Qed.

   
  Lemma inst_br_dcall_pre : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q : Z),
    GSP.gzrep DI.psegsS GRC.gz_defrepC GRC.gz_infrepC m L p g ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) ->
    GS.gz_next_out g = GS.GpBuf q -> GS.gz_avail_out g = WM.zlen os - q ->
    exists ia NI kout j2,
      L b = Some kout /\ GRC.gz_defrepC m L (p + 136) z ds
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zs_cursors m (p + 136) NI (GS.gz_avail_in g)
           (blk_addr kout + q) (GS.gz_avail_out g)
      /\ (GS.gz_avail_in g <> 0 -> NI = GSP.gz_ptr_val ia (GS.gz_next_in g))
      /\ rw_cells DI.psegsS m (blk_addr kout + q) [CB (Z.to_nat (GS.gz_avail_out g)) j2]
      /\ 0 <= q /\ WM.zlen os <= blk_size kout
      /\ (forall bi si, GS.gz_in g = Some (bi, si) -> exists ki, L bi = Some ki /\ blk_addr ki = ia).
  Proof. exact GzDeflBridgeP.gzrep_dcall_pre_d. Qed.

  Lemma inst_br_dupd : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (z' : ZIface.zstrm) (ds' : DeflateState.deflate_state) (o : list Z) (c : Z)
      (b : N) (os : list Z) (q : Z) (kout : block) (W : list (Z * Z)) (NI : Z) (junk' : list byte),
    GSP.gzrep DI.psegsS GRC.gz_defrepC GRC.gz_infrepC m L p g ->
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
    GRC.gz_defrepC m' L (p + 136) z' ds' ->
    rw_cells DI.psegsS m' (p + 136) [C8 (wz NI)] ->
    rw_cells DI.psegsS m' (p + 144) [C4 (wz (GS.gz_avail_in g - c))] ->
    rw_cells DI.psegsS m' (p + 160) [C8 (wz (blk_addr kout + q + WM.zlen o))] ->
    rw_cells DI.psegsS m' (p + 168) [C4 (wz (GS.gz_avail_out g - WM.zlen o))] ->
    (GS.gz_avail_in g - c <> 0 -> exists bi si ki, GS.gz_in g = Some (bi, si) /\ L bi = Some ki
                                   /\ NI = GSP.gz_ptr_val (blk_addr ki) (WM.ptr_add (GS.gz_next_in g) c)) ->
    rw_cells DI.psegsS m' (blk_addr kout + q)
      [CB (length o) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes o);
       CB (Z.to_nat (GS.gz_avail_out g - WM.zlen o)) junk'] ->
    GSP.gzrep DI.psegsS GRC.gz_defrepC GRC.gz_infrepC m' L p (GzDeflBridgeP.gz_dupd g z' ds' o c).
  Proof. exact GzDeflBridgeP.gzrep_dupd_d. Qed.

  Lemma inst_br_dwin : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst)
      (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (kout : block) (q ao lo sp : Z),
    GSP.gz_in_heap L g LB -> CC.gzc_RHEAP st LB m -> GSP.gz_apart L g p -> GSP.blk_is L (GS.gz_self g) p 248 ->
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
  Proof. exact GzDeflBridgeP.gz_dwin_apart_d. Qed.

  Lemma inst_br_stk : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst)
      (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (lo : Z) (sp : word),
    GSP.gz_in_heap L g LB -> CC.gzc_RHEAP st LB m -> GSP.blk_is L (GS.gz_self g) p 248 -> GS.gz_strm g = GS.GzDef z ds ->
    ATOP <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.stk_apart L (p + 136) ds lo sp.
  Proof. exact GzDeflBridgeP.gz_stk_apart_d. Qed.

  Lemma inst_br_outp : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst)
      (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (kout : block) (q ao : Z),
    GSP.gz_in_heap L g LB -> CC.gzc_RHEAP st LB m -> GSP.blk_is L (GS.gz_self g) p 248 ->
    GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> L b = Some kout ->
    0 <= q -> 0 <= ao -> q + ao <= blk_size kout ->
    forall a, blk_addr kout + q - 1 <= a < blk_addr kout + q + ao ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm (p + 136) a
      /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a.
  Proof. exact GzDeflBridgeP.gz_outp_below_d. Qed.

  Lemma inst_br_drst : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (z' : ZIface.zstrm) (ds' : DeflateState.deflate_state) (W : list (Z * Z))
      (ni ai no ao : Z),
    GSP.gzrep DI.psegsS GRC.gz_defrepC GRC.gz_infrepC m L p g -> GS.gz_mode g = GS.GZ_WRITE -> GS.gz_strm g = GS.GzDef z ds ->
    GS.gz_def_blks ds' = GS.gz_def_blks ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds' ->
    FR.munch W m m' -> FR.wmono DI.psegsS m m' -> (p + 248 <= AP.img_lo \/ AP.img_hi <= p) ->
    FR.disjoint_from W p 136 ->
    (forall k, L (GS.gz_path_blk g) = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bi si k, GS.gz_in g = Some (bi, si) -> L bi = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bm sm k, GS.gz_msg g = GS.GzMsg bm sm -> L bm = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bo so k, GS.gz_out g = Some (bo, so) -> L bo = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zs_cursors m (p + 136) ni ai no ao ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zs_cursors m' (p + 136) ni ai no ao ->
    GRC.gz_defrepC m' L (p + 136) z' ds' ->
    GSP.gzrep DI.psegsS GRC.gz_defrepC GRC.gz_infrepC m' L p (GS.gz_set_strm (GS.GzDef z' ds') g).
  Proof. exact GzDrstBridgeP.gzrep_drst_d. Qed.

   
  Lemma inst_rheap_img : forall (st : PState) (LB : list block) (m : mem) (k : block), CC.gzc_RHEAP st LB m -> In k LB ->
    blk_addr k + blk_size k <= AP.img_lo \/ AP.img_hi <= blk_addr k.
  Proof. exact GzRheapApartP.gz_rheap_imgP. Qed.
  Lemma inst_prelro_is : forall m : mem, CC.gzc_prelro0 m -> ArmStmtS.prelro_cells0 m.
  Proof. intros m H. exact H. Qed.
  Lemma inst_rheap_img_s0 : forall (st : PState) (LB : list block) (m : mem) (k : block), CC.gzc_RHEAP st LB m -> In k LB ->
    blk_addr k + blk_size k <= AP.img_lo \/ AP.img_hi < blk_addr k.
  Proof. exact GzRheapApartSP.gz_rheap_img_SP. Qed.
  

  Lemma inst_rclient_img : forall (LB : list block) (sp a : Z), CC.gzc_rclient LB sp a ->
    sp <= a \/ (AP.img_lo < a < AP.img_hi) \/ GC.gz_in_blks LB a.
  Proof.
    intros LB sp a H0. unfold RMalloc_iface.rclient_addr in H0.
    destruct H0 as [H|[((H1 & H2) & _)|H]].
    - left. exact H.
    - right; left. split; [| exact H2].
      clear - H1. lia.
    - right; right. exact H.
  Qed.
End GzCompInstP.
