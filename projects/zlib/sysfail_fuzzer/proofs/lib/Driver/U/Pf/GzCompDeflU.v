(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem RunConst FP Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzStateS GzWrite_m GzErrorS GzRunFacts
  GzWriteRun StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunCPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzOpenS TrampSysStmt TrampSysStmtS
  StrErrorStmt GzCallP GzStateP GzDpostSeqP ZliftSKitP GzDeflCallS GzBmapLawsP GzStrKeptRoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS StrErrorStmtSU GzOpenSU ArmStmtSU GzRheapGapU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Gz_compWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GZ_ERRNO_NONNULL_lawSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzCompModelU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCompDirU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDeflCallSU LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRclientNotLblS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz GzHeader Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
Import ListNotations.
Open Scope Z_scope.

Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteS.
Module GO := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzOpenS.
Module GOU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzOpenSU.
Module TS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.
Module SEU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StrErrorStmtSU.
Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.
Module GSP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.
Module GS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.
Module WM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.
Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.
Module ZK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZliftSKitP.
Module WR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module KIT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitP.
Module CU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Gz_compWalkSU.
Module CD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzCompDirU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
Module FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.
Module LM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
Module DRA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.
Module SCP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCompDeflAU.
Module DA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzCompDeflAU.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Section GzCompDeflU.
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
   
  Variable D T : Z.
  Hypothesis HD_WRITE : 176 <= D.
  Hypothesis HT_ERR : GO.GZERROR_TICKS <= T.

  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis FDH : GSP.GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GSP.GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis GZ_RHEAP_FRAME : @GC.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GC.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GC.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_RPRES_STK : @GC.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis BMAP_IN : GC.BMAP_IN bmapS.
  Hypothesis GZ_PRELRO_FRAME : @GC.GZ_PRELRO_FRAME rc psegsUS prelro0S.
  Hypothesis TLSB0 : @GC.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GC.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis GZ_RPRES_BLK : GC.GZ_RPRES_BLK psegsUS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GC.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RHEAP_DISJ : @GC.GZ_RHEAP_DISJ RHEAP.
  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RHEAP_TSYS : GC.GZ_RHEAP_TSYS psegsUS SYS_B RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GC.GZ_RAUXV_TSYS psegsUS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : @GC.GZ_RPRES_X rc psegsUS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GC.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GC.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GC.GZ_TSYS_BELOW rc SYS_B RATPS.
  Hypothesis GZ_RHEAP_POS : GC.GZ_RHEAP_POS RHEAP.
   
  Hypothesis GZ_RHEAP_ALIGN : forall (st : PState) (LB : list block) (m : mem) (k : block),
    RHEAP st LB m -> In k LB -> blk_addr k mod 16 = 0.
  Hypothesis H_WRITE : TS.tramp_sys_write_stmt psegsUS SYS_B AddrUS.f_tramp_sys_write.
  Hypothesis H_STRERR : SEU.strerrorSU_stmt.

  #[local] Abbreviation cpre := (@GC.gz_call_pre rc psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GC.gz_call_post psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

   
  Variable str_out : Z -> Z -> Prop.
  Variable GZERROR_STACK_S : Z.
  Hypothesis GZERR_DEPTH : 0 <= GZERROR_STACK_S /\ GZERROR_STACK_S + 96 <= D.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> LM.ro_addr psegsUS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZ_RHEAP_NOT_RO : forall (st : PState) (LB : list block) (m : mem) (a : Z),
    RHEAP st LB m -> GC.gz_in_blks LB a -> LM.ro_addr psegsUS (Z_to_bv 64 a) = false.
  Hypothesis GZ_BMAP_KEEP : GC.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
   
  Hypothesis H_ERR : @GOU.gz_error_spec_sU_stmtD rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
   
  Hypothesis GZ_RHEAP_GAP : GzRheapGapU.GZ_RHEAP_GAP RHEAP.
   
  Hypothesis GZ_ERRNO_NONNULL : GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL RATPS.
  Hypothesis GZ_ERRNO_ALIGN : (bv_unsigned (Z_to_bv 64 RATPS) + -164) mod 4 = 0.
   
  Hypothesis GZ_RHEAP_IMG : forall (st : PState) (LB : list block) (m : mem) (k : block), RHEAP st LB m -> In k LB ->
    blk_addr k + blk_size k <= AddrUS.img_lo \/ AddrUS.img_hi <= blk_addr k.
   
  Hypothesis GZ_PRELRO_IS : forall m : mem,
    prelro0S m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.prelro_cells0 m.

   
  Let comp_listed_apart := @CD.comp_listed_apart SYS_B RHEAP sched_fp RATPS GZ_HEAP_APART_XSYS.
  Let comp_notx_apart := @CD.comp_notx_apart SYS_B sched_fp.
  Let comp_wnext_store := @CD.comp_wnext_store rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    D T HD_WRITE GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_WEAKEN GZ_RPRES_TRANS GZ_HEAP_APART_XSYS
    GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW.
  Let comp_hstore := @CD.comp_hstore rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    D T HD_WRITE GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS
    GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW.

   
  Hypothesis H_DEFL : @GzDeflCallSU.gz_deflate_stmtU rc gz_defrep.
  Hypothesis HD_DEFL : 96 + ZdStmtDU.ZD_STACK_U <= D.
  Hypothesis BR_DCALL_PRE : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q : Z),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) ->
    GS.gz_next_out g = GS.GpBuf q -> GS.gz_avail_out g = WM.zlen os - q ->
    exists ia NI kout j2,
      L b = Some kout /\ gz_defrep m L (p + 136) z ds
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zs_cursors m (p + 136) NI (GS.gz_avail_in g)
           (blk_addr kout + q) (GS.gz_avail_out g)
      /\ (GS.gz_avail_in g <> 0 -> NI = GSP.gz_ptr_val ia (GS.gz_next_in g))
      /\ rw_cells psegsUS m (blk_addr kout + q) [CB (Z.to_nat (GS.gz_avail_out g)) j2]
      /\ 0 <= q /\ WM.zlen os <= blk_size kout
      /\ (forall bi si, GS.gz_in g = Some (bi, si) -> exists ki, L bi = Some ki /\ blk_addr ki = ia).
  Hypothesis BR_DUPD : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (z' : ZIface.zstrm) (ds' : DeflateState.deflate_state) (o : list Z) (c : Z)
      (b : N) (os : list Z) (q : Z) (kout : block) (W : list (Z * Z)) (NI : Z) (junk' : list byte),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) ->
    GS.gz_next_out g = GS.GpBuf q -> GS.gz_avail_out g = WM.zlen os - q -> L b = Some kout ->
    0 <= c <= GS.gz_avail_in g -> WM.zlen o <= GS.gz_avail_out g -> Forall (fun x => 0 <= x < 256) o ->
    GS.gz_def_blks ds' = GS.gz_def_blks ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds' ->
    FR.munch W m m' -> FR.wmono psegsUS m m' -> (p + 248 <= AddrUS.img_lo \/ AddrUS.img_hi <= p) ->
    FR.disjoint_from W p 136 ->
    (forall k, L (GS.gz_path_blk g) = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bi si k, GS.gz_in g = Some (bi, si) -> L bi = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bm sm k, GS.gz_msg g = GS.GzMsg bm sm -> L bm = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    FR.disjoint_from W (blk_addr kout) q ->
    gz_defrep m' L (p + 136) z' ds' ->
    rw_cells psegsUS m' (p + 136) [C8 (wz NI)] ->
    rw_cells psegsUS m' (p + 144) [C4 (wz (GS.gz_avail_in g - c))] ->
    rw_cells psegsUS m' (p + 160) [C8 (wz (blk_addr kout + q + WM.zlen o))] ->
    rw_cells psegsUS m' (p + 168) [C4 (wz (GS.gz_avail_out g - WM.zlen o))] ->
    (GS.gz_avail_in g - c <> 0 -> exists bi si ki, GS.gz_in g = Some (bi, si) /\ L bi = Some ki
                                   /\ NI = GSP.gz_ptr_val (blk_addr ki) (WM.ptr_add (GS.gz_next_in g) c)) ->
    rw_cells psegsUS m' (blk_addr kout + q)
      [CB (length o) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes o);
       CB (Z.to_nat (GS.gz_avail_out g - WM.zlen o)) junk'] ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p (comp_dupd g z' ds' o c).
  Hypothesis BR_DWIN : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst)
      (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (kout : block) (q ao lo sp : Z),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.gz_apart L g p -> GSP.blk_is L (GS.gz_self g) p 248 ->
    GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> L b = Some kout ->
    0 <= q -> 0 <= ao -> q + ao <= blk_size kout -> ATOP <= lo ->
    FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                        ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) p 136
    /\ (forall k, L (GS.gz_path_blk g) = Some k ->
          FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                              ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr k) (blk_size k))
    /\ (forall bi si k, GS.gz_in g = Some (bi, si) -> L bi = Some k ->
          FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                              ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr k) (blk_size k))
    /\ (forall bm sm k, GS.gz_msg g = GS.GzMsg bm sm -> L bm = Some k ->
          FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                              ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr k) (blk_size k))
    /\ FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                           ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr kout) q.
  Hypothesis BR_STK : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst)
      (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (lo : Z) (sp : word),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.blk_is L (GS.gz_self g) p 248 -> GS.gz_strm g = GS.GzDef z ds ->
    ATOP <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.stk_apart L (p + 136) ds lo sp.
  Hypothesis BR_OUTP : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst)
      (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (kout : block) (q ao : Z),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.blk_is L (GS.gz_self g) p 248 ->
    GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> L b = Some kout ->
    0 <= q -> 0 <= ao -> q + ao <= blk_size kout ->
    forall a, blk_addr kout + q - 1 <= a < blk_addr kout + q + ao ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_strm (p + 136) a
      /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_blks L
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a.
  Let comp_in_notin_strm := CD.comp_in_notin_strm.
  Let comp_strm_in_blks := CD.comp_strm_in_blks.
  Let comp_inp_below := @CD.comp_inp_below RHEAP GZ_RHEAP_GAP.
  Let comp_in_ne_out := CD.comp_in_ne_out.
  Let comp_cell104 := @CD.comp_cell104 gz_defrep gz_infrep.
  Let comp_rfcells := @CD.comp_rfcells gz_defrep gz_infrep.
  Let comp_xown_fp := @CD.comp_xown_fp gz_defrep gz_infrep.
  Let comp_wcells := @CD.comp_wcells gz_defrep gz_infrep.
  Let comp_inb := @CD.comp_inb gz_defrep gz_infrep.
  Let comp_fields := @CD.comp_fields gz_defrep gz_infrep.
  Let comp_gzrep_wout := @CD.comp_gzrep_wout gz_defrep gz_infrep FDH FIH.
  Let comp_gzrep_bufr := @CD.comp_gzrep_bufr gz_defrep gz_infrep FDH FIH.
  Let cpre_fc := @CD.cpre_fc rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S.
  Let comp_gzfp_below_r := @CD.comp_gzfp_below_r rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW.
  Let comp_gzfp_listed_r := @CD.comp_gzfp_listed_r gz_defrep gz_infrep.
  Hypothesis GZ_RCLIENT_MONO : GC.GZ_RCLIENT_MONO rclientS.
  Hypothesis GZ_RCLIENT_SPLIT : GC.GZ_RCLIENT_SPLIT rclientS.
  Hypothesis GZ_RCLIENT_NOT_LBL :
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRclientNotLblS.GZ_RCLIENT_NOT_LBL rc RHEAP rclientS.

   
  Local Notation comp_wloopU := (@DA.comp_wloopU rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS D T HD_WRITE HT_ERR GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK GZ_RPRES_WEAKEN GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RPRES_BLK GZ_HEAP_APART_XSYS GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW H_WRITE GZ_ERRNO_NONNULL GZ_ERRNO_ALIGN).
  Local Notation comp_werr_preLU := (@DA.comp_werr_preLU rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS D T HD_WRITE HT_ERR GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_HEAP_APART_XSYS GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW H_STRERR GZ_ERRNO_NONNULL).
  Local Notation comp_strlist := (@DA.comp_strlist).
  Local Notation comp_nik3 := (@DA.comp_nik3).
  Local Notation comp_inroom := (@DA.comp_inroom SYS_B sched_fp rclientS).
  Local Notation comp_entry_gpat0 := (@DA.comp_entry_gpat0 SYS_B sched_fp rclientS).
  Local Notation comp_winv_at := (@DA.comp_winv_at).
  Local Notation comp_xfacts := (@DA.comp_xfacts SYS_B sched_fp rclientS).
  Local Notation comp_xfacts_trans := (@DA.comp_xfacts_trans SYS_B sched_fp rclientS).
  Local Notation comp_winv_at_na := (@DA.comp_winv_at_na RATPS).
  Local Notation comp_g2_winv_at := (@DA.comp_g2_winv_at RATPS).
  Local Notation comp_winv_at_dupd := (@DA.comp_winv_at_dupd RATPS).
  Local Notation comp_nik3_dupd := (@DA.comp_nik3_dupd RATPS).
  Local Notation comp_inroom_dupd := (@DA.comp_inroom_dupd SYS_B sched_fp RATPS rclientS).
  Local Notation comp_inroom_eq := (@DA.comp_inroom_eq SYS_B sched_fp rclientS).
  Local Notation comp_inroom_bytes := (@DA.comp_inroom_bytes SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS rclientS GZ_RPRES_CLIENT GZ_RCLIENT_MONO).
  Local Notation comp_ibk_trans := (@DA.comp_ibk_trans).
  Local Notation comp_ibk_eq := (@DA.comp_ibk_eq).
  Local Notation comp_ibk_ag := (@DA.comp_ibk_ag rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW).
  Local Notation comp_ibk_store := (@DA.comp_ibk_store rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW).
  Local Notation comp_winvx_wcm := (@DA.comp_winvx_wcm RATPS).
  Local Notation comp_dcall_stepU := (@DA.comp_dcall_stepU rc SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS gz_defrep gz_infrep D T HD_WRITE HT_ERR GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_HEAP_APART_XSYS GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW GZ_RHEAP_POS GZ_RHEAP_GAP GZ_RHEAP_IMG GZ_PRELRO_IS H_DEFL HD_DEFL BR_DCALL_PRE BR_DUPD BR_DWIN BR_STK BR_OUTP GZ_RCLIENT_SPLIT GZ_RCLIENT_NOT_LBL).

  

  Lemma comp_dl_woutU :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p ao : Z) (g : GS.gzst) (z : ZIface.zstrm)
           (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q : Z) (kout : block) (frame : list cell)
           (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 -> dk = ZK.zexit (ghost_of dk) d0 ->
      rw_cells psegsUS mk (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS mk lo (bv_unsigned sp + -96) ->
      GSP.gzrep psegsUS gz_defrep gz_infrep mk (Lof dk LBL) p g -> GSP.gz_in_heap (Lof dk LBL) g LBL ->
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
         rw_cells psegsUS m3 (bv_unsigned sp + -96) frame -> stk psegsUS m3 lo (bv_unsigned sp + -96) ->
         FR.wmono psegsUS mk m3 ->
         GSP.gzrep psegsUS gz_defrep gz_infrep m3 (Lof dk LBL) p (GS.gz_set_next xn (GS.gz_set_again ag g)) ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
            ~ (p + 8 <= a < p + 16) -> m3 (wa a) = mk (wa a)) ->
         evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) x9 y10 (wz ao) y12 y13 y14 y15 y16
                                y17 x18 y19 x20 (wz (2^31 - 1)) (wz (2^31)) x23 y24 y25 x26 x27 y28 y29 y30 y31)
                         F (wz CU.CP_208) fc None m3 (seg_rom psegsUS))) ->
      (forall (k : Z) (gh' : ZH.zgS) (m2 : mem) (d2 : DS)
              (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         0 <= k < wno g - wnx g ->
         WM.wr_out (ZH.hooksS ZHooksD.G0) (S (Z.to_nat (wno g - wnx g))) g (ghost_of dk) =
           Prog.MRet ((false, GS.gz_set_next (wnx g + k) (GS.gz_set_again 0 g)), gh') ->
         gh' = ghost_of d2 -> d2 = ZK.zexit (ghost_of d2) d0 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc B ->
         DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
         DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
         rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> stk psegsUS m2 lo (bv_unsigned sp + -96) ->
         FR.wmono psegsUS mk m2 ->
         GSP.gzrep psegsUS gz_defrep gz_infrep m2 (Lof dk LBL) p (GS.gz_set_next (wnx g + k) (GS.gz_set_again 0 g)) ->
         rw_cells psegsUS m2 (p + 76) [C4 (wz 0)] ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
            ~ (p + 8 <= a < p + 16) -> m2 (wa a) = mk (wa a)) ->
         evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) x9 (wz (-1)) y11 y12 y13 y14 y15
                                y16 y17 x18 (wz (bv_unsigned tp + -164)) x20 (wz (2^31 - 1)) (wz (2^31)) x23 x10
                                (wz (blk_addr kout + wno g)) x26 x27 y28 y29 y30 y31)
                         F (wz CU.CP_280) fc None m2 (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) x9 x10 (wz ao) x12 x13 x14 x15 x16
                             x17 x18 x19 x20 (wz (2^31 - 1)) (wz (2^31)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (wz CU.CP_17c) fc None mk (seg_rom psegsUS)).
  Proof.
    intros Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p ao g z ds b os q kout frame mk dk F
           x1 x5 x6 x7 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB DS DC DA DKE FR FRS STk REP GIH MD SZ DR ES EO LK EQ BO AOE AOR KOK KERR.
    assert (PRE : cpre D T m0 st0 d0 LB LBL ra sp tp fc lo B)
      by (eapply cpre_fc; [exact PRE0| exact RP]).
    pose proof PRE as ((HR0 & _ & _ & _ & HSPB & (SC0 & ST0 & LOD & MI0 & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof RP as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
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
     
    pose proof BS as (ks & Lks & Aks & Nks).
    destruct (HIN (GS.gz_self g) ltac:(left; reflexivity)) as (ks' & Lks' & Iks'). rewrite Lks in Lks'.
    injection Lks' as <-.
    assert (P0 : 0 < p).
    1: try clear Lks; try clear KAP; try clear APT; try clear BS; try clear zr2; try clear zr1; try clear pad2; try clear pad1; try clear ao0; try clear no; try clear ni; try clear fn; try clear rs; try clear ef; try clear hw; try clear jk; try clear st; try clear nx; try clear oa; try clear ia; try clear ma; try clear pa; try clear IKo; try clear Ik'; try clear OBB; try clear INJ; try clear HIN; try clear ND0; try clear RFD; try clear BYTm; try clear C168; try clear C160; try clear C76; try clear C28; try clear C8; try clear IDSk; try clear NDk; try clear XPk; try clear LSk; try clear SRk; try clear ECk; try clear SCk; try clear RPk; try clear LRk; try clear RAk; try clear STkk; try clear MIk; try clear HTP; try clear SAP; try clear MI0; try clear ST0; try clear SC0; try clear HR0; try clear PRE; try clear KERR; try clear KOK; try clear BO; try clear EQ; try clear LK; try clear EO; try clear ES; try clear SZ; try clear GIH; try clear REP; try clear L; try clear STk; try clear FR; try clear DKE; try clear DC; try clear XSB; try clear XIN; try clear RP; try clear PRE0; try clear x31; try clear x30; try clear x29; try clear x28; try clear x27; try clear x26; try clear x25; try clear x24; try clear x23; try clear x20; try clear x19; try clear x18; try clear x17; try clear x16; try clear x15; try clear x14; try clear x13; try clear x12; try clear x10; try clear x9; try clear x7; try clear x6; try clear x5; try clear x1; try clear F; try clear dk; try clear frame; try clear kout; try clear q; try clear os; try clear b; try clear ds; try clear z; try clear g; try clear ao; try clear p; try clear X; try clear B; try clear lo; try clear d0; try clear m0; try clear fc; try clear fc0; try clear tp; try clear gp; try clear sp; try clear ra; try clear Q.
    { pose proof (GZ_RHEAP_POS st0 (LB ++ LBL) mk ks RHk ltac:(apply in_or_app; right; exact Iks')) as POS. zlia. }
     
    assert (ENN : 0 < bv_unsigned tp + -164).
    { pose proof GZ_ERRNO_NONNULL as H. unfold GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL in H. rewrite <- HTP in H.
      clear - H. lia. }
    assert (EAL : (bv_unsigned tp + -164) mod 4 = 0) by (rewrite HTP; exact GZ_ERRNO_ALIGN).
     
    assert (AGF : forall m' : mem,
              (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
                 ~ (p + 8 <= a < p + 16) -> m' (wa a) = mk (wa a)) ->
              forall a, GSP.gzfp L p g a -> ~ (p + 8 <= a < p + 16) -> ~ (p + 76 <= a < p + 80) ->
                m' (wa a) = mk (wa a)).
    { intros m' AG a Ha H8 H76.
      pose proof (comp_gzfp_below_r st0 mk L LB LBL p g a RHk REP GIH Ha) as Hb.
      apply AG; [zlia| exact (comp_gzfp_listed_r mk L LB LBL p g a REP GIH Ha)| exact H76| exact H8]. }
    destruct (Z_lt_le_dec (wnx g) (wno g)) as [LT|GE].
    -  
      rewrite <- WNO in C160.
      apply (CU.cp_dw _ p (blk_addr kout + wno g) (blk_addr kout + GS.gz_next g) mk F fc);
        [exact P0| first [clear - PB HA1; lia| zlia]| first [clear - KA0 KAB HA1 NXR QOS OSK WNO; lia| zlia]|
         first [clear - KA0 KAB HA1 NXR QOS OSK; lia| zlia]| first [clear - LT WNX; lia| zlia]| exact C160| exact C8|].
      apply CD.comp_eloc_leaf.
      match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
        replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X)
          by (symmetry; apply ret_pc_even; [unfold CU.CP_194; zlia| reflexivity]) end.
      apply (CU.cp_dwe _ (bv_unsigned tp + -164) (blk_addr kout + GS.gz_next g) mk F fc);
        [clear - ENN TPRg; lia| exact EAL|].
      eapply (comp_wloopU (S (Z.to_nat (wno g - wnx g))) Q ra sp gp tp fc m0 st0 d0 LB LBL lo B X p (blk_addr kout)
                (GS.gz_fd g) ao frame F g mk dk (wz (GS.gz_again g)) (wz CU.CP_194) x5 x6 x7 x9
                (wz 0) (wz (blk_addr kout + GS.gz_next g)) x13 x14 x15 x16 x17 x18 x20 x23 x10 x26
                x27 x28 x29 x30 x31);
        [exact PRE| exact XIN| exact XSB| exact P0| exact (proj2 PB)| exact RFD| reflexivity| exact FRS| exact AOR|
         first [clear - KPOS; lia| zlia]| first [clear - LT NXR WNX; lia| zlia]| first [clear - KAB WNO QOS OSK; lia| zlia]|
         | | | first [clear; lia| zlia]| exact LWS| | exact RP| exact DS| exact DC| exact DA| exact DKE| exact FR| exact STk| exact C8|
         exact C160| exact C28| exact C76| rewrite <- AOE; exact C168| exact BYTm| | ].
      +  
        intros a Ha. rewrite HTP.
        apply (GZ_HEAP_APART_XSYS st0 (LB ++ LBL) mk a RHk). exists kout. split; [exact IKo|]. zlia.
      + left. zlia.
      + destruct KAP as [H|H]; [left| right]; first [clear - H WNO WNX QOS OSK NXR; lia| zlia].
      + unfold wsrc, WM.zfirst, WM.zskip. apply forall_firstn_keep, forall_skipn_keep. rewrite EO.
        cbn [WM.buf_bytes]. exact BO.
      +  
        intros gh' m3 d3 y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 WR GH DKE3 RP3 DS3 DC3 DA3 FR3 ST3 MI3
               WM3 C83 C1603 C1683 C763 AG3.
        assert (REP3 : GSP.gzrep psegsUS gz_defrep gz_infrep m3 L p (GS.gz_set_next (wno g) (GS.gz_set_again 0 g))).
        { apply (comp_gzrep_wout mk m3 L p (wno g) g b os q kout z ds REP WM3 MD SZ ES EO LK EQ ltac:(zlia)
                   (AGF m3 AG3) C83 C763). }
        exact (KOK (wno g) 0 gh' m3 d3 y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 (wz (bv_unsigned tp + -164)) x10
                 (wz (blk_addr kout + wno g)) y28 y29 y30 y31 WR ltac:(zlia) GH DKE3 RP3 DS3 DC3 DA3 FR3 ST3 WM3 REP3 AG3).
      +  
        intros k gh' m2 d2 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 KR WR GH DKE2 RP2 DS2 DC2 DA2 FR2
               ST2 MI2 WM2 C82 C1602 C1682 C762 AG2.
        rewrite <- Z.add_assoc in C82.
        assert (REP2 : GSP.gzrep psegsUS gz_defrep gz_infrep m2 L p
                         (GS.gz_set_next (wnx g + k) (GS.gz_set_again 0 g))).
        { apply (comp_gzrep_wout mk m2 L p (wnx g + k) g b os q kout z ds REP WM2 MD SZ ES EO LK EQ ltac:(zlia)
                   (AGF m2 AG2) C82 C762). }
        exact (KERR k gh' m2 d2 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 KR WR GH DKE2 RP2 DS2 DC2 DA2
                 FR2 ST2 WM2 REP2 C762 AG2).
    -  
      rewrite <- WNO in C160.
      apply (CU.cp_dnw _ p (blk_addr kout + wno g) (blk_addr kout + GS.gz_next g) mk F fc);
        [exact P0| first [clear - PB HA1; lia| zlia]| first [clear - KA0 KAB HA1 NXR QOS OSK WNO; lia| zlia]|
         first [clear - KA0 KAB HA1 NXR QOS OSK; lia| zlia]| first [clear - GE WNX; lia| zlia]| exact C160| exact C8|].
      apply (KOK (GS.gz_next g) (GS.gz_again g) (ghost_of dk) mk dk x1 x5 x6 x7 x10
               (wz (blk_addr kout + GS.gz_next g)) x13 x14 x15 x16 x17 x19 x24 (wz (blk_addr kout + wno g)) x28 x29 x30
               x31);
        [| zlia| reflexivity| exact DKE| exact RP| exact DS| exact DC| exact DA| exact FR| exact STk|
         exact (FR.wmono_refl psegsUS mk)| | intros; reflexivity].
      + rewrite gz_na_eta. apply wr_out_done. exact GE.
      + rewrite gz_na_eta. exact REP.
  Qed.

  

  Lemma comp_dl_iter_nowrU :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p fl rt : Z) (g : GS.gzst) (ext : list Z)
           (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q qi : Z) (bi : N)
           (bsi : list Z) (ki : block) (frame : list cell) (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      (forall b0 k a, In b0 (GSP.gz_owned g) -> (forall s0, GS.gz_in g <> Some (b0, s0)) -> Lof dk LBL b0 = Some k ->
         blk_addr k <= a < blk_addr k + blk_size k -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 ->
      rw_cells psegsUS mk (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS mk lo (bv_unsigned sp + -96) ->
      GSP.gzrep psegsUS gz_defrep gz_infrep mk (Lof dk LBL) p g -> GSP.gz_in_heap (Lof dk LBL) g LBL ->
      GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 ->
      GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> GS.gz_next_out g = GS.GpBuf q ->
      GS.gz_avail_out g = WM.zlen os - q -> 0 <= GS.gz_avail_out g < 2^31 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds = false ->
      comp_nik3 g (blk_addr ki) qi -> GS.gz_in g = Some (bi, bsi) -> Lof dk LBL bi = Some ki ->
      rw_cells psegsUS mk (p + 136) [C8 (wz (blk_addr ki + qi))] ->
      comp_inroom (comp_strlist LB LBL) sp tp X m0 g ext ki qi -> 0 <= GS.gz_avail_in g < 2^31 ->
      length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g) -> Forall (fun x => 0 <= x < 256) (WM.in_src g ext) ->
      (GS.gz_avail_in g <> 0 -> bytes_at psegsUS mk (blk_addr ki + qi) (map (Z_to_bv 8) (WM.in_src g ext))) ->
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
         rw_cells psegsUS m' (bv_unsigned sp + -96) frame -> stk psegsUS m' lo (bv_unsigned sp + -96) ->
         FR.wmono psegsUS mk m' -> CD.comp_ibk (Lof dk LBL) g mk m' ->
         GSP.gzrep psegsUS gz_defrep gz_infrep m' (Lof dk LBL) p
           (comp_dupd g (ZIface.zr_strm zr) ds' (ZIface.zr_output zr) (ZIface.zr_consumed zr)) ->
         rw_cells psegsUS m' (p + 136) [C8 (wz (blk_addr ki + qi + ZIface.zr_consumed zr))] ->
         rw_cells psegsUS m' (p + 168) [C4 (wz (GS.gz_avail_out g - WM.zlen (ZIface.zr_output zr)))] ->
         evt psegsUS Q (MS (mkR (wz CU.CP_238) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz (p + 136))
                                (wz (ZIface.zr_rc zr)) b1 b2 b3 b4 b5 b6 b7 (wz fl) (wz (GS.gz_avail_out g))
                                (wz (-2)) (wz (2^31 - 1)) (wz (2^31)) (wz (if fl =? 4 then 0 else 1))
                                x24 x25 x26 x27 t3 t4 t5 t6)
                         F (wz CU.CP_238) fc' None m' (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) (wz rt)
                             (wz (GS.gz_avail_out g)) x12 x13 x14 x15 x16 x17 (wz fl) x19 (wz (-2))
                             (wz (2^31 - 1)) (wz (2^31)) (wz (if fl =? 4 then 0 else 1))
                             x24 x25 x26 x27 x28 x29 x30 x31)
                      F (wz CU.CP_164) fc None mk (seg_rom psegsUS)).
  Proof.
    intros Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl rt g ext z ds b os q qi bi bsi ki frame mk dk F
           x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB XOWN DS DC DA FR FRS STk REP GIH MDW SZ ES EO EQ AOEQ AOB DINV GH0 CK
           NIK GIN LKi C136 QIR AVB LBS BYT INB FLR RTR NEED K.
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
        by (apply (comp_zcall_ok z ds); [exact DINV| first [clear - AR; lia| zlia]| rewrite LBS; first [clear - AVB; lia| zlia]|
                                         exact BYT]).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvFacts.defl_gm_keep z ds (WM.in_src g ext)
                  (GS.gz_avail_out g) fl ds' zr DINV GH0 CK ZC ltac:(zlia) DG) as (DV' & _ & _ & _ & DB & _).
      split; [exact DB|]. destruct DV' as (_ & _ & _ & _ & _ & _ & BK). exact BK. }
     
    assert (HEAD : forall Q' : machine_state -> Prop,
              (forall y12 : word,
                 evt psegsUS Q' (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) (wz rt)
                                        (wz (GS.gz_avail_out g)) y12 x13 x14 x15 x16 x17 (wz fl)
                                        (wz (GS.gz_avail_out g)) (wz (-2)) (wz (2^31 - 1)) (wz (2^31))
                                        (wz (if fl =? 4 then 0 else 1)) x24 x25 x26 x27 x28 x29 x30 x31)
                                 F (wz CU.CP_22c) fc None mk (seg_rom psegsUS))) ->
              evt psegsUS Q' (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) (wz rt)
                                     (wz (GS.gz_avail_out g)) x12 x13 x14 x15 x16 x17 (wz fl) x19 (wz (-2))
                                     (wz (2^31 - 1)) (wz (2^31)) (wz (if fl =? 4 then 0 else 1))
                                     x24 x25 x26 x27 x28 x29 x30 x31)
                              F (wz CU.CP_164) fc None mk (seg_rom psegsUS))).
    { intros Q' K'.
      destruct (Z.eq_dec fl 0) as [F0|F0].
      - subst fl. apply (CU.cp_dls0 _ (GS.gz_avail_out g)); [clear - AOP; lia|]. apply CU.cp_dsk. exact (K' x12).
      - apply andb_false_iff in N2. destruct N2 as [N2|N2].
        + exfalso. apply negb_false_iff in N2. apply Z.eqb_eq in N2. unfold WM.ZW_NO_FLUSH in N2. exact (F0 N2).
        + apply orb_false_iff in N2. destruct N2 as (N3 & N4).
          apply negb_false_iff in N3. apply Z.eqb_eq in N3. unfold WM.ZW_FINISH in N3. subst fl.
          apply Z.eqb_neq in N4. unfold WM.ZW_STREAM_END in N4.
          change (if 4 =? 4 then 0 else 1) with 0 in *.
          apply (CU.cp_dls1 _ (GS.gz_avail_out g) rt); [clear - AOP; lia| exact RTR| exact N4|].
          intros y12. apply CU.cp_dsk. exact (K' y12). }
    apply HEAD. intros y12.
    exact (comp_dcall_stepU Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl g ext z ds b os q qi bi bsi ki frame mk dk F
             x1 x5 x6 x7 (wz rt) (wz (GS.gz_avail_out g)) y12 x13 x14 x15 x16 x17 (wz (GS.gz_avail_out g)) (wz (-2))
             (wz (2^31 - 1)) (wz (2^31)) (wz (if fl =? 4 then 0 else 1)) x24 x25 x26 x27
             x28 x29 x30 x31
             PRE0 RP XIN XSB XOWN DS DC DA FR FRS STk REP GIH MDW SZ ES EO EQ AOEQ AOP DINV GH0 NIK GIN LKi C136 QIR
             AVB LBS BYT INB FLR DKEEP K).
  Qed.

  

  Lemma comp_dl_iter_wrU :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p fl rt : Z) (g : GS.gzst) (ext : list Z)
           (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q qi : Z) (bi : N)
           (bsi : list Z) (ki kout : block) (frame : list cell) (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      (forall b0 k a, In b0 (GSP.gz_owned g) -> (forall s0, GS.gz_in g <> Some (b0, s0)) -> Lof dk LBL b0 = Some k ->
         blk_addr k <= a < blk_addr k + blk_size k -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 -> dk = ZK.zexit (ghost_of dk) d0 ->
      rw_cells psegsUS mk (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS mk lo (bv_unsigned sp + -96) ->
      GSP.gzrep psegsUS gz_defrep gz_infrep mk (Lof dk LBL) p g -> GSP.gz_in_heap (Lof dk LBL) g LBL ->
      GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_strm g = GS.GzDef z ds ->
      GS.gz_out g = Some (b, os) -> Lof dk LBL b = Some kout -> GS.gz_next_out g = GS.GpBuf q ->
      Forall (fun x => 0 <= x < 256) os -> GS.gz_avail_out g = WM.zlen os - q -> WM.zlen os = GS.gz_size g ->
      GS.gz_size g < 2^31 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds = false ->
      comp_nik3 g (blk_addr ki) qi -> GS.gz_in g = Some (bi, bsi) -> Lof dk LBL bi = Some ki ->
      rw_cells psegsUS mk (p + 136) [C8 (wz (blk_addr ki + qi))] ->
      comp_inroom (comp_strlist LB LBL) sp tp X m0 g ext ki qi -> 0 <= GS.gz_avail_in g < 2^31 ->
      length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g) -> Forall (fun x => 0 <= x < 256) (WM.in_src g ext) ->
      (GS.gz_avail_in g <> 0 -> bytes_at psegsUS mk (blk_addr ki + qi) (map (Z_to_bv 8) (WM.in_src g ext))) ->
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
         rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> stk psegsUS m2 lo (bv_unsigned sp + -96) ->
         FR.wmono psegsUS mk m2 ->
         GSP.gzrep psegsUS gz_defrep gz_infrep m2 (Lof dk LBL) p (GS.gz_set_next (wnx g + k) (GS.gz_set_again 0 g)) ->
         rw_cells psegsUS m2 (p + 76) [C4 (wz 0)] ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
            ~ (p + 8 <= a < p + 16) -> m2 (wa a) = mk (wa a)) ->
         evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz (-1)) y11 y12
                                y13 y14 y15 y16 y17 (wz fl) (wz (bv_unsigned tp + -164)) (wz (-2)) (wz (2^31 - 1))
                                (wz (2^31)) (wz (if fl =? 4 then 0 else 1)) (wz rt)
                                (wz (blk_addr kout + wno g)) x26 x27 y28 y29 y30 y31)
                         F (wz CU.CP_280) fc None m2 (seg_rom psegsUS))) ->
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
         rw_cells psegsUS m' (bv_unsigned sp + -96) frame -> stk psegsUS m' lo (bv_unsigned sp + -96) ->
         FR.wmono psegsUS mk m' -> CD.comp_ibk (Lof dk LBL) g mk m' ->
         GSP.gzrep psegsUS gz_defrep gz_infrep m' (Lof dk LBL) p
           (comp_dupd (comp_g2 (GS.gz_set_next xn (GS.gz_set_again ag g))) (ZIface.zr_strm zr) ds' (ZIface.zr_output zr)
              (ZIface.zr_consumed zr)) ->
         rw_cells psegsUS m' (p + 136) [C8 (wz (blk_addr ki + qi + ZIface.zr_consumed zr))] ->
         rw_cells psegsUS m' (p + 168)
           [C4 (wz (GS.gz_avail_out (comp_g2 (GS.gz_set_next xn (GS.gz_set_again ag g)))
                    - WM.zlen (ZIface.zr_output zr)))] ->
         evt psegsUS Q (MS (mkR (wz CU.CP_238) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz (p + 136))
                                (wz (ZIface.zr_rc zr)) b1 b2 b3 b4 b5 b6 b7 (wz fl)
                                (wz (GS.gz_avail_out (comp_g2 (GS.gz_set_next xn (GS.gz_set_again ag g)))))
                                (wz (-2)) (wz (2^31 - 1)) (wz (2^31)) (wz (if fl =? 4 then 0 else 1))
                                y24 y25 x26 x27 t3 t4 t5 t6)
                         F (wz CU.CP_238) fc' None m' (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) (wz rt)
                             (wz (GS.gz_avail_out g)) x12 x13 x14 x15 x16 x17 (wz fl) x19 (wz (-2))
                             (wz (2^31 - 1)) (wz (2^31)) (wz (if fl =? 4 then 0 else 1))
                             x24 x25 x26 x27 x28 x29 x30 x31)
                      F (wz CU.CP_164) fc None mk (seg_rom psegsUS)).
  Proof.
    intros Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl rt g ext z ds b os q qi bi bsi ki kout frame mk dk F
           x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB XOWN DS DC DA DKE FR FRS STk REP GIH MD SZ DR ES EO LK EQ BO AOEQ OSZ SZB DINV GH0 CK
           NIK GIN LKi C136 QIR AVB LBS BYT INB FLR RTR NEED KWR K.
    assert (QIB : GS.gz_next_in g = GS.GpBuf qi -> qi + GS.gz_avail_in g <= blk_size ki).
    { intros NQ. unfold DA.comp_inroom in QIR. rewrite NQ in QIR. exact QIR. }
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
    pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao0 & pad1 & pad2 & zr1 & zr2
                       & BS & _ & _ & _ & _ & _ & _ & _ & _ & _ & APT).
    pose proof (APT bi ki (GSP.in_owned_in g bi bsi GIN) LKi) as KAPi.
     
    pose proof BS as (ks & Lks & Aks & Nks).
    destruct (HIN (GS.gz_self g) ltac:(left; reflexivity)) as (ks' & Lks' & Iks'). rewrite Lks in Lks'.
    injection Lks' as <-.
    assert (P0 : 0 < p).
    { pose proof (GZ_RHEAP_POS st0 (LB ++ LBL) mk ks RHk ltac:(apply in_or_app; right; exact Iks')) as POS. zlia. }
     
    assert (AGX : forall (mx : mem) dx (fcx : bv 32), cpost sp tp LB LBL X lo m0 st0 dx mx LBL fcx B ->
              FR.wmono psegsUS mk mx ->
              (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 8 <= a < p + 16) ->
                 ~ (p + 76 <= a < p + 80) -> ~ (p + 160 <= a < p + 172) -> mx (wa a) = mk (wa a)) ->
              rw_cells psegsUS mx (p + 136) [C8 (wz (blk_addr ki + qi))]
              /\ (GS.gz_avail_in g <> 0 ->
                  bytes_at psegsUS mx (blk_addr ki + qi) (map (Z_to_bv 8) (WM.in_src g ext)))).
    { intros mx dx fcx RPx WMx AGm. split.
      - apply (GSP.rw_cells_agree psegsUS mk mx _ _ C136 WMx). intros a Ha. cbn [cells_size csize] in Ha.
        apply AGm; [first [clear - Ha PB HA1; lia| zlia]| apply XIN, XSB; first [clear - Ha; lia| zlia]|
                    first [clear - Ha; lia| zlia]| first [clear - Ha; lia| zlia]| first [clear - Ha; lia| zlia]].
      - intros Hn.
        destruct NIK as [[(NQ & QI)|(_ & A0 & _)]|(NIA & _)];
          [| exact (False_ind _ (Hn A0))|
             exact (comp_inroom_bytes sp tp LB LBL X lo m0 st0 dx mx fcx B g ext ki qi RPx NIA Hn LBS QIR)].
        apply (bytes_at_agree psegsUS mk mx _ _ (INB Hn)). intros a Ha. rewrite length_map, LBS in Ha.
        pose proof (QIB NQ) as QIB0.
        apply AGm; [first [clear - Ha QI QIB0 KIA0 KIB HA1 AVB; lia| zlia]|
                    exists ki; split; [exact IKi| first [clear - Ha QI QIB0 AVB; lia| zlia]]|
                    first [clear - Ha QI QIB0 AVB KAPi; destruct KAPi; lia| destruct KAPi; zlia]|
                    first [clear - Ha QI QIB0 AVB KAPi; destruct KAPi; lia| destruct KAPi; zlia]|
                    first [clear - Ha QI QIB0 AVB KAPi; destruct KAPi; lia| destruct KAPi; zlia]]. }
     
    assert (IBKX : forall mx : mem,
              (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 8 <= a < p + 16) ->
                 ~ (p + 76 <= a < p + 80) -> ~ (p + 160 <= a < p + 172) -> mx (wa a) = mk (wa a)) ->
              CD.comp_ibk (Lof dk LBL) g mk mx).
    { intros mx AGm b1 s1 k1 a E1 L1 Ra. rewrite GIN in E1. injection E1 as <- <-. rewrite LKi in L1.
      injection L1 as <-.
      apply AGm; [first [clear - Ra KIA0 KIB HA1; lia| zlia]| exists ki; split; [exact IKi| exact Ra]|
                  first [clear - Ra KAPi; destruct KAPi; lia| destruct KAPi; zlia]|
                  first [clear - Ra KAPi; destruct KAPi; lia| destruct KAPi; zlia]|
                  first [clear - Ra KAPi; destruct KAPi; lia| destruct KAPi; zlia]]. }
     
    assert (DKEEPg : forall (ao' : Z) (ds' : DeflateState.deflate_state) (zr : ZIface.ZRet), 0 <= ao' < 2^31 ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero ds
                (ZIface.mkZCall (WM.in_src g ext) ao' z) fl = (ds', zr) ->
              GS.gz_def_blks ds' = GS.gz_def_blks ds
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds').
    { intros ao' ds' zr AR DG.
      assert (ZC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.RefDeflateRel.zcall_ok
                     (ZIface.mkZCall (WM.in_src g ext) ao' z))
        by (apply (comp_zcall_ok z ds); [exact DINV| first [clear - AR; lia| zlia]| rewrite LBS; first [clear - AVB; lia| zlia]|
                                         exact BYT]).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvFacts.defl_gm_keep z ds (WM.in_src g ext)
                  ao' fl ds' zr DINV GH0 CK ZC ltac:(zlia) DG) as (DV' & _ & _ & _ & DB & _).
      split; [exact DB|]. destruct DV' as (_ & _ & _ & _ & _ & _ & BK). exact BK. }
     
    assert (HEAD : forall Q' : machine_state -> Prop,
              (forall y12 : word,
                 evt psegsUS Q' (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) (wz rt)
                                        (wz (GS.gz_avail_out g)) y12 x13 x14 x15 x16 x17 (wz fl) x19 (wz (-2))
                                        (wz (2^31 - 1)) (wz (2^31)) (wz (if fl =? 4 then 0 else 1))
                                        x24 x25 x26 x27 x28 x29 x30 x31)
                                 F (wz CU.CP_17c) fc None mk (seg_rom psegsUS))) ->
              evt psegsUS Q' (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) (wz rt)
                                     (wz (GS.gz_avail_out g)) x12 x13 x14 x15 x16 x17 (wz fl) x19 (wz (-2))
                                     (wz (2^31 - 1)) (wz (2^31)) (wz (if fl =? 4 then 0 else 1))
                                     x24 x25 x26 x27 x28 x29 x30 x31)
                              F (wz CU.CP_164) fc None mk (seg_rom psegsUS))).
    { intros Q' K'.
      destruct (Z.eq_dec (GS.gz_avail_out g) 0) as [A0|A0].
      - pose proof (K' x12) as K0. rewrite A0 in K0 |- *. apply CU.cp_dlw0. exact K0.
      - unfold dl_need in NEED. apply orb_true_iff in NEED. destruct NEED as [N1|N2].
        + apply Z.eqb_eq in N1. contradiction.
        + apply andb_true_iff in N2. destruct N2 as (N2 & N3).
          apply negb_true_iff in N2. apply Z.eqb_neq in N2. unfold WM.ZW_NO_FLUSH in N2.
          apply (CU.cp_dlw1 _ (GS.gz_avail_out g) fl rt mk F fc);
            [first [clear - A0 AOR; lia| zlia]| first [clear - N2 FLR; lia| zlia]| exact RTR| | exact K'].
          apply orb_true_iff in N3. destruct N3 as [N3|N3].
          * apply negb_true_iff in N3. apply Z.eqb_neq in N3. unfold WM.ZW_FINISH in N3. left. exact N3.
          * apply Z.eqb_eq in N3. unfold WM.ZW_STREAM_END in N3. right. exact N3. }
    apply HEAD. intros y12.
     
    apply (comp_dl_woutU Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p (GS.gz_avail_out g) g z ds b os q kout frame mk
             dk F x1 x5 x6 x7 (wz (p + 136)) (wz rt) y12 x13 x14 x15 x16 x17 (wz fl) x19 (wz (-2))
             (wz (if fl =? 4 then 0 else 1)) x24 x25 x26 x27 x28 x29 x30 x31);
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
        apply (CU.cp_dbr _ p (blk_addr kout) (GS.gz_size g) (wz (blk_addr kout + q)) (wz (GS.gz_avail_out g1))
                 (wz (blk_addr kout + GS.gz_next g1)) m3 F fc);
          [exact P0| first [clear - PB HA1; lia| zlia]| first [clear - KOA0 KOS0 KOB HA1; lia| zlia]| exact SZR|
           exact MI3| exact C56w| exact C40w| exact C160w| exact C168w| exact C8w|].
        intros m4 MU4 WM4 MI4 C1604 C1684 C84.
        try clear C40w; try clear C168w; try clear C160w; try clear C56w; try clear C8w; try clear RH3; try clear MI3; try clear w19; try clear y12; try clear HEAD; try clear Iks'; try clear Lks; try clear ks; try clear KAPi; try clear APT; try clear BS; try clear zr2; try clear zr1; try clear pad2; try clear pad1; try clear ao0; try clear no; try clear ni; try clear fn; try clear rs; try clear ef; try clear hw; try clear jk; try clear st; try clear nx; try clear oa; try clear ia; try clear ma; try clear pa; try clear IKo; try clear Ik2; try clear OBB; try clear IKi; try clear Ik1; try clear IBB; try clear INJ; try clear HIN; try clear ND0; try clear IDSk; try clear NDk; try clear XPk; try clear LSk; try clear SRk; try clear ECk; try clear SCk; try clear RPk; try clear LRk; try clear RAk; try clear STkk; try clear MIk; try clear QIB; try clear ag; try clear xn; try clear NEED; try clear INB; try clear C136; try clear CK; try clear BO; try clear STk; try clear DKE; try clear DC; try clear RP; try clear x31; try clear x30; try clear x29; try clear x28; try clear x25; try clear x24; try clear x19; try clear x17; try clear x16; try clear x15; try clear x14; try clear x13; try clear x12; try clear x7; try clear x6; try clear x5; try clear x1; try clear rt.
        assert (MU1 : FR.munch [(p + 8, p + 172)] m3 m4).
        { intros x Hx. apply MU4. cbn [FR.outside] in Hx |- *. destruct Hx as (Hx & _).
          split; [first [clear - Hx; lia| zlia]| split; [first [clear - Hx; lia| zlia]|
                                                         split; [first [clear - Hx; lia| zlia]| exact I]]]. }
        destruct (comp_hstore ra sp tp fc0 fc m0 st0 d0 LB LBL lo B X p frame m3 m4 d3 PRE0 RP3 XIN XSB
                    (proj1 PB) (proj2 PB) FR3 FRS ST3 MU1 WM4 MI4) as (RP4 & FR4 & ST4).
        assert (REP4 : GSP.gzrep psegsUS gz_defrep gz_infrep m4 (Lof dk LBL) p g2).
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
        destruct (AGX m4 _ _ RP4 (FR.wmono_trans psegsUS _ _ _ WM3 WM4) AG4) as (C1364 & INB4).
        assert (E2 : GS.gz_size g = WM.zlen os - 0) by zlia.
        replace (wz (GS.gz_size g)) with (wz (GS.gz_avail_out g2)) by reflexivity.
        apply (comp_dcall_stepU Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl g2 ext z ds b os 0 qi bi bsi ki frame m4
                 d3 F w1 w5 w6 w7 (wz (blk_addr kout)) (wz 0) w12 w13 w14 w15 w16 w17 (wz (GS.gz_avail_out g2)) (wz (-2))
                 (wz (2^31 - 1)) (wz (2^31)) (wz (if fl =? 4 then 0 else 1)) w24 w25 x26 x27
                 w28 w29 w30 w31);
          [exact PRE0| exact RP4| exact XIN| exact XSB| | exact DS3| exact DC3| exact DA3| exact FR4| exact FRS|
           exact ST4| rewrite LD3; exact REP4| rewrite LD3; exact GIH| exact MD| exact SZ| exact ES| exact EO|
           reflexivity| exact E2| exact SZP| exact DINV| exact GH0| exact NIK| exact GIN| rewrite LD3; exact LKi|
           exact C1364| exact QIR| exact AVB| exact LBS| exact BYT| exact INB4| exact FLR| | ].
        * intros b0 k0 a Hb Hn Lk Hr. rewrite LD3 in Lk. exact (XOWN b0 k0 a Hb Hn Lk Hr).
        * intros ds' zr DG. exact (DKEEPg (GS.gz_size g) ds' zr SZR DG).
        * intros ds' zr m' fc' t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6 DG RCR C0 OL OB' RP' FR' ST' WM' IBK' REP'
                 C136' C168'.
          rewrite LD3 in REP', IBK'.
          exact (K ds' zr m' fc' w24 w25 t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6 WR XNR GH DKE3 DS3 DC3 DA3 DG RCR C0
                   OL OB' RP' FR' ST'
                   (FR.wmono_trans psegsUS _ _ _ (FR.wmono_trans psegsUS _ _ _ WM3 WM4) WM')
                   (comp_ibk_trans _ _ _ _ _ (IBKX m4 AG4) (comp_ibk_eq _ g g2 _ _ ltac:(reflexivity) IBK'))
                   REP' C136' C168').
      +  
        assert (G2E : comp_g2 g1 = g1).
        { unfold comp_g2, g1. rewrite ao_na, (proj2 (Z.eqb_neq _ _) A0). reflexivity. }
        rewrite G2E in K.
        assert (AGm3 : forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 8 <= a < p + 16) ->
                  ~ (p + 76 <= a < p + 80) -> ~ (p + 160 <= a < p + 172) -> m3 (wa a) = mk (wa a))
          by (intros a H1 H2 H8 H76 H160; exact (AG3 a H1 H2 H76 H8)).
        destruct (AGX m3 _ _ RP3 WM3 AGm3) as (C1363 & INB3).
        assert (AOP : 0 < GS.gz_avail_out g < 2^31) by zlia.
        apply (CU.cp_dbk _ (GS.gz_avail_out g) m3 F fc); [zlia|].
        replace (wz (GS.gz_avail_out g)) with (wz (GS.gz_avail_out g1)) by reflexivity.
        apply (comp_dcall_stepU Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl g1 ext z ds b os q qi bi bsi ki frame m3
                 d3 F w1 w5 w6 w7 w10 (wz (GS.gz_avail_out g1)) w12 w13 w14 w15 w16 w17 (wz (GS.gz_avail_out g1)) (wz (-2))
                 (wz (2^31 - 1)) (wz (2^31)) (wz (if fl =? 4 then 0 else 1)) w24 w25 x26 x27
                 w28 w29 w30 w31);
          [exact PRE0| exact RP3| exact XIN| exact XSB| | exact DS3| exact DC3| exact DA3| exact FR3| exact FRS|
           exact ST3| rewrite LD3; exact REP3| rewrite LD3; exact GIH| exact MD| exact SZ| exact ES| exact EO| exact EQ|
           exact AOEQ| exact AOP| exact DINV| exact GH0| exact NIK| exact GIN| rewrite LD3; exact LKi|
           exact C1363| exact QIR| exact AVB| exact LBS| exact BYT| exact INB3| exact FLR| | ].
        * intros b0 k0 a Hb Hn Lk Hr. rewrite LD3 in Lk. exact (XOWN b0 k0 a Hb Hn Lk Hr).
        * intros ds' zr DG. exact (DKEEPg (GS.gz_avail_out g) ds' zr AOR DG).
        * intros ds' zr m' fc' t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6 DG RCR C0 OL OB' RP' FR' ST' WM' IBK' REP'
                 C136' C168'.
          rewrite LD3 in REP', IBK'.
          exact (K ds' zr m' fc' w24 w25 t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6 WR XNR GH DKE3 DS3 DC3 DA3 DG RCR C0
                   OL OB' RP' FR' ST' (FR.wmono_trans psegsUS _ _ _ WM3 WM')
                   (comp_ibk_trans _ _ _ _ _ (IBKX m3 AGm3) (comp_ibk_eq _ g g1 _ _ ltac:(reflexivity) IBK'))
                   REP' C136' C168').
    -  
      intros k gh' m2 d2 w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 KR WR GH DKE2 RP2 DS2 DC2 DA2 FR2 ST2
             WM2 REP2 C762 AG2.
      exact (KWR k gh' m2 d2 w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 KR WR GH DKE2 RP2 DS2 DC2 DA2 FR2
               ST2 WM2 REP2 C762 AG2).
  Qed.

  

  Lemma comp_dloopdU :
    forall (n : nat) (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState)
           (d0 : DS) (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p fl rt : Z) (g : GS.gzst) (ext : list Z)
           (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q qi : Z) (bi : N)
           (bsi : list Z) (ki kout : block) (frame : list cell) (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      (forall b0 k a, In b0 (GSP.gz_owned g) -> (forall s0, GS.gz_in g <> Some (b0, s0)) -> Lof dk LBL b0 = Some k ->
         blk_addr k <= a < blk_addr k + blk_size k -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 -> dk = ZK.zexit (ghost_of dk) d0 ->
      rw_cells psegsUS mk (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS mk lo (bv_unsigned sp + -96) ->
      GSP.gzrep psegsUS gz_defrep gz_infrep mk (Lof dk LBL) p g -> GSP.gz_in_heap (Lof dk LBL) g LBL ->
      comp_winv g ext \/ comp_winv_at g ext ->
      GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> Lof dk LBL b = Some kout ->
      GS.gz_next_out g = GS.GpBuf q ->
      comp_nik3 g (blk_addr ki) qi -> GS.gz_in g = Some (bi, bsi) -> Lof dk LBL bi = Some ki ->
      rw_cells psegsUS mk (p + 136) [C8 (wz (blk_addr ki + qi))] ->
      comp_inroom (comp_strlist LB LBL) sp tp X m0 g ext ki qi ->
      0 <= fl <= 5 -> -2^31 <= rt < 2^31 -> comp_fl_endsx fl n g ext = true ->
      (forall (g' : GS.gzst) (ext' : list Z) (gh' : ZH.zgS) (d' : DS) (m3 m' : mem) (fc' : bv 32)
              (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y24 y25 y28 y29 y30 y31 : word),
         WM.dloop (ZH.hooksS ZHooksD.G0) n g ext fl rt (ghost_of dk) = Prog.MRet ((WM.CoOk, g', ext'), gh') ->
         gh' = ghost_of d' -> d' = ZK.zexit (ghost_of d') d0 ->
         DState.d_sched32 d' = DState.d_sched32 d0 -> DState.d_cfg d' = DState.d_cfg d0 ->
         DState.d_alloc_n d' = DState.d_alloc_n d0 ->
         cpost sp tp LB LBL X lo m0 st0 d' m' LBL fc' B ->
         rw_cells psegsUS m' (bv_unsigned sp + -96) frame -> stk psegsUS m' lo (bv_unsigned sp + -96) ->
         FR.wmono psegsUS mk m3 -> FR.wmono psegsUS m3 m' -> CD.comp_ibk (Lof dk LBL) g mk m' ->
         GSP.gzrep psegsUS gz_defrep gz_infrep m3 (Lof dk LBL) p g' ->
         comp_xfacts (comp_strlist LB LBL) sp tp X m0 m3 p g g' ext' bi bsi ki b ->
         FR.munch [(p + 104, p + 108)] m3 m' ->
         (fl = 4 -> rw_cells psegsUS m' (p + 104) [C4 (wz 1)]) -> (fl <> 4 -> m' = m3) ->
         evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) y10 y11 y12 y13
                                y14 y15 y16 y17 (wz fl) (wz 0) (wz (-2)) (wz (2^31 - 1)) (wz (2^31))
                                (wz (if fl =? 4 then 0 else 1)) y24 y25 x26 x27 y28 y29 y30 y31)
                         F (wz CU.CP_2d4) fc' None m' (seg_rom psegsUS))) ->
      (forall (rt' : Z) (g' : GS.gzst) (ext' : list Z) (gh' : ZH.zgS) (d2 : DS) (m2 : mem) (fc2 : bv 32)
              (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30 y31 : word),
         WM.dloop (ZH.hooksS ZHooksD.G0) n g ext fl rt (ghost_of dk) = Prog.MRet ((WM.CoWrite rt', g', ext'), gh') ->
         -2^31 <= rt' < 2^31 ->
         gh' = ghost_of d2 -> d2 = ZK.zexit (ghost_of d2) d0 ->
         DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
         DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc2 B ->
         rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> stk psegsUS m2 lo (bv_unsigned sp + -96) ->
         FR.wmono psegsUS mk m2 -> CD.comp_ibk (Lof dk LBL) g mk m2 ->
         GSP.gzrep psegsUS gz_defrep gz_infrep m2 (Lof dk LBL) p g' ->
         comp_xfacts (comp_strlist LB LBL) sp tp X m0 m2 p g g' ext' bi bsi ki b ->
         rw_cells psegsUS m2 (p + 76) [C4 (wz 0)] ->
         evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz (-1)) y11 y12
                                y13 y14 y15 y16 y17 (wz fl) (wz (bv_unsigned tp + -164)) (wz (-2)) (wz (2^31 - 1))
                                (wz (2^31)) (wz (if fl =? 4 then 0 else 1)) (wz rt') y25 x26 x27 y28 y29 y30 y31)
                         F (wz CU.CP_280) fc2 None m2 (seg_rom psegsUS))) ->
      (forall (g' : GS.gzst) (ext' : list Z) (gh' : ZH.zgS) (d' : DS) (m' : mem) (fc' : bv 32)
              (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31 : word),
         WM.dloop (ZH.hooksS ZHooksD.G0) n g ext fl rt (ghost_of dk) = Prog.MRet ((WM.CoCorrupt, g', ext'), gh') ->
         gh' = ghost_of d' -> d' = ZK.zexit (ghost_of d') d0 ->
         DState.d_sched32 d' = DState.d_sched32 d0 -> DState.d_cfg d' = DState.d_cfg d0 ->
         DState.d_alloc_n d' = DState.d_alloc_n d0 ->
         cpost sp tp LB LBL X lo m0 st0 d' m' LBL fc' B ->
         rw_cells psegsUS m' (bv_unsigned sp + -96) frame -> stk psegsUS m' lo (bv_unsigned sp + -96) ->
         FR.wmono psegsUS mk m' -> CD.comp_ibk (Lof dk LBL) g mk m' ->
         GSP.gzrep psegsUS gz_defrep gz_infrep m' (Lof dk LBL) p g' ->
         comp_xfacts (comp_strlist LB LBL) sp tp X m0 m' p g g' ext' bi bsi ki b ->
         evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz (-2)) y11 y12
                                y13 y14 y15 y16 y17 (wz fl) y19 (wz (-2)) (wz (2^31 - 1)) (wz (2^31))
                                (wz (if fl =? 4 then 0 else 1)) y24 y25 x26 x27 y28 y29 y30 y31)
                         F (wz CU.CP_30c) fc' None m' (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) (wz rt)
                             (wz (GS.gz_avail_out g)) x12 x13 x14 x15 x16 x17 (wz fl) x19 (wz (-2))
                             (wz (2^31 - 1)) (wz (2^31)) (wz (if fl =? 4 then 0 else 1))
                             x24 x25 x26 x27 x28 x29 x30 x31)
                      F (wz CU.CP_164) fc None mk (seg_rom psegsUS)).
  Proof.
    intros n. induction n as [|f IH];
      intros Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl rt g ext z ds b os q qi bi bsi ki kout frame mk dk F
             x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31
             PRE0 RP XIN XSB XOWN DS DC DA DKE FR FRS STk REP GIH WV ES EO LK EQ NIK GIN LKi C136 QIR FLR RTR ENDS
             KOK KWR KCOR;
      [cbn [comp_fl_endsx] in ENDS; discriminate ENDS|].
     
    pose proof (comp_winvx_wcm g ext WV) as (MD & SZ & SW & DR & W2 & (z0 & ds0 & ES0 & DINV & GH0 & CK) &
                                            (b0 & os0 & q0 & EO0 & LO & BO & EQ0 & NX & QS & AO) & AVB & LBS & BYT).
    rewrite ES in ES0. injection ES0 as <- <-.
    rewrite EO in EO0. injection EO0 as <- <-.
    rewrite EQ in EQ0. injection EQ0 as <-.
    assert (QIBc : GS.gz_next_in g = GS.GpBuf qi -> qi + GS.gz_avail_in g <= blk_size ki).
    { intros NQ. unfold DA.comp_inroom in QIR. rewrite NQ in QIR. exact QIR. }
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof RP as ((MIk & STkk & RAk & RHk & _) & _).
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st0 mk _ LB LBL p g p RHk REP GIH ltac:(left; clear; zlia)).
      assert (H1 := comp_gzfp_below_r st0 mk _ LB LBL p g (p + 247) RHk REP GIH ltac:(left; clear; zlia)).
      clear - H0 H1. zlia. }
     
    pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao0 & pad1 & pad2 & zr1 & zr2
                       & BS & _).
    pose proof BS as (ks & Lks & Aks & Nks).
    pose proof GIH as (ND0 & HIN & INJ).
    destruct (HIN (GS.gz_self g) ltac:(left; reflexivity)) as (ks' & Lks' & Iks'). rewrite Lks in Lks'.
    injection Lks' as <-.
    assert (P0 : 0 < p).
    { pose proof (GZ_RHEAP_POS st0 (LB ++ LBL) mk ks RHk ltac:(apply in_or_app; right; exact Iks')) as POS. zlia. }
    assert (ZL0 : 0 <= WM.zlen os) by (unfold WM.zlen; zlia).
    assert (AOEQ : GS.gz_avail_out g = WM.zlen os - q) by zlia.
    assert (SZB : GS.gz_size g < 2^31) by zlia.
     
    assert (INB : GS.gz_avail_in g <> 0 ->
                  bytes_at psegsUS mk (blk_addr ki + qi) (map (Z_to_bv 8) (WM.in_src g ext))).
    { intros Hn. destruct NIK as [[(NIQ & _)|(_ & A0 & _)]|(NIA & _)].
      - exact (comp_inb mk _ p g ext bi bsi qi ki REP SZ NIQ GIN LKi Hn).
      - exact (False_ind _ (Hn A0)).
      - exact (comp_inroom_bytes sp tp LB LBL X lo m0 st0 dk mk fc B g ext ki qi RP NIA Hn LBS QIR). }
     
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
              rw_cells psegsUS m' (bv_unsigned sp + -96) frame -> stk psegsUS m' lo (bv_unsigned sp + -96) ->
              FR.wmono psegsUS mk m' -> CD.comp_ibk (Lof dk LBL) g mk m' ->
              GSP.gzrep psegsUS gz_defrep gz_infrep m' (Lof dk LBL) p
                (comp_dupd (comp_g2 (GS.gz_set_next x (GS.gz_set_again y g))) (ZIface.zr_strm zr) ds'
                   (ZIface.zr_output zr) (ZIface.zr_consumed zr)) ->
              rw_cells psegsUS m' (p + 136) [C8 (wz (blk_addr ki + qi + ZIface.zr_consumed zr))] ->
              rw_cells psegsUS m' (p + 168)
                [C4 (wz (GS.gz_avail_out (comp_g2 (GS.gz_set_next x (GS.gz_set_again y g)))
                         - WM.zlen (ZIface.zr_output zr)))] ->
              evt psegsUS Q (MS (mkR (wz CU.CP_238) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz (p + 136))
                                     (wz (ZIface.zr_rc zr)) c1 c2 c3 c4 c5 c6 c7 (wz fl)
                                     (wz (GS.gz_avail_out (comp_g2 (GS.gz_set_next x (GS.gz_set_again y g)))))
                                     (wz (-2)) (wz (2^31 - 1)) (wz (2^31)) (wz (if fl =? 4 then 0 else 1))
                                     y24 y25 x26 x27 t3 t4 t5 t6)
                              F (wz CU.CP_238) fc' None m' (seg_rom psegsUS))).
    { intros x y gh' d3 ds' zr m' fc' y24 y25 t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6 MODEL XR GH DKE3 DS3 DC3 DA3
             DG RCR C0 OL OB RP' FR' ST' WM' IBK' REP' C136' C168'.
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
      assert (NK2 : comp_nik3 g2 (blk_addr ki) qi) by (unfold DA.comp_nik3, comp_nik; rewrite NQ2e, AI2; exact NIK).
      assert (IS2 : WM.in_src g2 ext = WM.in_src g ext) by (unfold WM.in_src; rewrite NQ2e, AI2, EI2, GIN; reflexivity).
      assert (BL2 : GS.gz_blks g2 = GS.gz_blks g) by (rewrite G2N; exact BLg).
      set (q2 := if GS.gz_avail_out g =? 0 then 0 else q).
      assert (EQ2 : GS.gz_next_out g2 = GS.GpBuf q2) by (rewrite G2N; exact (comp_g2_nout g q EQ)).
      assert (AO2 : GS.gz_avail_out g2 = (if GS.gz_avail_out g =? 0 then GS.gz_size g else GS.gz_avail_out g))
        by (rewrite G2N; exact (comp_g2_ao g)).
      assert (WV2 : comp_winv g2 ext \/ comp_winv_at g2 ext).
      { assert (HX : forall b' os' q', GS.gz_out (comp_g2 g) = Some (b', os') ->
                       GS.gz_next_out (comp_g2 g) = GS.GpBuf q' -> GS.gz_next (comp_g2 g) <= x' <= q').
        { intros b' os' q' EO' EQ'. rewrite EOg, EO in EO'. injection EO' as <- <-.
          rewrite (comp_g2_nout g q EQ) in EQ'. injection EQ' as <-. rewrite comp_g2_nx. unfold x'.
          destruct (GS.gz_avail_out g =? 0); first [clear - XR NX QS; lia| zlia]. }
        rewrite G2N.
        destruct WV as [W|W]; [left; exact (comp_winv_na _ ext x' y (comp_g2_winv g ext W) HX)|
                               right; exact (comp_winv_at_na _ ext x' y (comp_g2_winv_at g ext W) HX)]. }
      pose proof (comp_winvx_wcm g2 ext WV2) as (_ & _ & _ & _ & _ & _ & _ & _ & LBS2 & BY2).
      assert (AOB2 : 0 <= GS.gz_avail_out g2 < 2^31)
        by (rewrite AO2; destruct (GS.gz_avail_out g =? 0); first [clear - SZB SZ AOEQ ZL0 QS NX; lia| zlia]).
      assert (OL0 : 0 <= WM.zlen o) by (unfold WM.zlen; first [clear; lia| zlia]).
       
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
      try clear BLg; try clear EIg; try clear NQg; try clear EOg; try clear ESg; try clear G2N; try clear x'; try clear MODEL; try clear y; try clear x; try clear Iks'; try clear INJ; try clear HIN; try clear ND0; try clear Lks; try clear ks; try clear BS; try clear zr2; try clear zr1; try clear pad2; try clear pad1; try clear ao0; try clear no; try clear ni; try clear fn; try clear rs; try clear ef; try clear hw; try clear jk; try clear st; try clear nx; try clear oa; try clear ia; try clear ma; try clear pa; try clear RAk; try clear STkk; try clear MIk; try clear ENDS.
       
      assert (DBLK : GS.gz_def_blks ds' = GS.gz_def_blks ds).
      { assert (ZC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.RefDeflateRel.zcall_ok
                       (ZIface.mkZCall (WM.in_src g2 ext) (GS.gz_avail_out g2) z)).
        { apply (comp_zcall_ok z ds); [exact DINV| first [clear - AOB2; lia| zlia]|
                                        rewrite LBS2, AI2; first [clear - AVB; lia| zlia]|
                                        exact BY2]. }
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvFacts.defl_gm_keep z ds (WM.in_src g2 ext)
                    (GS.gz_avail_out g2) fl ds' zr DINV GH0 CK ZC ltac:(zlia) DG) as (_ & _ & _ & _ & DB & _).
        exact DB. }
      assert (BL3 : GS.gz_blks g3 = GS.gz_blks g)
        by exact (eq_trans (comp_dupd_blks2 g2 z (ZIface.zr_strm zr) ds ds' o c b os ES2 EO2 DBLK) BL2).
      assert (WV3 : comp_winv g3 e3 \/ comp_winv_at g3 e3).
      { assert (FL16 : 0 <= fl < 16) by (clear - FLR; lia).
        destruct WV2 as [W|W]; [left; exact (comp_winv_dupd g2 ext fl z ds ds' zr W ES2 DG FL16 C0 OL OB)|
                                right; exact (comp_winv_at_dupd g2 ext fl z ds ds' zr W ES2 DG FL16 C0 OL OB)]. }
      assert (NK3 : comp_nik3 g3 (blk_addr ki) (qi + c)) by exact (comp_nik3_dupd g2 _ ds' o c _ qi NK2 C0).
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
       
      assert (QIR3 : comp_inroom (comp_strlist LB LBL) sp tp X m0 g3 e3 ki (qi + c)).
      { destruct NIK as [NIK0|(NIA & _)].
        - assert (NK30 : comp_nik g3 (blk_addr ki) (qi + c)).
          { apply (comp_nik_dupd g2 _ ds' o c _ qi); [unfold comp_nik; rewrite NQ2e, AI2; exact NIK0| exact C0]. }
          unfold DA.comp_inroom.
          destruct NK30 as [(NQ3 & _)|(NQ3 & A3 & IZ3)]; rewrite NQ3; [| left; split; [exact A3| exact IZ3]].
          destruct NIK0 as [(NQ & _)|(NQ & A0 & _)].
          + pose proof (QIBc NQ) as QB. rewrite AI3. first [clear - QB; lia| zlia].
          + exfalso. unfold g3 in NQ3. rewrite comp_dupd_next_in, NQ2e, NQ in NQ3. discriminate NQ3.
        -  
          assert (NIA2 : GS.gz_next_in g2 = GS.GpAt (blk_addr ki + qi)) by (rewrite NQ2e; exact NIA).
          assert (QIR2 : comp_inroom (comp_strlist LB LBL) sp tp X m0 g2 ext ki qi)
            by exact (comp_inroom_eq _ _ _ _ _ g g2 ext ki qi NQ2e AI2 IS2 QIR).
          exact (comp_inroom_dupd _ _ _ _ _ g2 ext (ZIface.zr_strm zr) ds' o c ki qi NIA2 C0 LBS2 QIR2). }
      assert (XF3 : comp_xfacts (comp_strlist LB LBL) sp tp X m0 m' p g g3 e3 bi bsi ki b).
      { unfold DA.comp_xfacts.
        split; [exact WV3| split; [exact BL3| split; [exact EI3| split; [exists (WM.splice os q2 o); exact EO3|]]]].
        split; [| exact NE3].
        exists (qi + c); split; [exact NK3| split; [| exact QIR3]].
        rewrite Z.add_assoc. exact C136'. }
       
      pose proof RP' as ((MI' & _) & _).
      destruct (comp_cell104 m' (Lof dk LBL) p g3 REP') as (c104 & C104).
      destruct (Z.eq_dec (ZIface.zr_rc zr) (-2)) as [RC|RN].
      -  
        assert (MOD : WM.dloop (ZH.hooksS ZHooksD.G0) (S f) g ext fl rt (ghost_of dk)
                      = Prog.MRet ((WM.CoCorrupt, g3, e3), gh')).
        { rewrite MODEL'.
          replace (ZIface.zr_rc zr =? WM.ZW_STREAM_ERROR) with true
            by (symmetry; apply Z.eqb_eq; unfold WM.ZW_STREAM_ERROR; exact RC).
          reflexivity. }
        rewrite RC. apply CU.cp_dcor.
        exact (KCOR g3 e3 gh' d3 m' fc' (wz CU.CP_238) t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 (wz (GS.gz_avail_out g2)) y24 y25
                 t3 t4 t5 t6 MOD GH DKE3 DS3 DC3 DA3 RP' FR' ST' WM' IBK' REP' XF3).
      - assert (RN' : ZIface.zr_rc zr <> WM.ZW_STREAM_ERROR) by (unfold WM.ZW_STREAM_ERROR; exact RN).
        destruct (Z.eq_dec (WM.zlen o) 0) as [MN|MN].
        +  
          assert (MOD : WM.dloop (ZH.hooksS ZHooksD.G0) (S f) g ext fl rt (ghost_of dk)
                        = Prog.MRet ((WM.CoOk, g3, e3), gh')).
          { rewrite MODEL'.
            replace (ZIface.zr_rc zr =? WM.ZW_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact RN').
            replace (WM.zlen o =? 0) with true by (symmetry; apply Z.eqb_eq; exact MN).
            reflexivity. }
          assert (C168e : rw_cells psegsUS m' (p + 168) [C4 (wz (GS.gz_avail_out g2))]).
          { rewrite MN, Z.sub_0_r in C168'. exact C168'. }
          destruct (Z.eq_dec fl 4) as [F4|F4].
          *  
            subst fl.
            apply (CU.cp_dfin _ p (ZIface.zr_rc zr) (GS.gz_avail_out g2) c104 m' F fc');
              [exact P0| first [clear - PB HA1; lia| zlia]| exact RCR| exact RN| exact AOB2| exact MI'| exact C168e|
               exact C104|].
            intros m'' MU'' WM'' MI'' C104''.
            assert (MU1 : FR.munch [(p + 8, p + 172)] m' m'').
            { intros w Hw. apply MU''. cbn [FR.outside] in Hw |- *. destruct Hw as (Hw & _).
              split; [first [clear - Hw; lia| zlia]| exact I]. }
            destruct (comp_hstore ra sp tp fc0 fc' m0 st0 d0 LB LBL lo B X p frame m' m'' d3 PRE0 RP' XIN XSB
                        (proj1 PB) (proj2 PB) FR' FRS ST' MU1 WM'' MI'') as (RP'' & FR'' & ST'').
            pose proof (comp_ibk_eq _ g g3 _ _ (eq_trans EI3 (eq_sym GIN))
                          (comp_ibk_store st0 LB LBL mk m' m'' (Lof dk LBL) p g3 (p + 8) (p + 172) RHk REP'
                             (comp_in_heap_blks _ g g3 LBL BL3 GIH) ltac:(clear; lia) ltac:(clear; lia) MU1)) as IBKs.
            exact (KOK g3 e3 gh' d3 m' m'' fc' (wz CU.CP_238) t0 t1 t2 (wz 1) (wz (GS.gz_avail_out g2)) c2 c3 c4 c5 c6 c7
                     y24 y25 t3 t4 t5 t6 MOD GH DKE3 DS3 DC3 DA3 RP'' FR'' ST'' WM' WM''
                     (comp_ibk_trans _ _ _ _ _ IBK' IBKs) REP' XF3 MU''
                     (fun _ => C104'') (fun H => False_ind _ (H eq_refl))).
          *  
            apply (CU.cp_dend _ p (ZIface.zr_rc zr) (GS.gz_avail_out g2) fl m' F fc');
              [exact P0| first [clear - PB HA1; lia| zlia]| exact RCR| exact RN| exact AOB2| exact FLR| exact F4|
               exact C168e|].
            exact (KOK g3 e3 gh' d3 m' m' fc' (wz CU.CP_238) t0 t1 t2 (wz 4) (wz (GS.gz_avail_out g2)) c2 c3 c4 c5 c6 c7
                     y24 y25 t3 t4 t5 t6 MOD GH DKE3 DS3 DC3 DA3 RP' FR' ST' WM' (FR.wmono_refl psegsUS m') IBK' REP' XF3
                     (FR.munch_refl _ m') (fun H => False_ind _ (F4 H)) (fun _ => eq_refl)).
        +  
          assert (MODEL3 : WM.dloop (ZH.hooksS ZHooksD.G0) (S f) g ext fl rt (ghost_of dk) =
                    WM.dloop (ZH.hooksS ZHooksD.G0) f g3 e3 fl (ZIface.zr_rc zr) (ghost_of d3)).
          { rewrite MODEL'.
            replace (ZIface.zr_rc zr =? WM.ZW_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact RN').
            replace (WM.zlen o =? 0) with false by (symmetry; apply Z.eqb_neq; exact MN).
            rewrite GH. reflexivity. }
          assert (AO3 : GS.gz_avail_out g3 = GS.gz_avail_out g2 - WM.zlen o).
          { unfold g3, comp_dupd. rewrite (in_adv_fst g2 [] c). reflexivity. }
          apply (CU.cp_dloop _ p (ZIface.zr_rc zr) (GS.gz_avail_out g2) (GS.gz_avail_out g2 - WM.zlen o) m' F fc');
            [exact P0| first [clear - PB HA1; lia| zlia]| exact RCR| exact RN| first [clear - AOB2; lia| zlia]|
             first [clear - AOB2 OL0 OL; lia| zlia]| first [clear - MN; lia| zlia]| first [clear - OL; lia| zlia]|
             exact C168'|].
          rewrite <- AO3.
          assert (EQ3 : GS.gz_next_out g3 = GS.GpBuf (q2 + WM.zlen o)).
          { unfold g3, comp_dupd. rewrite (in_adv_fst g2 [] c).
            cbn [GS.gz_next_out GS.gz_set_strm GS.gz_set_out GS.gz_set_next_out GS.gz_set_avail_out GS.gz_set_avail_in
                 GS.gz_set_next_in].
            rewrite EQ2. reflexivity. }
          apply (IH Q ra sp gp tp fc0 fc' m0 st0 d0 LB LBL lo B X p fl (ZIface.zr_rc zr) g3 e3 (ZIface.zr_strm zr) ds' b
                   (WM.splice os q2 o) (q2 + WM.zlen o) (qi + c) bi bsi ki kout frame m' d3 F
                   (wz CU.CP_238) t0 t1 t2 c2 c3 c4 c5 c6 c7 (wz (GS.gz_avail_out g2)) y24 y25 x26 x27 t3 t4 t5 t6);
            [exact PRE0| exact RP'| exact XIN| exact XSB| | exact DS3| exact DC3| exact DA3| exact DKE3| exact FR'|
             exact FRS| exact ST'| rewrite LD3; exact REP'| rewrite LD3; exact (comp_in_heap_blks _ g g3 LBL BL3 GIH)|
             exact WV3| reflexivity| exact EO3| rewrite LD3; exact LK| exact EQ3| exact NK3| exact EI3|
             rewrite LD3; exact LKi| rewrite Z.add_assoc; exact C136'| exact QIR3| exact FLR| exact RCR|
             exact (ENDS3 RN' MN)| | | ].
          * intros b0' k0 a Hb Hn Lk Hr. unfold GSP.gz_owned in Hb. rewrite BL3 in Hb. rewrite LD3 in Lk.
            exact (XOWN b0' k0 a Hb (fun s0 E0 => Hn s0 (eq_trans EI3 (eq_trans (eq_sym GIN) E0))) Lk Hr).
          * intros g' ext' gh'' d' m3 m'' fc'' w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w24 w25 w28 w29 w30 w31
                   EQd GH' DKE' DS' DC' DA' RP'' FR'' ST'' WMa WMb IBKa REPa XFa MUa F4a F4b.
            rewrite LD3 in IBKa.
            apply (KOK g' ext' gh'' d' m3 m'' fc'' w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w24 w25 w28 w29 w30 w31);
              [rewrite MODEL3; exact EQd| exact GH'| exact DKE'| exact DS'| exact DC'| exact DA'| exact RP''| exact FR''|
               exact ST''| exact (FR.wmono_trans psegsUS _ _ _ WM' WMa)| exact WMb|
               exact (comp_ibk_trans _ _ _ _ _ IBK'
                        (comp_ibk_eq _ g g3 _ _ (eq_trans EI3 (eq_sym GIN)) IBKa))|
               rewrite <- LD3; exact REPa|
               exact (comp_xfacts_trans _ _ _ _ _ _ _ g _ _ _ _ _ _ _ XFa BL3 NE3)| exact MUa|
               exact F4a| exact F4b].
          * intros rt' g' ext' gh'' d2 m2 fc2 w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w25 w28 w29 w30 w31
                   EQd RTR' GH' DKE' DS' DC' DA' RP'' FR'' ST'' WMa IBKa REPa XFa C76a.
            rewrite LD3 in IBKa.
            apply (KWR rt' g' ext' gh'' d2 m2 fc2 w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w25 w28 w29 w30 w31);
              [rewrite MODEL3; exact EQd| exact RTR'| exact GH'| exact DKE'| exact DS'| exact DC'| exact DA'| exact RP''|
               exact FR''| exact ST''| exact (FR.wmono_trans psegsUS _ _ _ WM' WMa)|
               exact (comp_ibk_trans _ _ _ _ _ IBK'
                        (comp_ibk_eq _ g g3 _ _ (eq_trans EI3 (eq_sym GIN)) IBKa))|
               rewrite <- LD3; exact REPa|
               exact (comp_xfacts_trans _ _ _ _ _ _ _ g _ _ _ _ _ _ _ XFa BL3 NE3)| exact C76a].
          * intros g' ext' gh'' d' m'' fc'' w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w19 w24 w25 w28 w29 w30 w31
                   EQd GH' DKE' DS' DC' DA' RP'' FR'' ST'' WMa IBKa REPa XFa.
            rewrite LD3 in IBKa.
            apply (KCOR g' ext' gh'' d' m'' fc'' w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w19 w24 w25 w28 w29 w30 w31);
              [rewrite MODEL3; exact EQd| exact GH'| exact DKE'| exact DS'| exact DC'| exact DA'| exact RP''| exact FR''|
               exact ST''| exact (FR.wmono_trans psegsUS _ _ _ WM' WMa)|
               exact (comp_ibk_trans _ _ _ _ _ IBK'
                        (comp_ibk_eq _ g g3 _ _ (eq_trans EI3 (eq_sym GIN)) IBKa))|
               rewrite <- LD3; exact REPa|
               exact (comp_xfacts_trans _ _ _ _ _ _ _ g _ _ _ _ _ _ _ XFa BL3 NE3)]. }
     
    destruct (dl_need g fl rt) eqn:NEED.
    - apply (comp_dl_iter_wrU Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl rt g ext z ds b os q qi bi bsi ki kout
               frame mk dk F x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact PRE0| exact RP| exact XIN| exact XSB| exact XOWN| exact DS| exact DC| exact DA| exact DKE| exact FR|
         exact FRS| exact STk| exact REP| exact GIH| exact MD| exact SZ| exact DR| exact ES| exact EO| exact LK| exact EQ|
         exact BO| exact AOEQ| exact LO| exact SZB| exact DINV| exact GH0| exact CK| exact NIK| exact GIN|
         exact LKi| exact C136| exact QIR| exact AVB| exact LBS| exact BYT| exact INB| exact FLR| exact RTR| exact NEED| |].
      +  
        intros k gh' m2 d2 w1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 KR WR GH DKE2 RP2 DS2 DC2 DA2 FR2 ST2
               WM2 REP2 C762 AG2.
        apply (KWR rt (GS.gz_set_next (wnx g + k) (GS.gz_set_again 0 g)) ext gh' d2 m2 fc w1 w5 w6 w7 w11 w12 w13 w14
                 w15 w16 w17 (wz (blk_addr kout + wno g)) w28 w29 w30 w31);
          [| exact RTR| exact GH| exact DKE2| exact DS2| exact DC2| exact DA2| exact RP2| exact FR2| exact ST2| exact WM2|
           | exact REP2| | exact C762].
        * rewrite (dloop_wr f g ext fl rt (ghost_of dk) false _ gh' NEED WR). reflexivity.
        * apply (comp_ibk_ag st0 LB LBL mk mk m2 (Lof dk LBL) p g RHk REP GIH).
          intros a H1 H2 H3. apply AG2; [exact H1| exact H2| first [clear - H3; lia| zlia]| first [clear - H3; lia| zlia]].
        * unfold DA.comp_xfacts.
          split; [| split; [reflexivity| split; [exact GIN| split; [exists os; exact EO|
            split; [exists qi; split; [exact NIK| split; [| exact QIR]]| intros q0 H0; exists q0; exact H0]]]]].
          -- assert (HX : forall b' os' q', GS.gz_out g = Some (b', os') -> GS.gz_next_out g = GS.GpBuf q' ->
                            GS.gz_next g <= wnx g + k <= q').
             { intros b' os' q' EO' EQ'. rewrite EQ in EQ'. injection EQ' as <-.
               unfold wno, wnx in KR |- *. rewrite EQ in KR. cbn [WM.ptr_off] in KR. first [clear - KR; lia| zlia]. }
             destruct WV as [W|W]; [left; exact (comp_winv_na g ext _ 0 W HX)| right; exact (comp_winv_at_na g ext _ 0 W HX)].
          -- apply (GSP.rw_cells_agree psegsUS mk m2 _ _ C136 WM2). intros a Ha. cbn [cells_size csize] in Ha.
             apply AG2; [first [clear - Ha PB HA1; lia| zlia]| apply XIN, XSB; first [clear - Ha; lia| zlia]|
                         first [clear - Ha; lia| zlia]| first [clear - Ha; lia| zlia]].
      +  
        intros xn ag gh' d3 ds' zr m' fc' y24 y25 t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6 WR XNR GH DKE3 DS3 DC3 DA3
               DG RCR C0 OL OB RP' FR' ST' WM' IBK' REP' C136' C168'.
        exact (AFTER xn ag gh' d3 ds' zr m' fc' y24 y25 t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6
                 (dloop_wr f g ext fl rt (ghost_of dk) true _ gh' NEED WR) XNR GH DKE3 DS3 DC3 DA3 DG RCR C0 OL OB RP' FR'
                 ST' WM' IBK' REP' C136' C168').
    - assert (AOP : GS.gz_avail_out g <> 0).
      { intros A0. unfold dl_need in NEED. rewrite A0 in NEED. discriminate NEED. }
      assert (G2E : comp_g2 g = g) by (unfold comp_g2; rewrite (proj2 (Z.eqb_neq _ _) AOP); reflexivity).
      apply (comp_dl_iter_nowrU Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p fl rt g ext z ds b os q qi bi bsi ki frame
               mk dk F x1 x5 x6 x7 x12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact PRE0| exact RP| exact XIN| exact XSB| exact XOWN| exact DS| exact DC| exact DA| exact FR| exact FRS|
         exact STk| exact REP| exact GIH| exact MD| exact SZ| exact ES| exact EO| exact EQ| exact AOEQ| zlia| exact DINV|
         exact GH0| exact CK| exact NIK| exact GIN| exact LKi| exact C136| exact QIR| exact AVB| exact LBS|
         exact BYT| exact INB| exact FLR| exact RTR| exact NEED| ].
      intros ds' zr m' fc' t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 t3 t4 t5 t6 DG RCR C0 OL OB RP' FR' ST' WM' IBK' REP' C136'
             C168'.
      pose proof (AFTER (GS.gz_next g) (GS.gz_again g) (ghost_of dk) dk ds' zr m' fc' x24 x25 t0 t1 t2 c1 c2 c3 c4 c5 c6
                    c7 t3 t4 t5 t6) as AF.
      rewrite gz_na_eta, G2E in AF.
      apply AF; [| zlia| reflexivity| exact DKE| exact DS| exact DC| exact DA| exact DG| exact RCR| exact C0| exact OL|
                 exact OB| exact RP'| exact FR'| exact ST'| exact WM'| exact IBK'| exact REP'| exact C136'| exact C168'].
      rewrite (dloop_nowr f g ext fl rt (ghost_of dk) NEED). reflexivity.
  Qed.

   
  

  Hypothesis H_DRST : @GzDeflCallSU.gz_deflateReset_stmtU rc gz_defrep.
  Hypothesis BR_DRST : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (z' : ZIface.zstrm) (ds' : DeflateState.deflate_state) (W : list (Z * Z))
      (ni ai no ao : Z),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GS.gz_mode g = GS.GZ_WRITE -> GS.gz_strm g = GS.GzDef z ds ->
    GS.gz_def_blks ds' = GS.gz_def_blks ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds' ->
    FR.munch W m m' -> FR.wmono psegsUS m m' -> (p + 248 <= AddrUS.img_lo \/ AddrUS.img_hi <= p) ->
    FR.disjoint_from W p 136 ->
    (forall k, L (GS.gz_path_blk g) = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bi si k, GS.gz_in g = Some (bi, si) -> L bi = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bm sm k, GS.gz_msg g = GS.GzMsg bm sm -> L bm = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bo so k, GS.gz_out g = Some (bo, so) -> L bo = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zs_cursors m (p + 136) ni ai no ao ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zs_cursors m' (p + 136) ni ai no ao ->
    gz_defrep m' L (p + 136) z' ds' ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p (GS.gz_set_strm (GS.GzDef z' ds') g).

  

  Lemma comp_gzrep_reset0U : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (q : Z),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> FR.wmono psegsUS m m' ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_next_out g = GS.GpBuf q ->
    GS.gz_next g <= q ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 104 <= a < p + 108) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 104) [C4 (wz 0)] ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p (GS.gz_set_reset 0 g).
  Proof.
    intros m m' L p g z ds q REP WM GW ES EQ NQ AG HX.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 104 <= a < p + 108) -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; left; exact Ha).
    assert (RD : GSP.gz_rd g = false) by (unfold GSP.gz_rd; rewrite GW; reflexivity).
    set (g' := GS.gz_set_reset 0 g).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 20 cs0 ++ nth 20 cs0 (CB 0 []) :: skipn 21 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_reset g') rs) = C4 (wz 0)).
      { change (GSP.gz_rd g') with (GSP.gz_rd g). rewrite RD. reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 20 cs0 ++ GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_reset g') rs) :: skipn 21 cs0)
          by reflexivity end.
      rewrite CX.
      apply (cells_upd1 psegsUS m m' p 104 _ _ _ (C4 (wz 0)) CL WM eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 20 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 21 cs0))) with 140 in Ha. apply AGS; clear - Ha; lia.
      - exact HX. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_reset0 g RG)|].
    split.
    { apply (GSP.gzrest_rewin_out psegsUS gz_defrep gz_infrep m' L p g g' pa ma ia oa);
        [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| ].
      - apply (GSP.gzrest_munch psegsUS gz_defrep gz_infrep m m' L p g pa ma ia oa FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H104. apply Hw. unfold GSP.gz_state_w. lia.
      - unfold GSP.gz_win_in, GS.gz_out_live, g'.
        cbn [GS.gz_mode GS.gz_set_reset GS.gz_strm GS.gz_next_out GS.gz_next].
        rewrite GW, ES, EQ. simpl. right. lia. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.

  

  Lemma comp_rcall_stepU :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p : Z) (g : GS.gzst)
           (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q ni ai no ao : Z)
           (frame : list cell) (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      (forall b0 k a, In b0 (GSP.gz_owned g) -> (forall s0, GS.gz_in g <> Some (b0, s0)) -> Lof dk LBL b0 = Some k ->
         blk_addr k <= a < blk_addr k + blk_size k -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 ->
      rw_cells psegsUS mk (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS mk lo (bv_unsigned sp + -96) ->
      GSP.gzrep psegsUS gz_defrep gz_infrep mk (Lof dk LBL) p g -> GSP.gz_in_heap (Lof dk LBL) g LBL ->
      GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 ->
      GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> GS.gz_next_out g = GS.GpBuf q ->
      GS.gz_avail_out g = WM.zlen os - q ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds -> DeflateState.ds_gzhead ds = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds = false ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zs_cursors mk (p + 136) ni ai no ao ->
      (forall (ds' : DeflateState.deflate_state) (zr : ZIface.ZRet) (m' : mem) (fc' : bv 32)
              (t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 : word),
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m ds (ZIface.mkZCall [] 0 z) = (ds', zr) ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv (ZIface.zr_strm zr) ds' ->
         DeflateState.ds_gzhead ds' = 0 ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds' = false ->
         GS.gz_def_blks ds' = GS.gz_def_blks ds ->
         cpost sp tp LB LBL X lo m0 st0 dk m' LBL fc' B ->
         rw_cells psegsUS m' (bv_unsigned sp + -96) frame -> stk psegsUS m' lo (bv_unsigned sp + -96) ->
         FR.wmono psegsUS mk m' -> LM.mem_inv psegsUS m' -> CD.comp_ibk (Lof dk LBL) g mk m' ->
         GSP.gzrep psegsUS gz_defrep gz_infrep m' (Lof dk LBL) p (GS.gz_set_strm (GS.GzDef (ZIface.zr_strm zr) ds') g) ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zs_cursors m' (p + 136) ni ai no ao ->
         evt psegsUS Q (MS (mkR (wz CU.CP_140) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz (p + 136))
                                (wz (ZIface.zr_rc zr)) b1 b2 b3 b4 b5 b6 b7 x18 x19 x20 x21 x22 x23 x24
                                x25 x26 x27 t3 t4 t5 t6)
                         F (wz CU.CP_140) fc' None m' (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR (wz CU.CP_140) (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136))
                             (wz (p + 136)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                             x28 x29 x30 x31)
                      F (wz AddrUS.f_deflateReset) fc None mk (seg_rom psegsUS)).
  Proof.
    intros Q ra sp gp tp fc0 fc m0 st0 d0 LB LBL lo B X p g z ds b os q ni ai no ao frame mk dk F
           x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB XOWN DS DC DA FR FRS STk REP GIH MDW SZ ES EO EQ AOEQ DINV GH0 CK CUR K.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (SC0 & ST0 & LOD & MI0 & SAP & TPR) & (EC0 & EAP1 & EAP2) & _ &
                         HATOP & _) & (HTP & HSP16 & _ & _ & HB47 & _)).
    pose proof RP as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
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
    assert (OBB : In b (GS.gz_blks g)).
    { pose proof (GSP.in_owned_out g b os EO) as H. unfold GSP.gz_owned in H.
      destruct (GS.gz_blks g); [destruct H| right; exact H]. }
     
    destruct (BR_DCALL_PRE mk L p g z ds b os q REP MDW SZ ES EO EQ AOEQ)
      as (ia & NI & kout & j2 & LK & DREP & DSK & _ & _ & _ & Q0 & OSZ & _).
    destruct (LBLK b kout OBB LK) as (IKo & KOP & KOS & KOB).
    destruct (LBLK (GS.gz_self g) ks ltac:(left; reflexivity) Lks) as (IKs & KSP & KSS & KSB).
    pose proof (GZ_RHEAP_IMG st0 (LB ++ LBL) mk ks RHk IKs) as IMGs.
     
    pose proof (@KIT.gzk_pre_k rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 D T ZdStmtDU.ZD_STACK_U 0 96
                  m0 st0 d0 LB LBL ra (wz CU.CP_140) sp tp fc0 lo B X st0 dk mk LBL fc) as CP1.
    specialize (CP1 ltac:(clear; lia) eq_refl
                  ltac:(unfold ZdStmtDU.ZD_STACK_U; clear; lia)
                  ltac:(clear - HD_DEFL; unfold ZdStmtDU.ZD_STACK_U in *; lia)
                  ltac:(clear - HT_ERR; unfold GO.GZERROR_TICKS in *; lia)
                  PRE0 RP XIN DS DC DA ltac:(replace (SP - 96) with (SP + -96) by (clear; lia); exact STk)
                  ltac:(unfold CU.CP_140; rewrite unsigned_lit by (clear; lia); reflexivity)).
    replace (SP - 96) with (SP + -96) in CP1 by (clear; lia).
    pose proof CP1 as ((_ & _ & _ & _ & _ & (_ & STc & LODc & MIc & _ & _) & _ & _ & _ & _) &
                       (_ & HSP16c & HRAc & HFRMc & _ & HPRLc & _)).
    eapply evt_cut.
    { apply (H_DRST L mk F fc (wz CU.CP_140) (wz (SP + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) x11 x12 x13 x14 x15
               x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 lo (p + 136) ni ai no ao z ds).
      - exact DREP.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zd_pre.
        split; [exact MIc|]. split; [exact STc|].
        split; [clear - LODc USP; rewrite ?USP in *; unfold ZdStmtDU.ZD_STACK_U in *; zlia|].
        split; [exact HSP16c|]. split; [exact HRAc| exact HFRMc].
      - exact (BR_STK st0 (LB ++ LBL) mk L p g z ds lo (wz (SP + -96)) GIH2 RHk BS ES HATOP).
      - exact (GZ_PRELRO_IS mk HPRLc).
      - exact HATOP.
      - first [clear - IMGs Aks Nks; lia| zlia].
      - exact CUR. }
     
    try clear HPRLc; try clear HFRMc; try clear MIc; try clear STc; try clear CP1; try clear IKs; try clear IKo; try clear DSK; try clear DREP; try clear j2; try clear NI; try clear ia; try clear OBB; try clear INJ; try clear HIN; try clear ND0; try clear Lks; try clear ks; try clear zr2; try clear zr1; try clear pad2; try clear pad1; try clear ao0; try clear no0; try clear ni0; try clear fn; try clear rs; try clear ef; try clear hw; try clear jk; try clear st; try clear nx; try clear oa; try clear ia0; try clear ma; try clear pa; try clear IDSk; try clear NDk; try clear XPk; try clear LSk; try clear SRk; try clear RPk; try clear LRk; try clear RAk; try clear STkk; try clear MIk; try clear EAP2; try clear EAP1; try clear EC0; try clear SAP; try clear MI0; try clear ST0; try clear SC0; try clear EQ; try clear SZ; try clear GIH; try clear STk; try clear DC; try clear PRE0; try clear x31; try clear x30; try clear x29; try clear x28; try clear x27; try clear x26; try clear x25; try clear x24; try clear x23; try clear x22; try clear x21; try clear x20; try clear x19; try clear x18; try clear x17; try clear x16; try clear x15; try clear x14; try clear x13; try clear x12; try clear x11; try clear x7; try clear x6; try clear x5; try clear F; try clear q; try clear d0; try clear fc0; try clear gp; try clear ra; try clear Q.
    intros ms' POST. revert POST.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m ds (ZIface.mkZCall [] 0 z))
      as [ds' zr] eqn:DG.
    intros POST.
    destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc' & m' & EMS & FRM' & RCR &
                      MU & WMm & MI' & ST' & (DREP' & CUR')).
    subst ms'.
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [unfold CU.CP_140; zlia| reflexivity]) end.
    rewrite USP in MU, ST'.
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvFacts.reset14m_keep z ds DINV GH0 CK) as RK.
    rewrite DG in RK. cbn [fst snd] in RK. destruct RK as (DV' & GH' & CK' & _ & DBLKS).
    assert (DSK' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds')
      by (destruct DV' as (_ & _ & _ & _ & _ & _ & BK); exact BK).
     
    set (W := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds) in MU.
    assert (OUTS : forall a, ~ (lo <= a < SP + -96) -> ~ (X a /\ GC.gz_in_blks (LB ++ LBL) a) ->
                     FR.outside (W ++ [(lo, SP + -96)]) a).
    { intros a Hs Hx. apply comp_outside_app.
      - unfold W, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls. cbn [FR.outside]. split.
        + intros Hp. unfold ZdStmtDU.ZSTRM_SIZE in Hp.
          apply Hx. split; [apply XSB; clear - Hp; lia| apply XIN, XSB; clear - Hp; lia].
        + apply comp_outside_blk_ivls. intros d kd Hd Ld Hr. apply Hx.
          assert (Id : In d (GSP.gz_owned g)) by (apply GSP.in_owned_strm; rewrite ES; exact Hd).
          assert (Nd : forall s0, GS.gz_in g <> Some (d, s0))
            by (intros s0 E0; apply (comp_in_notin_strm g d s0 ND E0); rewrite ES; exact Hd).
          split; [exact (XOWN d kd a Id Nd Ld Hr)| apply XIN; exact (XOWN d kd a Id Nd Ld Hr)].
      - cbn [FR.outside]. split; [| exact I]. exact Hs. }
    assert (LSTD : forall a, GC.gz_in_blks (LB ++ LBL) a -> a < ATOP).
    { intros a (k & Ik & Rk). pose proof (proj2 (proj2 (GZ_RHEAP_BELOW st0 (LB ++ LBL) mk k RHk Ik))). zlia. }
    assert (AGm : forall a, 0 <= a < 2^64 -> ~ (lo <= a < SP + -96) -> ~ (X a /\ GC.gz_in_blks (LB ++ LBL) a) ->
                    m' (wa a) = mk (wa a)).
    { intros a Ha Hs Hx. apply MU. rewrite (LM.wa_unsigned a) by zlia. exact (OUTS a Hs Hx). }
     
    assert (FR' : rw_cells psegsUS m' (SP + -96) frame).
    { apply (GSP.rw_cells_agree psegsUS mk m' _ _ FR WMm). intros a Ha. rewrite FRS in Ha.
      apply AGm; [first [clear - Ha SPR LOD HATOP HA0 HD_WRITE; lia| zlia]| first [clear - Ha; lia| zlia]|
                  intros (_ & Hl); pose proof (LSTD a Hl) as HL; first [clear - Ha HATOP LOD HL HD_WRITE; lia| zlia]]. }
    assert (STF' : stk psegsUS m' lo SP).
    { pose proof (FR.stk_of_rw_cells psegsUS m' _ _ FR') as SKf. rewrite FRS in SKf.
      replace (SP + -96 + Z.of_nat 96) with SP in SKf by zlia.
      exact (FR.stk_merge psegsUS m' lo (SP + -96) SP ST' SKf ltac:(zlia)). }
     
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    pose proof (@KIT.gzk_store_cpost rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    assert (RPd : cpost sp tp LB LBL X lo m0 st0 dk m' LBL fc B).
    { apply (STORE sp tp LB LBL X lo m0 st0 dk mk LBL fc B dk m' RP HTP HATOP ltac:(zlia) HSPB BLW WMm MI' STF');
        [| | | reflexivity| reflexivity| reflexivity| reflexivity].
      - intros x Hx1 Hx2 Hx3. apply MU. apply OUTS; [first [clear - Hx1; lia| zlia]| exact Hx2].
      - apply (SCP.sys_cells_magree psegsUS SYS_B (fun a => FR.outside (W ++ [(lo, SP + -96)]) a) mk m' _);
          [| | exact SCk].
        + intros a Ha HP. split; [apply MU; rewrite (LM.wa_unsigned a) by zlia; exact HP| apply WMm].
        + intros a Ha. apply OUTS.
          * intros Hs. assert (Ht : GC.gz_tsys SYS_B tp a) by (unfold GC.gz_tsys; left; exact Ha).
            rewrite HTP in Ht. pose proof (GZ_TSYS_BELOW _ Ht). zlia.
          * intros (_ & Hl).
            destruct (comp_listed_apart st0 (LB ++ LBL) m0 a 1 HR0
                        ltac:(intros y Hy; replace y with a by (clear - Hy; lia); exact Hl) ltac:(clear; lia)
                        (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
              as [Hap|Hap];
              first [clear - Hap Ha; unfold TS.PLAN_TAB, TS.SYS_END in *; lia|
                     unfold TS.PLAN_TAB, TS.SYS_END in *; zlia].
      - apply (GSP.rw_cells_agree psegsUS mk m' _ _ ECk WMm). intros a Ha. cbn [cells_size csize] in Ha.
        assert (Ht : GC.gz_tsys SYS_B tp a)
          by (unfold GC.gz_tsys; right; first [clear - Ha; lia| unfold errno_addr in Ha |- *; clear - Ha; lia| zlia]).
        pose proof Ht as Ht0. rewrite HTP in Ht0. pose proof (GZ_TSYS_BELOW _ Ht0) as HtB.
        apply AGm; [first [clear - Ha TPRg TPR; unfold errno_addr in Ha; lia| zlia]| first [clear - HtB HATOP; lia| zlia]|].
        intros (_ & Hl).
        destruct (comp_listed_apart st0 (LB ++ LBL) m0 a 1 HR0
                    ltac:(intros y Hy; replace y with a by (clear - Hy; lia); exact Hl) ltac:(clear; lia)
                    (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [Hap|Hap];
          first [clear - Hap Ha HTP; rewrite <- HTP in Hap; lia| rewrite <- HTP in *; zlia]. }
    assert (RPf : cpost sp tp LB LBL X lo m0 st0 dk m' LBL fc' B).
    { destruct RPd as (DPd & (_ & BRKd) & NDd & IDSd). exact (conj DPd (conj (conj FRM' BRKd) (conj NDd IDSd))). }
     
    destruct (BR_DWIN st0 (LB ++ LBL) mk L p g z ds b os kout (blk_size kout) 0 lo (SP + -96) GIH2 RHk APTg BS ES EO LK
                ltac:(clear - KOS; lia) ltac:(clear; lia) ltac:(clear; lia) HATOP) as (DJS & DJP & DJI & DJM & DJO).
    pose proof (BR_DRST mk m' L p g z ds (ZIface.zr_strm zr) ds' (W ++ [(lo, SP + -96)]) ni ai no ao
                  REP MDW ES DBLKS DSK' MU WMm ltac:(first [clear - IMGs Aks Nks; lia| zlia])
                  (comp_disj_drop_mid _ _ _ _ _ DJS)
                  (fun k Lk => comp_disj_drop_mid _ _ _ _ _ (DJP k Lk))
                  (fun bi si k E Lk => comp_disj_drop_mid _ _ _ _ _ (DJI bi si k E Lk))
                  (fun bm sm k E Lk => comp_disj_drop_mid _ _ _ _ _ (DJM bm sm k E Lk))) as REP'.
    specialize (REP' ltac:(intros bo so k Eo Lo; rewrite EO in Eo; injection Eo as <- <-; rewrite LK in Lo;
                           injection Lo as <-; exact (comp_disj_drop_mid _ _ _ _ _ DJO))).
    specialize (REP' CUR CUR' DREP').
     
    assert (IBK : CD.comp_ibk L g mk m').
    { intros b1 s1 k1 a E1 L1 Ra.
      assert (IB1 : In b1 (GS.gz_blks g)).
      { pose proof (GSP.in_owned_in g b1 s1 E1) as H. unfold GSP.gz_owned in H.
        destruct (GS.gz_blks g); [destruct H| right; exact H]. }
      destruct (LBLK b1 k1 IB1 L1) as (_ & K1P & _ & K1B).
      apply MU. rewrite (LM.wa_unsigned a) by (first [clear - Ra K1P K1B HA1; lia| zlia]).
      exact (FR.disjoint_outside _ _ _ a (comp_disj_drop_mid _ _ _ _ _ (DJI b1 s1 k1 E1 L1)) Ra). }
    exact (K ds' zr m' fc' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ltac:(first [exact DG| reflexivity])
             DV' GH' CK' DBLKS RPf FR' ST' WMm MI' IBK REP' CUR').
  Qed.

   
  Lemma comp_winv_at_wokc : forall (g : GS.gzst) (ext : list Z) (a : Z), WR.gz_wokwc g -> GS.gz_size g <> 0 ->
    GS.gz_direct g = 0 -> GS.gz_next_in g = GS.GpAt a -> 0 <= GS.gz_avail_in g < 2 ^ 31 ->
    a + GS.gz_avail_in g < 2 ^ 63 -> GS.gz_avail_in g <= Z.of_nat (length ext) -> WM.byte_list ext ->
    comp_winv_at g ext.
  Proof.
    intros g ext a (WK & WX) SZ DR NIQ AV AT AL BL.
    pose proof WK as (MDW & W2 & W8 & _ & _ & _ & _ & _ & _ & SN).
    destruct (SN SZ) as (SZW & (bi & bsi & GIN & LBI & BLI) & _ & _ & DR0C).
    destruct (DR0C DR) as (b & os & z & ds & qo & EO & LO & BO & ES & GZH & _ & _ & _ & EQ & NX0 & NXQ & QS & AO).
    pose proof WX as (_ & WXS & _).
    destruct (WXS z ds ES) as (CK & WXR).
    assert (DINV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z ds).
    { repeat match type of WXR with _ /\ _ => destruct WXR as (_ & WXR) end. exact WXR. }
    split; [exact MDW|]. split; [exact SZ|]. split; [exact SZW|]. split; [exact DR|]. split; [exact W8|].
    split; [exists z, ds; split; [exact ES| split; [exact DINV| split; [exact GZH| exact CK]]]|].
    split.
    { exists b, os, qo. split; [exact EO|]. split; [rewrite SZW; exact LO|]. split; [exact BO|]. split; [exact EQ|].
      split; [split; [exact NX0| exact NXQ]|]. split; [exact QS| exact AO]. }
    split.
    { exists bi, bsi, a. split; [exact GIN|]. split; [exact LBI|]. split; [exact BLI|]. split; [exact NIQ|].
      split; [exact AV|]. split; [exact AT|]. split; [exact AL| exact BL]. }
    unfold WM.in_src. rewrite NIQ. unfold WM.zfirst. rewrite length_firstn. lia.
  Qed.
   
  Lemma comp_winv_at_strm : forall g ext z ds z' ds',
    comp_winv_at g ext -> GS.gz_strm g = GS.GzDef z ds ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDinvDef.gz_dinv z' ds' -> DeflateState.ds_gzhead ds' = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds' = false ->
    comp_winv_at (GS.gz_set_reset 0 (GS.gz_set_strm (GS.GzDef z' ds') g)) ext.
  Proof.
    intros g ext z ds z' ds' (MD & SZ & SW & DR & W2 & STRM & OUT & INB & LBS) ES DV GH CK.
    split; [exact MD|]. split; [exact SZ|]. split; [exact SW|]. split; [exact DR|]. split; [exact W2|].
    split; [exists z', ds'; split; [reflexivity| split; [exact DV| split; [exact GH| exact CK]]]|].
    split; [exact OUT|]. split; [exact INB| exact LBS].
  Qed.

  

  Hypothesis GZ_FL_ENDS : forall (flush : Z) (g : GS.gzst) (ext : list Z), 0 <= flush <= 5 -> WR.gz_wokwc g ->
    GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> 0 <= GS.gz_avail_in g < 2 ^ 32 ->
    negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
    length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g) -> Forall (fun b => 0 <= b < 256) (WM.in_src g ext) ->
    comp_fl_endsx flush (WM.dfuel (comp_g0 g)) (comp_g0 g) ext = true.

  

  Lemma comp_walk_124U :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 fc : bv 32) (m : mem) (st : PState) (d : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p flush : Z) (ext : list Z) (g : GS.gzst)
           (frame : list cell) (m1 : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      0 <= flush <= 5 ->
      cpre D T m st d LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m st dk m1 LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      (forall b0 k a, In b0 (GSP.gz_owned g) -> (forall s0, GS.gz_in g <> Some (b0, s0)) -> Lof dk LBL b0 = Some k ->
         blk_addr k <= a < blk_addr k + blk_size k -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d -> DState.d_cfg dk = DState.d_cfg d ->
      DState.d_alloc_n dk = DState.d_alloc_n d -> dk = ZK.zexit (ghost_of dk) d ->
      rw_cells psegsUS m1 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS m1 lo (bv_unsigned sp + -96) ->
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m1 dk LBL p g ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 ->
      negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
      (forall a, GS.gz_next_in g = GS.GpAt a -> 0 < GS.gz_avail_in g ->
         0 < a /\ GS.gz_avail_in g < 2 ^ 31 /\ a + GS.gz_avail_in g < 2 ^ 63
         /\ bytes_at psegsUS m a (map (Z_to_bv 8) (WM.zfirst (GS.gz_avail_in g) ext)) /\ WM.byte_list ext
         /\ GS.gz_avail_in g <= Z.of_nat (length ext)
         /\ GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (GS.gz_avail_in g)
         /\ (forall x, a <= x < a + GS.gz_avail_in g -> ~ X x)) ->
      ((forall a, GS.gz_next_in g <> GS.GpAt a) \/ GS.gz_avail_in g = 0 -> ext = []) ->
      comp_entry_gpat0 LB sp tp (Lof dk LBL) p g ->
      (forall (bi : N) (bsi : list Z) (ki : block) (b : N) (os : list Z)
              (g' : GS.gzst) (ext' : list Z) (gh' : ZH.zgS) (d' : DS) (m3 m' : mem) (fc' : bv 32)
              (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y24 y25 y28 y29 y30 y31 : word),
         GS.gz_in g = Some (bi, bsi) -> Lof dk LBL bi = Some ki -> GS.gz_out g = Some (b, os) ->
         WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ghost_of dk)
           = Prog.MRet ((WM.CoOk, g', ext'), gh') ->
         gh' = ghost_of d' -> d' = ZK.zexit (ghost_of d') d ->
         DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
         DState.d_alloc_n d' = DState.d_alloc_n d ->
         cpost sp tp LB LBL X lo m st d' m' LBL fc' B ->
         rw_cells psegsUS m' (bv_unsigned sp + -96) frame -> stk psegsUS m' lo (bv_unsigned sp + -96) ->
         FR.wmono psegsUS m1 m3 -> FR.wmono psegsUS m3 m' -> CD.comp_ibk (Lof dk LBL) g m1 m' ->
         GSP.gzrep psegsUS gz_defrep gz_infrep m3 (Lof dk LBL) p g' ->
         comp_xfacts (comp_strlist LB LBL) sp tp X m m3 p g g' ext' bi bsi ki b ->
         FR.munch [(p + 104, p + 108)] m3 m' ->
         (flush = 4 -> rw_cells psegsUS m' (p + 104) [C4 (wz 1)]) -> (flush <> 4 -> m' = m3) ->
         evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) y10 y11 y12 y13
                                y14 y15 y16 y17 (wz flush) (wz 0) (wz (-2)) (wz (2^31 - 1)) (wz (2^31))
                                (wz (if flush =? 4 then 0 else 1)) y24 y25 x26 x27 y28 y29 y30 y31)
                         F (wz CU.CP_2d4) fc' None m' (seg_rom psegsUS))) ->
      (forall (bi : N) (bsi : list Z) (ki : block) (b : N) (os : list Z)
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
         rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> stk psegsUS m2 lo (bv_unsigned sp + -96) ->
         FR.wmono psegsUS m1 m2 -> CD.comp_ibk (Lof dk LBL) g m1 m2 ->
         GSP.gzrep psegsUS gz_defrep gz_infrep m2 (Lof dk LBL) p g' ->
         comp_xfacts (comp_strlist LB LBL) sp tp X m m2 p g g' ext' bi bsi ki b ->
         rw_cells psegsUS m2 (p + 76) [C4 (wz 0)] ->
         evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz (-1)) y11 y12
                                y13 y14 y15 y16 y17 (wz flush) (wz (bv_unsigned tp + -164)) (wz (-2)) (wz (2^31 - 1))
                                (wz (2^31)) (wz (if flush =? 4 then 0 else 1)) (wz rt') y25 x26 x27 y28 y29 y30 y31)
                         F (wz CU.CP_280) fc2 None m2 (seg_rom psegsUS))) ->
      (forall (bi : N) (bsi : list Z) (ki : block) (b : N) (os : list Z)
              (g' : GS.gzst) (ext' : list Z) (gh' : ZH.zgS) (d' : DS) (m' : mem) (fc' : bv 32)
              (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31 : word),
         GS.gz_in g = Some (bi, bsi) -> Lof dk LBL bi = Some ki -> GS.gz_out g = Some (b, os) ->
         WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g)) (comp_g0 g) ext flush 0 (ghost_of dk)
           = Prog.MRet ((WM.CoCorrupt, g', ext'), gh') ->
         gh' = ghost_of d' -> d' = ZK.zexit (ghost_of d') d ->
         DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
         DState.d_alloc_n d' = DState.d_alloc_n d ->
         cpost sp tp LB LBL X lo m st d' m' LBL fc' B ->
         rw_cells psegsUS m' (bv_unsigned sp + -96) frame -> stk psegsUS m' lo (bv_unsigned sp + -96) ->
         FR.wmono psegsUS m1 m' -> CD.comp_ibk (Lof dk LBL) g m1 m' ->
         GSP.gzrep psegsUS gz_defrep gz_infrep m' (Lof dk LBL) p g' ->
         comp_xfacts (comp_strlist LB LBL) sp tp X m m' p g g' ext' bi bsi ki b ->
         evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz (-2)) y11 y12
                                y13 y14 y15 y16 y17 (wz flush) y19 (wz (-2)) (wz (2^31 - 1)) (wz (2^31))
                                (wz (if flush =? 4 then 0 else 1)) y24 y25 x26 x27 y28 y29 y30 y31)
                         F (wz CU.CP_30c) fc' None m' (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) x10 x11 x12 x13 x14 x15
                             x16 x17 (wz flush) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (wz CU.CP_124) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros Q ra sp gp tp fc0 fc m st d LB LBL lo B X p flush ext g frame m1 dk F
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           FLR PRE RP1 XIN XSB XOWN DS DC DA DKE FR1 FRS ST1 WH SZ DR0 RSN GPA EX0 EG0 KOK KWR KCOR.
    pose proof WH as (MD & REP1 & HV & (WKC & NI) & HIN).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof RP1 as ((MI1 & _ & _ & RH1 & _) & _).
    pose proof WKC as ((MDW & W2 & W8 & _ & _ & _ & RSR & _ & _ & SN) & WX).
    destruct (SN SZ) as (SZW & (bi & bsi & GIN & LBI & BLI) & NIC & _ & DR0C).
    destruct (DR0C DR0) as (b & os & z & ds & qo & EO & LO & BO & ES & GZH & _ & _ & _ & EQ & NX0 & NXQ & QS & AO).
    destruct (NI SZ) as (bi' & bsi' & ki & Ein & LKi & C136v).
    rewrite GIN in Ein. injection Ein as <- <-.
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    pose proof HIN as (ND0 & HINb & INJ).
    assert (IBB : In bi (GS.gz_blks g)).
    { pose proof (GSP.in_owned_in g bi bsi GIN) as H. unfold GSP.gz_owned in H.
      destruct (GS.gz_blks g); [destruct H| right; exact H]. }
    destruct (HINb bi IBB) as (k1 & Lk1 & Ik1). rewrite LKi in Lk1. injection Lk1 as <-.
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m1 ki RH1 ltac:(apply in_or_app; right; exact Ik1)) as (KA0 & KS0 & KB0).
    pose proof REP1 as (pa & ma & iaw & oa & nx & stw & jk & hw & efw & rs & fn & nirep & no & ao & pad1 & pad2 & zr1
                       & zr2 & BS & CL & _ & _ & _ & _ & _ & (Hpb & Hpc & Hmsg & Hbuf & Hs) & _ & _ & APT).
    assert (BU : GSP.gz_bufs g = true) by (unfold GSP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
    destruct (Hbuf BU) as (BI & _). rewrite GIN in BI.
    destruct BI as ((k' & Lk' & HA' & Hn') & _). rewrite LKi in Lk'. injection Lk' as <-.
    pose proof BS as (ks & Lks & Aks & Nks).
    destruct (HINb (GS.gz_self g) ltac:(left; reflexivity)) as (ks' & Lks' & Iks'). rewrite Lks in Lks'.
    injection Lks' as <-.
    assert (P0 : 0 < p).
    { pose proof (GZ_RHEAP_POS st (LB ++ LBL) m1 ks RH1 ltac:(apply in_or_app; right; exact Iks')) as POS. zlia. }
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m1 _ LB LBL p g p RH1 REP1 HIN ltac:(left; clear; zlia)).
      assert (H1 := comp_gzfp_below_r st m1 _ LB LBL p g (p + 247) RH1 REP1 HIN ltac:(left; clear; zlia)).
      clear - H0 H1. zlia. }
    assert (AV0 : 0 <= GS.gz_avail_in g).
    { destruct (comp_fields m1 _ p g REP1) as (_ & _ & _ & RG).
      unfold GS.gz_ranges, GS.gz_u32, GS.gz_s32, GS.gz_s64 in RG. zlia. }
    cbn [GSP.c8] in C136v.
     
    assert (POS : exists qi, comp_nik3 g (blk_addr ki) qi
                    /\ rw_cells psegsUS m1 (p + 136) [C8 (wz (blk_addr ki + qi))]
                    /\ comp_inroom (comp_strlist LB LBL) sp tp X m g ext ki qi
                    /\ (comp_winv g ext \/ comp_winv_at g ext)).
    { destruct (GS.gz_next_in g) as [q|a] eqn:NQ.
      -  
        assert (EX : ext = []) by (apply EX0; left; intros a Ha; try rewrite NQ in Ha; discriminate Ha).
        subst ext.
        assert (QB : 0 <= q /\ q + GS.gz_avail_in g <= 2 * GS.gz_want g).
        { destruct NIC as [(a & Ha)|[(A0 & q' & Hq & Q0)|(q' & Hq & Q0 & AP & QB)]].
          - try rewrite NQ in Ha. discriminate Ha.
          - try rewrite NQ in Hq. injection Hq as <-. clear - A0 Q0. lia.
          - try rewrite NQ in Hq. injection Hq as <-. clear - Q0 AP QB. lia. }
        exists q. split; [left; left; split; [exact NQ| exact (proj1 QB)]|].
        split; [try rewrite NQ in C136v; cbn [GSP.gz_ptr_val] in C136v; exact C136v|].
        split; [unfold DA.comp_inroom; rewrite NQ; cbv beta iota; unfold WM.zlen in LBI;
                first [clear - QB LBI Hn'; lia| zlia]|].
        left. exact (comp_winv_wokc g q WKC SZ DR0 (or_introl NQ)).
      - destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [A0|AP].
        +  
          assert (EX : ext = []) by (apply EX0; right; exact A0). subst ext.
          assert (ESRC : WM.in_src g [] = []) by (unfold WM.in_src; rewrite NQ, A0; reflexivity).
          destruct (EG0 a ltac:(first [exact NQ| reflexivity]) A0) as [AZ|(n0 & N0 & AP0 & A63 & SK & _)].
          * subst a. exists (- blk_addr ki).
            split; [left; right; split; [exact NQ| split; [exact A0| clear; lia]]|].
            split; [try rewrite NQ in C136v; cbn [GSP.gz_ptr_val] in C136v;
                    replace (blk_addr ki + - blk_addr ki) with 0 by (clear; lia); exact C136v|].
            split; [unfold DA.comp_inroom; rewrite NQ; left; split; [exact A0| clear; lia]|].
            left. exact (comp_winv_wokc g 0 WKC SZ DR0 (or_intror (conj NQ (conj A0 eq_refl)))).
          * exists (a - blk_addr ki).
            assert (EA : blk_addr ki + (a - blk_addr ki) = a) by (clear; lia).
            split; [right; rewrite EA; split; [exact NQ| intros H; rewrite A0 in H; clear - H; lia]|].
            split; [try rewrite NQ in C136v; cbn [GSP.gz_ptr_val] in C136v; rewrite EA; exact C136v|].
            split.
            { unfold DA.comp_inroom. rewrite NQ. right. exists a, n0. rewrite EA.
              split; [exact N0|]. split; [exact AP0|]. split; [clear; lia|]. split; [rewrite A0; clear - N0; lia|].
              split; [exact A63|]. split; [exact SK|]. split; [intros H; rewrite A0 in H; clear - H; lia|].
              rewrite ESRC. apply LM.bytes_at_nil. clear - AP0 A63 N0; lia. }
            right. apply (comp_winv_at_wokc g [] a WKC SZ DR0 NQ); [rewrite A0; clear; lia| rewrite A0; clear - A63 N0; lia|
                                                                   rewrite A0; cbn; clear; lia| constructor].
        +  
          assert (APs : 0 < GS.gz_avail_in g) by (clear - AV0 AP; lia).
          destruct (GPA a ltac:(first [exact NQ| reflexivity]) APs) as (AP0 & AVL & A63 & BYa & BLe & ALe & SK & NX).
          exists (a - blk_addr ki).
          assert (EA : blk_addr ki + (a - blk_addr ki) = a) by (clear; lia).
          split; [right; rewrite EA; split; [exact NQ| intros _; exact AP0]|].
          split; [try rewrite NQ in C136v; cbn [GSP.gz_ptr_val] in C136v; rewrite EA; exact C136v|].
          split.
          { unfold DA.comp_inroom. rewrite NQ. right. exists a, (GS.gz_avail_in g). rewrite EA.
            split; [exact APs|]. split; [exact AP0|]. split; [clear; lia|]. split; [clear; lia|].
            split; [exact A63|]. split; [exact SK|]. split; [intros _; exact NX|].
            unfold WM.in_src. rewrite NQ. exact BYa. }
          right. exact (comp_winv_at_wokc g ext a WKC SZ DR0 NQ ltac:(clear - AV0 AVL; lia) A63 ALe BLe). }
    destruct POS as (qi & NIK & C136 & QIR & WV).
     
    assert (OBO : In b (GSP.gz_owned g)) by exact (GSP.in_owned_out g b os EO).
    assert (OBB : In b (GS.gz_blks g))
      by (unfold GSP.gz_owned in OBO; destruct (GS.gz_blks g); [destruct OBO| right; exact OBO]).
    destruct (HINb b OBB) as (kout & LK & _).
    destruct (comp_wcells m1 _ p g z ds b os qo kout REP1 MDW SZ DR0 ES EO LK EQ)
      as (_ & _ & _ & _ & C160 & C168 & _ & _ & _ & _ & _).
    destruct (comp_rfcells m1 _ p g REP1 MDW) as (C104 & _).
    destruct (comp_fields m1 _ p g REP1) as (_ & _ & C144 & _).
    assert (AOB : 0 <= GS.gz_avail_out g < 2^31) by (clear - AO QS NXQ NX0 SZW W8; lia).
    pose proof (comp_winvx_wcm g ext WV) as (_ & _ & _ & _ & _ & (z0 & ds0 & ES0 & DINV & GH0 & CK) & _ & AVR & LBSw & BYTw).
    rewrite ES in ES0. injection ES0 as <- <-.
     
    assert (ENDS : comp_fl_endsx flush (WM.dfuel (comp_g0 g)) (comp_g0 g) ext = true)
      by exact (GZ_FL_ENDS flush g ext FLR WKC SZ DR0 ltac:(clear - AVR; lia) RSN LBSw BYTw).
    destruct (Z.eq_dec (GS.gz_reset g) 0) as [RS0|RS1].
    {  
      rewrite (comp_g0_0 g RS0) in ENDS, KOK, KWR, KCOR. rewrite RS0 in C104.
      apply (CU.cp_rs0 _ p m1 F fc); [exact P0| clear - PB HAH; lia| exact C104|].
      apply (CU.cp_dsu _ p flush (GS.gz_avail_out g) m1 F fc); [exact P0| clear - PB HAH; lia| exact FLR| exact AOB|
                                                                exact C168|].
      intros y12.
      apply (comp_dloopdU (WM.dfuel g) Q ra sp gp tp fc0 fc m st d LB LBL lo B X p flush 0 g ext z ds b os qo qi bi bsi ki
               kout frame m1 dk F x1 x5 x6 x7 y12 x13 x14 x15 x16 x17 x19 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact PRE| exact RP1| exact XIN| exact XSB| exact XOWN| exact DS| exact DC| exact DA| exact DKE| exact FR1|
         exact FRS| exact ST1| exact REP1| exact HIN| exact WV| exact ES| exact EO| exact LK| exact EQ| exact NIK|
         exact GIN| exact LKi| exact C136| exact QIR| exact FLR| clear; lia| exact ENDS| | | ].
      - intros g' ext' gh' d' m3 m' fc' y1 y5 y6 y7 y10 y11 y12' y13 y14 y15 y16 y17 y24 y25 y28 y29 y30 y31
               EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa WMb IBKa REPa XFa MUa F4a F4b.
        exact (KOK bi bsi ki b os g' ext' gh' d' m3 m' fc' y1 y5 y6 y7 y10 y11 y12' y13 y14 y15 y16 y17 y24 y25
                 y28 y29 y30 y31 GIN LKi EO EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa WMb IBKa REPa XFa MUa F4a F4b).
      - intros rt' g' ext' gh' d2 m2 fc2 y1 y5 y6 y7 y11 y12' y13 y14 y15 y16 y17 y25 y28 y29 y30 y31
               EQd RTR GH DKE' DS' DC' DA' RP' FR' ST' WMa IBKa REPa XFa C76a.
        exact (KWR bi bsi ki b os rt' g' ext' gh' d2 m2 fc2 y1 y5 y6 y7 y11 y12' y13 y14 y15 y16 y17 y25 y28 y29 y30
                 y31 GIN LKi EO EQd RTR GH DKE' DS' DC' DA' RP' FR' ST' WMa IBKa REPa XFa C76a).
      - intros g' ext' gh' d' m' fc' y1 y5 y6 y7 y11 y12' y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31
               EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa IBKa REPa XFa.
        exact (KCOR bi bsi ki b os g' ext' gh' d' m' fc' y1 y5 y6 y7 y11 y12' y13 y14 y15 y16 y17 y19 y24 y25 y28 y29
                 y30 y31 GIN LKi EO EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa IBKa REPa XFa). }
     
    assert (RSV : GS.gz_reset g = 1) by (destruct RSR as [H|H]; [contradiction| exact H]).
    assert (DAT : GS.gz_avail_in g <> 0 \/ flush <> 0).
    { revert RSN. replace (GS.gz_reset g =? 0) with false by (symmetry; apply Z.eqb_neq; exact RS1).
      cbn [negb andb].
      destruct (Z.eqb_spec (GS.gz_avail_in g) 0) as [A0|A0]; [| intros _; left; exact A0].
      destruct (Z.eqb_spec flush WM.ZW_NO_FLUSH) as [F0|F0]; [intros H; cbn in H; discriminate H|].
      intros _; right; exact F0. }
    assert (LOR : 0 < Z.lor (GS.gz_avail_in g) flush < 2^64).
    { destruct (lor_lt_pow2 (GS.gz_avail_in g) flush 64 ltac:(clear - AVR; lia) ltac:(clear - FLR; lia)) as (L0 & L1).
      split; [| exact L1].
      destruct (Z.eq_dec (Z.lor (GS.gz_avail_in g) flush) 0) as [E|E]; [| clear - L0 E; lia].
      apply zb_lor_eq0 in E. destruct E as (E1 & E2). destruct DAT as [D1|D1]; contradiction. }
    rewrite RSV in C104.
    apply (CU.cp_rsc _ p 1 (GS.gz_avail_in g) flush m1 F fc);
      [exact P0| clear - PB HAH; lia| clear; lia| clear; lia| exact AVR| exact FLR| exact LOR| exact C104| exact C144|].
    assert (AOEQ : GS.gz_avail_out g = WM.zlen os - qo) by (clear - AO LO SZW; lia).
    assert (CUR1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zs_cursors m1 (p + 136) (blk_addr ki + qi)
                     (GS.gz_avail_in g) (blk_addr kout + qo) (GS.gz_avail_out g)).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zs_cursors.
      split; [| split; [| split]].
      - match goal with |- rw_cells _ _ ?a _ => replace a with (p + 136) by (cbn; clear; lia) end. exact C136.
      - match goal with |- rw_cells _ _ ?a _ => replace a with (p + 144) by (cbn; clear; lia) end. exact C144.
      - match goal with |- rw_cells _ _ ?a _ => replace a with (p + 160) by (cbn; clear; lia) end. exact C160.
      - match goal with |- rw_cells _ _ ?a _ => replace a with (p + 168) by (cbn; clear; lia) end. exact C168. }
     
    apply (comp_rcall_stepU Q ra sp gp tp fc0 fc m st d LB LBL lo B X p g z ds b os qo (blk_addr ki + qi)
             (GS.gz_avail_in g) (blk_addr kout + qo) (GS.gz_avail_out g) frame m1 dk F
             x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 (wz flush) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
      [exact PRE| exact RP1| exact XIN| exact XSB| exact XOWN| exact DS| exact DC| exact DA| exact FR1|
       exact FRS| exact ST1| exact REP1| exact HIN| exact MDW| exact SZ| exact ES| exact EO| exact EQ| exact AOEQ|
       exact DINV| exact GZH| exact CK| exact CUR1|].
    intros ds' zr m2 fc2 u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 DG DV' GH' CK' DBL RP2 FR2 ST2 WM2 MI2 IBK2 REP2 CUR2.
    rewrite (comp_g0_rst g z ds ds' zr RS1 ES DG) in ENDS, KOK, KWR, KCOR.
    set (g1 := GS.gz_set_strm (GS.GzDef (ZIface.zr_strm zr) ds') g) in *.
    set (g0 := GS.gz_set_reset 0 g1) in *.
    assert (BL1 : GS.gz_blks g1 = GS.gz_blks g) by exact (comp_blks_strm g z ds _ ds' ES DBL).
    assert (BL0 : GS.gz_blks g0 = GS.gz_blks g) by exact BL1.
    assert (HIN1 : GSP.gz_in_heap (Lof dk LBL) g1 LBL) by exact (comp_in_heap_blks _ g g1 LBL BL1 HIN).
    pose proof RP2 as ((_ & _ & _ & RH2 & _) & _).
    destruct CUR2 as (C136r & _ & _ & C168r).
    assert (C1362 : rw_cells psegsUS m2 (p + 136) [C8 (wz (blk_addr ki + qi))])
      by (match type of C136r with rw_cells _ _ ?a _ => replace (p + 136) with a by (cbn; clear; lia) end; exact C136r).
    assert (C1682 : rw_cells psegsUS m2 (p + 168) [C4 (wz (GS.gz_avail_out g))])
      by (match type of C168r with rw_cells _ _ ?a _ => replace (p + 168) with a by (cbn; clear; lia) end; exact C168r).
     
    destruct (comp_rfcells m2 _ p g1 REP2 MDW) as (C104r & _).
    apply (CU.cp_rsd _ p (wz (GS.gz_reset g1)) m2 F fc2); [exact P0| clear - PB HAH; lia| exact MI2| exact C104r|].
    intros m3 MU3 WM3 MI3 C1043.
    assert (REP3 : GSP.gzrep psegsUS gz_defrep gz_infrep m3 (Lof dk LBL) p g0).
    { apply (comp_gzrep_reset0U m2 m3 (Lof dk LBL) p g1 (ZIface.zr_strm zr) ds' qo REP2 WM3 MDW eq_refl EQ NXQ);
        [| exact C1043].
      intros a Hfp Ha.
      pose proof (comp_gzfp_below_r st m2 _ LB LBL p g1 a RH2 REP2 HIN1 Hfp) as Hb.
      apply MU3. rewrite (LM.wa_unsigned a) by (clear - Hb HAH; lia). cbn [FR.outside]. split; [exact Ha| exact I]. }
    assert (MU3' : FR.munch [(p + 8, p + 172)] m2 m3).
    { intros x Hx. apply MU3. cbn [FR.outside] in Hx |- *. destruct Hx as (Hx & _). split; [clear - Hx; lia| exact I]. }
    destruct (comp_hstore ra sp tp fc0 fc2 m st d LB LBL lo B X p frame m2 m3 dk
                PRE RP2 XIN XSB ltac:(clear - PB; lia) ltac:(clear - PB; lia) FR2 FRS ST2 MU3' WM3 MI3)
      as (RP3 & FR3 & ST3).
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 104 <= a < p + 108) -> m3 (wa a) = m2 (wa a)).
    { intros a Ha Hn. apply MU3. rewrite (LM.wa_unsigned a) by exact Ha. cbn [FR.outside]. split; [exact Hn| exact I]. }
    assert (C1363 : rw_cells psegsUS m3 (p + 136) [C8 (wz (blk_addr ki + qi))]).
    { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ C1362 WM3). intros a Ha. cbn [cells_size csize] in Ha.
      apply AG3; clear - Ha PB HAH; lia. }
    assert (C1683 : rw_cells psegsUS m3 (p + 168) [C4 (wz (GS.gz_avail_out g))]).
    { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ C1682 WM3). intros a Ha. cbn [cells_size csize] in Ha.
      apply AG3; clear - Ha PB HAH; lia. }
     
    assert (IBK3 : CD.comp_ibk (Lof dk LBL) g m1 m3).
    { apply (comp_ibk_trans _ _ _ m2 _ IBK2).
      apply (comp_ibk_eq _ g g1 _ _ eq_refl).
      exact (comp_ibk_store st LB LBL m1 m2 m3 (Lof dk LBL) p g1 (p + 104) (p + 108) RH1 REP2 HIN1
               ltac:(clear; lia) ltac:(clear; lia) MU3). }
    apply (CU.cp_dsu _ p flush (GS.gz_avail_out g) m3 F fc2);
      [exact P0| clear - PB HAH; lia| exact FLR| exact AOB| exact C1683|].
    intros y12.
     
    assert (WV0 : comp_winv g0 ext \/ comp_winv_at g0 ext).
    { destruct WV as [W|W];
        [left; exact (comp_winv_strm g ext z ds (ZIface.zr_strm zr) ds' W ES DV' GH' CK')|
         right; exact (comp_winv_at_strm g ext z ds (ZIface.zr_strm zr) ds' W ES DV' GH' CK')]. }
    assert (XOWN0 : forall b0 k a, In b0 (GSP.gz_owned g0) -> (forall s0, GS.gz_in g0 <> Some (b0, s0)) ->
                      Lof dk LBL b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k -> X a).
    { intros b0 k a Hb Hn Lk Hr. unfold GSP.gz_owned in Hb. rewrite BL0 in Hb. exact (XOWN b0 k a Hb Hn Lk Hr). }
    assert (NE0 : forall q0, GS.gz_next_in g = GS.GpBuf q0 -> exists q3, GS.gz_next_in g0 = GS.GpBuf q3)
      by (intros q0 H0; exists q0; exact H0).
    assert (WM13 : FR.wmono psegsUS m1 m3) by exact (FR.wmono_trans psegsUS _ _ _ WM2 WM3).
    apply (comp_dloopdU (WM.dfuel g0) Q ra sp gp tp fc0 fc2 m st d LB LBL lo B X p flush 0 g0 ext (ZIface.zr_strm zr) ds'
             b os qo qi bi bsi ki kout frame m3 dk F (wz CU.CP_140) u0 u1 u2 y12 c3 c4 c5 c6 c7 x19 x24 x25 x26 x27
             u3 u4 u5 u6);
      [exact PRE| exact RP3| exact XIN| exact XSB| exact XOWN0| exact DS| exact DC| exact DA| exact DKE| exact FR3|
       exact FRS| exact ST3| exact REP3| exact (comp_in_heap_blks _ g g0 LBL BL0 HIN)| exact WV0| reflexivity| exact EO|
       exact LK| exact EQ| exact NIK| exact GIN| exact LKi| exact C1363| exact QIR| exact FLR| clear; lia| exact ENDS|
       | | ].
    - intros g' ext' gh' d' m4 m' fc' y1 y5 y6 y7 y10 y11 y12' y13 y14 y15 y16 y17 y24 y25 y28 y29 y30 y31
             EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa WMb IBKa REPa XFa MUa F4a F4b.
      exact (KOK bi bsi ki b os g' ext' gh' d' m4 m' fc' y1 y5 y6 y7 y10 y11 y12' y13 y14 y15 y16 y17 y24 y25
               y28 y29 y30 y31 GIN LKi EO EQd GH DKE' DS' DC' DA' RP' FR' ST' (FR.wmono_trans psegsUS _ _ _ WM13 WMa) WMb
               (comp_ibk_trans _ _ _ _ _ IBK3 (comp_ibk_eq _ g g0 _ _ eq_refl IBKa)) REPa
               (comp_xfacts_trans _ _ _ _ _ _ _ g _ _ _ _ _ _ _ XFa BL0 NE0) MUa F4a F4b).
    - intros rt' g' ext' gh' d2 m4 fc4 y1 y5 y6 y7 y11 y12' y13 y14 y15 y16 y17 y25 y28 y29 y30 y31
             EQd RTR GH DKE' DS' DC' DA' RP' FR' ST' WMa IBKa REPa XFa C76a.
      exact (KWR bi bsi ki b os rt' g' ext' gh' d2 m4 fc4 y1 y5 y6 y7 y11 y12' y13 y14 y15 y16 y17 y25 y28 y29 y30 y31
               GIN LKi EO EQd RTR GH DKE' DS' DC' DA' RP' FR' ST' (FR.wmono_trans psegsUS _ _ _ WM13 WMa)
               (comp_ibk_trans _ _ _ _ _ IBK3 (comp_ibk_eq _ g g0 _ _ eq_refl IBKa)) REPa
               (comp_xfacts_trans _ _ _ _ _ _ _ g _ _ _ _ _ _ _ XFa BL0 NE0) C76a).
    - intros g' ext' gh' d' m' fc' y1 y5 y6 y7 y11 y12' y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31
             EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa IBKa REPa XFa.
      exact (KCOR bi bsi ki b os g' ext' gh' d' m' fc' y1 y5 y6 y7 y11 y12' y13 y14 y15 y16 y17 y19 y24 y25 y28 y29
               y30 y31 GIN LKi EO EQd GH DKE' DS' DC' DA' RP' FR' ST' (FR.wmono_trans psegsUS _ _ _ WM13 WMa)
               (comp_ibk_trans _ _ _ _ _ IBK3 (comp_ibk_eq _ g g0 _ _ eq_refl IBKa)) REPa
               (comp_xfacts_trans _ _ _ _ _ _ _ g _ _ _ _ _ _ _ XFa BL0 NE0)).
  Qed.

   
  Let comp_c_post5 := @CD.comp_c_post5 SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep gz_infrep.
  Let comp_gzrep_reset1 := @CD.comp_gzrep_reset1 gz_defrep gz_infrep FDH FIH.
  Let comp_state_align := @CD.comp_state_align RHEAP bmapS gz_defrep gz_infrep GZ_RHEAP_POS GZ_RHEAP_ALIGN.
  Let comp_frame_keep := @CD.comp_frame_keep rc.
  Let comp_whandle_c_keep := @CD.comp_whandle_c_keep rc RHEAP bmapS gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH.
  Let comp_ibk_below := @CD.comp_ibk_below rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW.
  

  Definition comp_notin (L : N -> option block) (g : GS.gzst) (a : Z) : Prop :=
    forall b s k, GS.gz_in g = Some (b, s) -> L b = Some k -> ~ (blk_addr k <= a < blk_addr k + blk_size k).
   
  Definition comp_rr (g G : GS.gzst) : Prop :=
    WR.gz_wokwc G /\ (WR.gz_wokw g -> WR.gz_wokw G) /\ GS.gz_avail_in G <= GS.gz_avail_in g
    /\ GS.gz_have G = GS.gz_have g.
   
  Lemma comp_hax_atU : forall (m : mem) (LB : list block) (sp tp : word) (X : Z -> Prop) (g : GS.gzst) (ext : list Z),
      0 <= GS.gz_avail_in g ->
      (forall a, GS.gz_next_in g = GS.GpAt a -> 0 < GS.gz_avail_in g ->
         0 < a /\ GS.gz_avail_in g < 2 ^ 31 /\ a + GS.gz_avail_in g < 2 ^ 63
         /\ bytes_at psegsUS m a (map (Z_to_bv 8) (WM.zfirst (GS.gz_avail_in g) ext)) /\ WM.byte_list ext
         /\ GS.gz_avail_in g <= Z.of_nat (length ext)
         /\ GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (GS.gz_avail_in g)
         /\ (forall x, a <= x < a + GS.gz_avail_in g -> ~ X x)) ->
      ((forall a, GS.gz_next_in g <> GS.GpAt a) \/ GS.gz_avail_in g = 0 -> ext = []) ->
      forall a, GS.gz_next_in g = GS.GpAt a ->
        0 <= GS.gz_avail_in g < 2 ^ 31 /\ GS.gz_avail_in g <= WM.zlen ext /\ WM.byte_list ext.
  Proof.
    intros m LB sp tp X g ext AV0 GPA EX0 a NQ. destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [A0|AN].
    - rewrite (EX0 (or_intror A0)), A0. split; [clear; lia|].
      split; [unfold WM.zlen; cbn; clear; lia| constructor].
    - destruct (GPA a NQ ltac:(clear - AV0 AN; lia)) as (_ & A31 & _ & _ & BE & AL & _).
      split; [clear - AV0 A31; lia|]. split; [unfold WM.zlen; clear - AL; lia| exact BE].
  Qed.

  

  Lemma comp_rr_run :
    forall (g : GS.gzst) (ext : list Z) (flush : Z) (gh : ZH.zgS) (r : Z) (G : GS.gzst) (e : list Z) (gh' : ZH.zgS),
      WR.gz_wokwc g -> 0 <= flush <= 5 -> GS.gz_size g <> 0 ->
      (forall a, GS.gz_next_in g = GS.GpAt a ->
         0 <= GS.gz_avail_in g < 2 ^ 31 /\ GS.gz_avail_in g <= WM.zlen ext /\ WM.byte_list ext) ->
      ((forall a, GS.gz_next_in g <> GS.GpAt a) \/ GS.gz_avail_in g = 0 -> ext = []) ->
      SysState.sys_wf (ZH.gs_sys gh) ->
      WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
        g ext flush gh = Prog.MRet ((r, G, e), gh') ->
      comp_rr g G.
  Proof.
    intros g ext flush gh r G e gh' WK FLR SZ HAx EX0 SW ERG.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunCPf.gz_comp_run_bufs_c g ext flush WK FLR SZ HAx EX0
                gh SW)
      as (ra' & gh2 & es & ERUN & _ & _ & _ & _ & _ & _ & _ & _ & _ & RR).
    cbv beta in ERUN. rewrite ERG in ERUN. injection ERUN as ERa _. subst ra'.
    destruct RR as (WRC & WRS & RAV & _ & _ & (_ & _ & RHV)).
    cbn [fst snd] in WRC, WRS, RAV, RHV.
    split; [exact (proj1 WRC)|]. split; [intros HW; first [exact (WRS HW)| exact (proj1 (WRS HW))]|].
    split; [exact RAV| first [exact RHV| symmetry; exact RHV]].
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
   
  Lemma comp_gzfp_lof : forall (L L' : N -> option block) (p : Z) (g : GS.gzst) (a : Z),
    (forall b k, In b (GS.gz_blks g) -> L' b = Some k -> L b = Some k) ->
    GSP.gzfp L' p g a -> GSP.gzfp L p g a.
  Proof.
    intros L L' p g a HL [Ha|(b & k & Hb & Hs & Lb & Hr)]; [left; exact Ha|].
    right. exists b, k. split; [exact Hb|]. split; [exact Hs|]. split; [exact (HL b k Hb Lb)| exact Hr].
  Qed.
   
  Lemma comp_ibk_lof : forall (L L' : N -> option block) (g g' : GS.gzst) (m m' : mem),
    (forall b k, L b = Some k -> L' b = Some k) -> GS.gz_in g' = GS.gz_in g ->
    CD.comp_ibk L' g' m m' -> CD.comp_ibk L g m m'.
  Proof.
    intros L L' g g' m m' HL E H b s k a Eg Lb R. apply (H b s k a); [rewrite E; exact Eg| exact (HL b k Lb)| exact R].
  Qed.
   
  Lemma comp_bytes_keep : forall (sp tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m : mem)
      (st : PState) (dk : DS) (m1 : mem) (LBL1 : list block) (fc : bv 32) (B a n : Z) (bs : list byte),
    cpost sp tp LB LBL X lo m st dk m1 LBL1 fc B ->
    GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a n -> (forall x, a <= x < a + n -> ~ X x) -> 0 < a ->
    a + n < 2^64 -> Z.of_nat (length bs) <= n -> bytes_at psegsUS m a bs -> bytes_at psegsUS m1 a bs.
  Proof.
    intros sp tp LB LBL X lo m st dk m1 LBL1 fc B a n bs CP SK NX AP AN LN BY.
    pose proof CP as ((_ & _ & _ & _ & _ & RPk & _) & _).
    apply (bytes_at_agree psegsUS m m1 _ _ BY). intros x Hx.
    assert (Xw : a <= x < a + n) by lia.
    destruct (SK x Xw) as (CL & NXS).
    assert (CL2 : rclientS (LB ++ LBL) (bv_unsigned sp) x).
    { apply (GZ_RCLIENT_MONO LB (LB ++ LBL) (bv_unsigned sp) (bv_unsigned sp) x CL ltac:(lia)).
      intros (k & Ik & Rk). exists k. split; [apply in_or_app; left; exact Ik| exact Rk]. }
    exact (proj1 (GZ_RPRES_CLIENT _ _ _ _ _ x RPk ltac:(lia) CL2
                    ltac:(intros [H|H]; [exact (NX x Xw H)| exact (NXS H)]))).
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
           (d dk d' : DS) (LB LBL LBL1 : list block) (lo B p : Z) (g g1 G : GS.gzst) (r : Z) (e : list Z)
           (ms' : machine_state),
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st dk m1 LBL1 fc B ->
      CD.comp_ibk (Lof d LBL) g m m1 ->
      GC.gz_bkeep d dk LBL (GSP.gzfp (Lof d LBL) p g) -> GC.gz_lkeep bmapS d dk LBL LBL1 ->
      dk = ZK.zexit (ghost_of dk) d ->
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1 ->
      Permutation (GS.gz_blks g1) (GS.gz_blks g) -> GS.gz_in g1 = GS.gz_in g ->
      (forall b s, GS.gz_out g = Some (b, s) -> exists s1, GS.gz_out g1 = Some (b, s1)) ->
      (forall q0, GS.gz_next_in g = GS.GpBuf q0 -> exists q1, GS.gz_next_in g1 = GS.GpBuf q1) ->
      GS.gz_size g1 <> 0 -> comp_rr g G ->
      comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL1 lo B p m1 g1 dk ((r, G, e), d') st' ms' ->
      comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d ((r, G, e), d') st' ms'.
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fc m m1 st st' d dk d' LB LBL LBL1 lo B p g g1 G r e ms'
           WH PRE RP1 IBK1 BKP LKP DKE WH1 PERM EI1 EO1 GP1 SZ1 (WKG & WRS & RAV & RHV) POST2.
    unfold comp_c_post5, CD.comp_c_post5, GW.gz_w_post in POST2.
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
    unfold comp_c_post5, CD.comp_c_post5, GW.gz_w_post.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m', LBL'.
    split; [exact EMS|].
     
    split.
    { pose proof RP1 as (DP1 & _). pose proof CP2 as (DP2 & XP2 & ND2 & ID2).
      pose proof DP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & R10).
      pose proof (GzDpostSeqP.gz_dpost_trans psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                    GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST sp tp LB LBL LBL1 LBL' _ _ lo B m m1 m'
                    st st' dk d' DP1 DP2 R10) as DP.
      apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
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
      - intros b0 s0' E0. destruct (BI2 b0 s0' ltac:(rewrite EI1; exact E0)) as (sx1 & E1 & L1).
        exists sx1. split; [exact E1|].
        assert (IB : In b0 (GS.gz_blks g)).
        { pose proof (GSP.in_owned_in g b0 s0' E0) as H. unfold GSP.gz_owned in H.
          destruct (GS.gz_blks g); [destruct H| right; exact H]. }
        destruct (HINb b0 IB) as (k0 & Lk0 & _). rewrite L1, Lk0. exact (LD1 b0 k0 Lk0).
      - intros b0 s0' E0. destruct (EO1 b0 s0' E0) as (sg & Eg). destruct (BO2 b0 sg Eg) as (sx1 & E1 & L1).
        exists sx1. split; [exact E1|].
        assert (IB : In b0 (GS.gz_blks g)).
        { pose proof (GSP.in_owned_out g b0 s0' E0) as H. unfold GSP.gz_owned in H.
          destruct (GS.gz_blks g); [destruct H| right; exact H]. }
        destruct (HINb b0 IB) as (k0 & Lk0 & _). rewrite L1, Lk0. exact (LD1 b0 k0 Lk0). }
    split.
    { intros (_ & _ & _ & (WKs & _) & _). pose proof (WRS WKs) as WKW.
      pose proof WH2 as (MD2 & REP2 & HV2 & (_ & NI2) & HIN2).
      split; [exact MD2|]. split; [exact REP2|]. split; [exact HV2|]. split; [split; [exact WKW| exact NI2]| exact HIN2]. }
    split; [exact RAV|].
    split; [intros q2 H2 _; destruct (GP1 q2 H2) as (q3 & H3); exact (GP2 q3 H3 SZ1)|].
    exact (comp_ibk_trans _ _ _ m1 _ IBK1 (comp_ibk_lof (Lof d LBL) (Lof dk LBL1) g g1 m1 m' LD1 EI1 IBK2)).
  Qed.

   
  Lemma comp_tail_okU :
    forall (gf : GS.gzst) (ef : list Z) (gh0 : ZH.zgS) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word)
           (F : bvmap 5 word) (fc0 fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d dk : DS)
           (LB LBL LBL1 : list block) (p : Z) (g g1 : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z),
      0 <= flush <= 5 ->
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st dk m1 LBL1 fc B ->
      CD.comp_ibk (Lof d LBL) g m m1 ->
      GC.gz_bkeep d dk LBL (GSP.gzfp (Lof d LBL) p g) -> GC.gz_lkeep bmapS d dk LBL LBL1 ->
      DState.d_sched32 dk = DState.d_sched32 d -> DState.d_cfg dk = DState.d_cfg d ->
      DState.d_alloc_n dk = DState.d_alloc_n d -> dk = ZK.zexit (ghost_of dk) d ->
      rw_cells psegsUS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      stk psegsUS m1 lo (bv_unsigned sp + -96) ->
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1 ->
      Permutation (GS.gz_blks g1) (GS.gz_blks g) -> GS.gz_in g1 = GS.gz_in g ->
      (forall b s, GS.gz_out g = Some (b, s) -> exists s1, GS.gz_out g1 = Some (b, s1)) ->
      (forall q0, GS.gz_next_in g = GS.GpBuf q0 -> exists q1, GS.gz_next_in g1 = GS.GpBuf q1) ->
      GS.gz_size g1 <> 0 -> GS.gz_direct g1 = 0 -> GS.gz_finish g1 = 0 ->
      (forall a, GS.gz_next_in g1 = GS.GpAt a -> 0 < GS.gz_avail_in g1 ->
         0 < a /\ GS.gz_avail_in g1 < 2 ^ 31 /\ a + GS.gz_avail_in g1 < 2 ^ 63
         /\ bytes_at psegsUS m a (map (Z_to_bv 8) (WM.zfirst (GS.gz_avail_in g1) ext)) /\ WM.byte_list ext
         /\ GS.gz_avail_in g1 <= Z.of_nat (length ext)
         /\ GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (GS.gz_avail_in g1)
         /\ (forall x, a <= x < a + GS.gz_avail_in g1 -> ~ GSP.gzfp (Lof d LBL) p g x)) ->
      ((forall a, GS.gz_next_in g1 <> GS.GpAt a) \/ GS.gz_avail_in g1 = 0 -> ext = []) ->
      comp_entry_gpat0 LB sp tp (Lof d LBL) p g1 ->
      (forall (r : Z) (G : GS.gzst) (e : list Z) (gh' : ZH.zgS),
         WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
           g1 ext flush (ZH.gs0 dk) = Prog.MRet ((r, G, e), gh') -> comp_rr g G) ->
      negb (GS.gz_reset g1 =? 0) && (GS.gz_avail_in g1 =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
      WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g1)) (comp_g0 g1) ext flush 0 (ghost_of dk)
        = Prog.MRet ((WM.CoOk, gf, ef), gh0) ->
      ZH.gs_log gh0 = ZH.gs_log (ghost_of dk) ->
      implM psegsUS (GW.gz_comp_z g1 ext flush dk) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) x10 x11 x12 x13 x14 x15 x16 x17
                 (wz flush) x19 x20 x21 x22 x23 x24 x25 s10 s11 x28 x29 x30 x31)
            F (wz CU.CP_124) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros gf ef gh0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31
           F fc0 fc m m1 j st d dk LB LBL LBL1 p g g1 flush ext lo B
           FLR WH PRE RP1 IBK1 BKP LKP DS DC DA DKE FR1 ST1 WH1 PERM EI1 EO1 GP1 SZ DR0 FN0 GPA EX0 EG0 RRG RSN DL LG.
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & LRd & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof RP1 as ((MI1 & STk1 & _ & RH1 & LR1 & _) & _).
    pose proof WH1 as (MD1 & REP1 & HV1 & (WK1 & NI1) & HIN1).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; zlia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; zlia)).
      clear - H0 H1. zlia. }
    assert (DBk : DState.d_blocks dk = DState.d_blocks d)
      by (clear - DKE; rewrite DKE; unfold ZK.zexit; destruct d; reflexivity).
    assert (P0 : 0 < p).
    { pose proof REP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BS & _).
      pose proof BS as (ks & Lks & Aks & Nks).
      destruct (proj1 (proj2 HIN) (GS.gz_self g) ltac:(left; reflexivity)) as (ks' & Lks' & Iks').
      rewrite Lks in Lks'. injection Lks' as <-.
      pose proof (GZ_RHEAP_POS st (LB ++ LBL) m ks HR ltac:(apply in_or_app; right; exact Iks')) as POS. zlia. }
     
    assert (LD1 : forall b k, Lof d LBL b = Some k -> Lof dk LBL1 b = Some k)
      by (intros b k Lb; exact (comp_lof_keep st LB LBL LBL1 m1 d dk b k LRd LR1 RH1 DBk LKP Lb)).
    pose proof HIN as (ND0 & HINb & INJ).
    pose proof HIN1 as (ND1 & HINb1 & INJ1).
    assert (B1B : forall b, In b (GS.gz_blks g1) -> In b (GS.gz_blks g)) by (intros b Hb; exact (Permutation_in _ PERM Hb)).
    assert (LDb : forall b k, In b (GS.gz_blks g1) -> Lof dk LBL1 b = Some k -> Lof d LBL b = Some k).
    { intros b k Hb Lb. destruct (HINb b (B1B b Hb)) as (k' & Lk' & _).
      rewrite (LD1 b k' Lk') in Lb. injection Lb as <-. exact Lk'. }
    set (X1 := GSP.gzfp (Lof d LBL) p g) in *.
    set (X2 := GSP.gzfp (Lof dk LBL1) p g1).
    assert (FRS : cells_size [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] = 96%nat)
      by reflexivity.
    assert (STF1 : stk psegsUS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells psegsUS m1 _ _ FR1) as SKf. rewrite FRS in SKf.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SKf by (clear; lia).
      exact (FR.stk_merge psegsUS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SKf
               ltac:(clear - LOD HD_WRITE HATOP; first [lia| zlia])). }
     
      assert (X1IN : forall a, X1 a -> GC.gz_in_blks (LB ++ LBL) a)
        by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN Ha)).
      pose proof (@KIT.gzk_pre_k rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                    GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                    GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 D T D T 0
                    m st d LB LBL ra (wz 0) sp tp fc0 lo B X1 st dk m1 LBL1 fc) as PRE2.
      specialize (PRE2 ltac:(clear; lia) eq_refl ltac:(clear - HD_WRITE; lia) ltac:(clear; lia) ltac:(clear; lia)
                    PRE RP1 X1IN DS DC DA
                    ltac:(replace (bv_unsigned sp - 0) with (bv_unsigned sp) by (clear; lia); exact STF1)
                    ltac:(rewrite unsigned_lit by (clear; lia); reflexivity)).
      replace (bv_unsigned sp - 0) with (bv_unsigned sp) in PRE2 by (clear; lia).
      rewrite wz_unsigned in PRE2.
      pose proof (KIT.gzk_inv_init psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                    GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                    D T 0 m1 st dk LB LBL1 (wz 0) sp tp fc lo B m1 ltac:(clear - HD_WRITE; lia) PRE2
                    (FR.munch_refl _ m1) (FR.wmono_refl psegsUS m1) MI1 STF1) as RP0F.
      assert (RP0 : cpost sp tp LB LBL1 X2 lo m1 st dk m1 LBL1 fc B).
      { apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
                 sp tp LB LBL1 (fun _ => False)); [exact RP0F| intros x []]. }
       
      assert (XIN2 : forall a, X2 a -> GC.gz_in_blks (LB ++ LBL1) a)
        by (intros a Ha; exact (comp_gzfp_listed_r m1 _ LB LBL1 p g1 a REP1 HIN1 Ha)).
      assert (XSB2 : forall a, p <= a < p + 248 -> X2 a) by (intros a Ha; left; exact Ha).
      pose proof REP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BS & _).
      pose proof REP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BS1 & _ & _ & _ & _ & _ &
                          _ & _ & _ & _ & APT1).
       
      assert (XSUB : forall a, X2 a -> X1 a)
        by (intros a Ha; exact (comp_gzfp_sub st LB LBL1 m1 _ _ p g g1 a RH1 HIN1 BS BS1 B1B LD1 LDb Ha)).
      assert (XOWN2 : forall b0 k a, In b0 (GSP.gz_owned g1) -> (forall s0, GS.gz_in g1 <> Some (b0, s0)) ->
                        Lof dk LBL1 b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k -> X2 a).
      { intros b0 k a Hb Hn Lk Hr.
        assert (Hb1 : In b0 (GS.gz_blks g1))
          by (unfold GSP.gz_owned in Hb; destruct (GS.gz_blks g1); [destruct Hb| right; exact Hb]).
        right; exists b0, k; split; [exact Hb1| split; [exact (GSP.owned_not_self _ _ _ _ APT1 BS1 Hb)|
                                                       split; [exact Lk| exact Hr]]]. }
       
      assert (GPA2 : forall a, GS.gz_next_in g1 = GS.GpAt a -> 0 < GS.gz_avail_in g1 ->
         0 < a /\ GS.gz_avail_in g1 < 2 ^ 31 /\ a + GS.gz_avail_in g1 < 2 ^ 63
         /\ bytes_at psegsUS m1 a (map (Z_to_bv 8) (WM.zfirst (GS.gz_avail_in g1) ext)) /\ WM.byte_list ext
         /\ GS.gz_avail_in g1 <= Z.of_nat (length ext)
         /\ GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (GS.gz_avail_in g1)
         /\ (forall x, a <= x < a + GS.gz_avail_in g1 -> ~ X2 x)).
      { intros a NQ AP. destruct (GPA a NQ AP) as (AP0 & AVL & A63 & BYa & BLe & ALe & SK & NX).
        split; [exact AP0|]. split; [exact AVL|]. split; [exact A63|].
        split.
        { apply (comp_bytes_keep sp tp LB LBL X1 lo m st dk m1 LBL1 fc B a (GS.gz_avail_in g1) _ RP1 SK NX AP0
                   ltac:(clear - A63; lia)); [| exact BYa].
          rewrite length_map. unfold WM.zfirst. rewrite length_firstn. clear - AP; lia. }
        split; [exact BLe|]. split; [exact ALe|]. split; [exact SK|].
        intros x Hx H1. exact (NX x Hx (XSUB x H1)). }
      assert (EG2 : comp_entry_gpat0 LB sp tp (Lof dk LBL1) p g1).
      { intros a NQ A0. destruct (EG0 a NQ A0) as [AZ|(n0 & N0 & AP0 & A63 & SK & NX)]; [left; exact AZ| right].
        exists n0. split; [exact N0|]. split; [exact AP0|]. split; [exact A63|]. split; [exact SK|].
        intros x Hx Hf. exact (NX x Hx (comp_gzfp_lof _ _ p g1 x LDb Hf)). }
       
       
      set (G1 := if flush =? WM.ZW_FINISH then GS.gz_set_reset 1 gf else gf).
      assert (MODEL : WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
                        g1 ext flush (ZH.gs0 dk) = Prog.MRet ((0, G1, ef), gh0))
        by exact (comp_x_deflok g1 ext flush dk gf ef gh0 SZ DR0 FN0 RSN DL).
      destruct (RRG 0 G1 ef gh0 MODEL) as (WKG1 & WRS & RAV & RHV).
      unfold GW.gz_comp_z.
      eapply (KIT.gzk_zlift_nolog raw_malloc raw_free psegsUS _ ZHooksD.G0 _ dk (0, G1, ef) gh0); [exact MODEL| exact LG|].
      apply (comp_walk_124U _ (wz 0) sp gp tp fc fc m1 st dk LB LBL1 lo B X2 p flush ext g1
               [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m1 dk F
               x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 s10 s11 x28 x29 x30 x31);
        [exact FLR| exact PRE2| exact RP0| exact XIN2| exact XSB2| exact XOWN2| reflexivity| reflexivity| reflexivity|
         symmetry; exact (ZK.zexit_gs0 dk)| exact FR1| exact FRS| exact ST1| exact WH1| exact SZ| exact DR0| exact RSN|
         exact GPA2| exact EX0| exact EG2| | | ].
      - intros bi bsi ki b os g' ext' gh' d' m3 m' fc' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y24 y25 y28 y29 y30 y31
               GIN1 LKi EO1' EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa WMb IBKa REPa XFa MUa F4a F4b.
        rewrite DL in EQd. injection EQd as <- <- <-.
        assert (GIN : GS.gz_in g = Some (bi, bsi)) by (rewrite <- EI1; exact GIN1).
        pose proof RP' as ((MI' & _) & _).
        eapply (CU.cp_epi _ (bv_unsigned sp) lo j);
          [exact MI'| exact ST'| clear - LOD HD_WRITE HATOP; first [lia| zlia]| exact FR'|].
        intros STF. rewrite wz_unsigned.
        apply evt_done.
        assert (DD : ZK.zexit gh0 dk = d') by (rewrite GH; symmetry; exact DKE').
        rewrite DD.
        assert (DB' : DState.d_blocks d' = DState.d_blocks dk)
          by (clear - DKE'; rewrite DKE'; unfold ZK.zexit; destruct dk; reflexivity).
        assert (LD' : Lof d' LBL1 = Lof dk LBL1) by (rewrite DB'; reflexivity).
         
        pose proof XFa as (WVf & BLf & EIf & (osf & EOf) & (qif & NKf & C136f & _) & GPf).
        pose proof (comp_winvx_wcm gf ef WVf) as (MDf & _ & _ & _ & _ & (zf & dsf & ESf & _ & _ & _) &
                                                 (bf & osf' & qf & EOf' & _ & _ & EQf & NXf & _) & _ & _ & _).
        assert (IHf : GSP.gz_in_heap (Lof dk LBL1) gf LBL1) by exact (comp_in_heap_blks _ g1 gf LBL1 BLf HIN1).
        assert (AG104 : forall a, 0 <= a < 2^64 -> ~ (p + 104 <= a < p + 108) -> m' (wa a) = m3 (wa a)).
        { intros a Hr Ha. apply MUa. cbn [FR.outside]. rewrite LM.wa_unsigned by (clear - Hr; lia).
          split; [exact Ha| exact I]. }
        assert (AGf : forall a, GSP.gzfp (Lof dk LBL1) p gf a -> ~ (p + 104 <= a < p + 108) -> m' (wa a) = m3 (wa a)).
        { intros a Hfp Ha. apply AG104; [| exact Ha].
          destruct Hfp as [Hp|(b0 & k0 & Hb0 & _ & Lk0 & Hr0)]; [clear - Hp PB HAH; lia|].
          pose proof IHf as (_ & HINf & _). destruct (HINf b0 Hb0) as (k1 & Lk1 & Ik1). rewrite Lk0 in Lk1.
          injection Lk1 as <-.
          destruct (GZ_RHEAP_BELOW st (LB ++ LBL1) m1 k0 RH1 ltac:(apply in_or_app; right; exact Ik1)) as (A0 & _ & AB).
          clear - Hr0 A0 AB HAH; lia. }
        assert (REPf : GSP.gzrep psegsUS gz_defrep gz_infrep m' (Lof dk LBL1) p G1).
        { unfold G1. destruct (Z.eqb_spec flush WM.ZW_FINISH) as [E4|N4].
          - exact (comp_gzrep_reset1 m3 m' (Lof dk LBL1) p gf zf dsf qf REPa WMb MDf ESf EQf ltac:(clear - NXf; lia)
                     AGf (F4a E4)).
          - rewrite (F4b N4). exact REPa. }
        assert (G1F : GS.gz_blks G1 = GS.gz_blks gf /\ GS.gz_in G1 = GS.gz_in gf /\ GS.gz_out G1 = GS.gz_out gf
                      /\ GS.gz_next_in G1 = GS.gz_next_in gf)
          by (unfold G1; destruct (flush =? WM.ZW_FINISH); repeat split; reflexivity).
        destruct G1F as (BLG & EIG & EOG & NQG).
        assert (PV : GSP.gz_ptr_val (blk_addr ki) (GS.gz_next_in gf) = blk_addr ki + qif).
        { destruct NKf as [[(NQ & _)|(NQ & _ & QZ)]|(NQ & _)]; rewrite NQ; cbn [GSP.gz_ptr_val];
            [reflexivity| clear - QZ; lia| reflexivity]. }
        assert (C1361 : rw_cells psegsUS m' (p + 136) [C8 (wz (blk_addr ki + qif))]).
        { apply (GSP.rw_cells_agree psegsUS m3 m' _ _ C136f WMb). intros a Ha. cbn [cells_size csize] in Ha.
          apply AG104; [clear - Ha PB HAH; lia| clear - Ha; lia]. }
        assert (CELL : GS.gz_size G1 <> 0 -> exists b0 s0' k0, GS.gz_in G1 = Some (b0, s0') /\ Lof d' LBL1 b0 = Some k0
                         /\ rw_cells psegsUS m' (p + 136) [GSP.c8 (GSP.gz_ptr_val (blk_addr k0) (GS.gz_next_in G1))]).
        { intros _. exists bi, bsi, ki. split; [rewrite EIG; exact EIf|]. split; [rewrite LD'; exact LKi|].
          rewrite NQG, PV. exact C1361. }
        assert (IH1 : GSP.gz_in_heap (Lof dk LBL1) G1 LBL1) by exact (comp_in_heap_blks _ g1 G1 LBL1 (eq_trans BLG BLf) HIN1).
         
        assert (RPall : cpost sp tp LB LBL X1 lo m st d' m' LBL1 fc' B).
        { pose proof RP1 as (DP1 & _). pose proof RP' as (DP2 & XP2 & ND2 & ID2).
          pose proof DP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & R10).
          pose proof (GzDpostSeqP.gz_dpost_trans psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                        GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST sp tp LB LBL LBL1 LBL1 X1 X2 lo B m m1 m'
                        st st dk d' DP1 DP2 R10) as DP.
          apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
                   sp tp LB LBL (fun a => X1 a \/ X2 a)); [| intros x [H|H]; [exact H| exact (XSUB x H)]].
          exact (conj DP (conj XP2 (conj ND2 ID2))). }
        pose proof WKG1 as ((MDG & _) & _).
        unfold comp_c_post5, CD.comp_c_post5, GW.gz_w_post.
        do 14 eexists. exists F, fc', m', LBL1.
        split; [reflexivity|].
        split; [exact RPall|].
        split; [unfold GC.gz_bkeep; rewrite DB'; exact BKP|].
        split; [unfold GC.gz_lkeep; rewrite DB'; exact LKP|].
        split.
        { split; [exact MDG|]. split; [rewrite LD'; exact REPf|]. split; [rewrite RHV; exact HV|].
          split; [split; [exact WKG1| exact CELL]| rewrite LD'; exact IH1]. }
        split.
        { split.
          - intros b0 s0' E0. rewrite GIN in E0. injection E0 as <- <-. exists bsi.
            split; [rewrite EIG; exact EIf|].
            assert (IBi : In bi (GS.gz_blks g)).
            { pose proof (GSP.in_owned_in g bi bsi GIN) as H. unfold GSP.gz_owned in H.
              destruct (GS.gz_blks g); [destruct H| right; exact H]. }
            destruct (HINb bi IBi) as (k0 & Lk0 & _). rewrite LD', Lk0. exact (LD1 bi k0 Lk0).
          - intros b0 s0' E0. destruct (EO1 b0 s0' E0) as (s1g & E1g). rewrite EO1' in E1g. injection E1g as -> _.
            exists osf. split; [rewrite EOG; exact EOf|].
            assert (IBo : In b0 (GS.gz_blks g)).
            { pose proof (GSP.in_owned_out g b0 s0' E0) as H. unfold GSP.gz_owned in H.
              destruct (GS.gz_blks g); [destruct H| right; exact H]. }
            destruct (HINb b0 IBo) as (k0 & Lk0 & _). rewrite LD', Lk0. exact (LD1 b0 k0 Lk0). }
        split.
        { intros (_ & _ & _ & (WKs & _) & _). pose proof (WRS WKs) as WKW1.
          split; [exact MDG|]. split; [rewrite LD'; exact REPf|]. split; [rewrite RHV; exact HV|].
          split; [split; [exact WKW1| exact CELL]| rewrite LD'; exact IH1]. }
        split; [exact RAV|].
        split; [intros q2 H2 _; rewrite NQG; destruct (GP1 q2 H2) as (q3 & H3); exact (GPf q3 H3)|].
        exact (comp_ibk_trans _ _ _ m1 _ IBK1 (comp_ibk_lof (Lof d LBL) (Lof dk LBL1) g g1 m1 m' LD1 EI1 IBKa)).
      - intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoWrite _, _, _), _) |- _ =>
          rewrite DL in H; discriminate H end.
      - intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoCorrupt, _, _), _) |- _ =>
          rewrite DL in H; discriminate H end.
  Qed.

   
  Lemma comp_tail_wrU :
    forall (rt : Z) (gf : GS.gzst) (ef : list Z) (gh0 : ZH.zgS) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word)
           (F : bvmap 5 word) (fc0 fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d dk : DS)
           (LB LBL LBL1 : list block) (p : Z) (g g1 : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z),
      0 <= flush <= 5 ->
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st dk m1 LBL1 fc B ->
      CD.comp_ibk (Lof d LBL) g m m1 ->
      GC.gz_bkeep d dk LBL (GSP.gzfp (Lof d LBL) p g) -> GC.gz_lkeep bmapS d dk LBL LBL1 ->
      DState.d_sched32 dk = DState.d_sched32 d -> DState.d_cfg dk = DState.d_cfg d ->
      DState.d_alloc_n dk = DState.d_alloc_n d -> dk = ZK.zexit (ghost_of dk) d ->
      rw_cells psegsUS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      stk psegsUS m1 lo (bv_unsigned sp + -96) ->
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1 ->
      Permutation (GS.gz_blks g1) (GS.gz_blks g) -> GS.gz_in g1 = GS.gz_in g ->
      (forall b s, GS.gz_out g = Some (b, s) -> exists s1, GS.gz_out g1 = Some (b, s1)) ->
      (forall q0, GS.gz_next_in g = GS.GpBuf q0 -> exists q1, GS.gz_next_in g1 = GS.GpBuf q1) ->
      GS.gz_size g1 <> 0 -> GS.gz_direct g1 = 0 -> GS.gz_finish g1 = 0 ->
      (forall a, GS.gz_next_in g1 = GS.GpAt a -> 0 < GS.gz_avail_in g1 ->
         0 < a /\ GS.gz_avail_in g1 < 2 ^ 31 /\ a + GS.gz_avail_in g1 < 2 ^ 63
         /\ bytes_at psegsUS m a (map (Z_to_bv 8) (WM.zfirst (GS.gz_avail_in g1) ext)) /\ WM.byte_list ext
         /\ GS.gz_avail_in g1 <= Z.of_nat (length ext)
         /\ GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (GS.gz_avail_in g1)
         /\ (forall x, a <= x < a + GS.gz_avail_in g1 -> ~ GSP.gzfp (Lof d LBL) p g x)) ->
      ((forall a, GS.gz_next_in g1 <> GS.GpAt a) \/ GS.gz_avail_in g1 = 0 -> ext = []) ->
      comp_entry_gpat0 LB sp tp (Lof d LBL) p g1 ->
      (forall (r : Z) (G : GS.gzst) (e : list Z) (gh' : ZH.zgS),
         WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
           g1 ext flush (ZH.gs0 dk) = Prog.MRet ((r, G, e), gh') -> comp_rr g G) ->
      negb (GS.gz_reset g1 =? 0) && (GS.gz_avail_in g1 =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
      WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g1)) (comp_g0 g1) ext flush 0 (ghost_of dk)
        = Prog.MRet ((WM.CoWrite rt, gf, ef), gh0) ->
      ZH.gs_log gh0 = ZH.gs_log (ghost_of dk) ->
      implM psegsUS (GW.gz_comp_z g1 ext flush dk) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) x10 x11 x12 x13 x14 x15 x16 x17
                 (wz flush) x19 x20 x21 x22 x23 x24 x25 s10 s11 x28 x29 x30 x31)
            F (wz CU.CP_124) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros rt gf ef gh0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31
           F fc0 fc m m1 j st d dk LB LBL LBL1 p g g1 flush ext lo B
           FLR WH PRE RP1 IBK1 BKP LKP DS DC DA DKE FR1 ST1 WH1 PERM EI1 EO1 GP1 SZ DR0 FN0 GPA EX0 EG0 RRG RSN DL LG.
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & LRd & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof RP1 as ((MI1 & STk1 & _ & RH1 & LR1 & _) & _).
    pose proof WH1 as (MD1 & REP1 & HV1 & (WK1 & NI1) & HIN1).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; zlia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; zlia)).
      clear - H0 H1. zlia. }
    assert (DBk : DState.d_blocks dk = DState.d_blocks d)
      by (clear - DKE; rewrite DKE; unfold ZK.zexit; destruct d; reflexivity).
    assert (P0 : 0 < p /\ p mod 8 = 0).
    { pose proof REP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BS & _).
      pose proof BS as (ks & Lks & Aks & Nks).
      destruct (proj1 (proj2 HIN) (GS.gz_self g) ltac:(left; reflexivity)) as (ks' & Lks' & Iks').
      rewrite Lks in Lks'. injection Lks' as <-.
      pose proof (GZ_RHEAP_POS st (LB ++ LBL) m ks HR ltac:(apply in_or_app; right; exact Iks')) as POS.
      pose proof (GZ_RHEAP_ALIGN st (LB ++ LBL) m ks HR ltac:(apply in_or_app; right; exact Iks')) as ALG.
      split; [zlia|]. clear - Aks ALG. zlia. }
    destruct P0 as (P0 & P8).
     
    assert (LD1 : forall b k, Lof d LBL b = Some k -> Lof dk LBL1 b = Some k)
      by (intros b k Lb; exact (comp_lof_keep st LB LBL LBL1 m1 d dk b k LRd LR1 RH1 DBk LKP Lb)).
    pose proof HIN as (ND0 & HINb & INJ).
    pose proof HIN1 as (ND1 & HINb1 & INJ1).
    assert (B1B : forall b, In b (GS.gz_blks g1) -> In b (GS.gz_blks g)) by (intros b Hb; exact (Permutation_in _ PERM Hb)).
    assert (LDb : forall b k, In b (GS.gz_blks g1) -> Lof dk LBL1 b = Some k -> Lof d LBL b = Some k).
    { intros b k Hb Lb. destruct (HINb b (B1B b Hb)) as (k' & Lk' & _).
      rewrite (LD1 b k' Lk') in Lb. injection Lb as <-. exact Lk'. }
    set (X1 := GSP.gzfp (Lof d LBL) p g) in *.
    set (X2 := GSP.gzfp (Lof dk LBL1) p g1).
    assert (FRS : cells_size [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] = 96%nat)
      by reflexivity.
    assert (STF1 : stk psegsUS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells psegsUS m1 _ _ FR1) as SKf. rewrite FRS in SKf.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SKf by (clear; lia).
      exact (FR.stk_merge psegsUS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SKf
               ltac:(clear - LOD HD_WRITE HATOP; first [lia| zlia])). }
    assert (X1IN : forall a, X1 a -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN Ha)).
     
    assert (RA2 : bv_unsigned ra mod 2 = 0) by (pose proof PRE as (_ & (_ & _ & HRA & _)); exact HRA).
    pose proof (@KIT.gzk_pre_k rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 D T D T 0
                  m st d LB LBL ra ra sp tp fc0 lo B X1 st dk m1 LBL1 fc) as PRE2.
    specialize (PRE2 ltac:(clear; lia) eq_refl ltac:(clear - HD_WRITE; lia) ltac:(clear; lia) ltac:(clear; lia)
                  PRE RP1 X1IN DS DC DA
                  ltac:(replace (bv_unsigned sp - 0) with (bv_unsigned sp) by (clear; lia); exact STF1) RA2).
    replace (bv_unsigned sp - 0) with (bv_unsigned sp) in PRE2 by (clear; lia).
    rewrite wz_unsigned in PRE2.
    pose proof (KIT.gzk_inv_init psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  D T 0 m1 st dk LB LBL1 ra sp tp fc lo B m1 ltac:(clear - HD_WRITE; lia) PRE2
                  (FR.munch_refl _ m1) (FR.wmono_refl psegsUS m1) MI1 STF1) as RP0F.
    assert (RP0 : cpost sp tp LB LBL1 X2 lo m1 st dk m1 LBL1 fc B).
    { apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL1 (fun _ => False)); [exact RP0F| intros x []]. }
     
    assert (XIN2 : forall a, X2 a -> GC.gz_in_blks (LB ++ LBL1) a)
      by (intros a Ha; exact (comp_gzfp_listed_r m1 _ LB LBL1 p g1 a REP1 HIN1 Ha)).
    assert (XSB2 : forall a, p <= a < p + 248 -> X2 a) by (intros a Ha; left; exact Ha).
    pose proof REP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BS & _).
    pose proof REP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BS1 & _ & _ & _ & _ & _ &
                        _ & _ & _ & _ & APT1).
    assert (XSUB : forall a, X2 a -> X1 a)
      by (intros a Ha; exact (comp_gzfp_sub st LB LBL1 m1 _ _ p g g1 a RH1 HIN1 BS BS1 B1B LD1 LDb Ha)).
    assert (XOWN2 : forall b0 k a, In b0 (GSP.gz_owned g1) -> (forall s0, GS.gz_in g1 <> Some (b0, s0)) ->
                      Lof dk LBL1 b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k -> X2 a).
    { intros b0 k a Hb Hn Lk Hr.
      assert (Hb1 : In b0 (GS.gz_blks g1))
        by (unfold GSP.gz_owned in Hb; destruct (GS.gz_blks g1); [destruct Hb| right; exact Hb]).
      right; exists b0, k; split; [exact Hb1| split; [exact (GSP.owned_not_self _ _ _ _ APT1 BS1 Hb)|
                                                     split; [exact Lk| exact Hr]]]. }
    assert (GPA2 : forall a, GS.gz_next_in g1 = GS.GpAt a -> 0 < GS.gz_avail_in g1 ->
       0 < a /\ GS.gz_avail_in g1 < 2 ^ 31 /\ a + GS.gz_avail_in g1 < 2 ^ 63
       /\ bytes_at psegsUS m1 a (map (Z_to_bv 8) (WM.zfirst (GS.gz_avail_in g1) ext)) /\ WM.byte_list ext
       /\ GS.gz_avail_in g1 <= Z.of_nat (length ext)
       /\ GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (GS.gz_avail_in g1)
       /\ (forall x, a <= x < a + GS.gz_avail_in g1 -> ~ X2 x)).
    { intros a NQ AP. destruct (GPA a NQ AP) as (AP0 & AVL & A63 & BYa & BLe & ALe & SK & NX).
      split; [exact AP0|]. split; [exact AVL|]. split; [exact A63|].
      split.
      { apply (comp_bytes_keep sp tp LB LBL X1 lo m st dk m1 LBL1 fc B a (GS.gz_avail_in g1) _ RP1 SK NX AP0
                 ltac:(clear - A63; lia)); [| exact BYa].
        rewrite length_map. unfold WM.zfirst. rewrite length_firstn. clear - AP; lia. }
      split; [exact BLe|]. split; [exact ALe|]. split; [exact SK|].
      intros x Hx H1. exact (NX x Hx (XSUB x H1)). }
    assert (EG2 : comp_entry_gpat0 LB sp tp (Lof dk LBL1) p g1).
    { intros a NQ A0. destruct (EG0 a NQ A0) as [AZ|(n0 & N0 & AP0 & A63 & SK & NX)]; [left; exact AZ| right].
      exists n0. split; [exact N0|]. split; [exact AP0|]. split; [exact A63|]. split; [exact SK|].
      intros x Hx Hf. exact (NX x Hx (comp_gzfp_lof _ _ p g1 x LDb Hf)). }
     
    assert (AV1 : 0 <= GS.gz_avail_in g1).
    { destruct (comp_fields m1 _ p g1 REP1) as (_ & _ & _ & RG).
      unfold GS.gz_ranges, GS.gz_u32, GS.gz_s32, GS.gz_s64 in RG. zlia. }
    pose proof PRE2 as ((_ & _ & _ & _ & _ & (SC2 & _) & _) & _).
    assert (RR1 : forall (r : Z) (G : GS.gzst) (e : list Z) (gh' : ZH.zgS),
               WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
                 g1 ext flush (ZH.gs0 dk) = Prog.MRet ((r, G, e), gh') -> comp_rr g1 G).
    { intros r G e gh' E.
      exact (comp_rr_run g1 ext flush (ZH.gs0 dk) r G e gh' WK1 FLR SZ
               (comp_hax_atU m1 LB sp tp X2 g1 ext AV1 GPA2 EX0) EX0 (SCP.sys_cells_wf _ _ _ _ SC2) E). }
    

    pose proof (keep7_trans _ _ _ (comp_g0_keep7 g1) (dloop_keep7 _ _ _ _ _ _ _ _ _ _ DL)) as K7.
    destruct (dloop_sc _ _ _ _ _ _ _ _ DL) as (SG1 & CG1 & LG1).
    pose proof (dloop_errno _ _ _ _ _ _ _ _ _ _ DL) as ER1.
    destruct gh0 as [tk1 sc1 cf1 sy1 er1 lg1].
    cbn [ZH.gs_log ZH.gs_sched32 ZH.gs_cfg ZH.gs_errno ghost_of] in LG1, SG1, CG1, ER1. subst lg1 sc1 cf1.
    pose (GH1 := ZH.mkGS tk1 (DState.d_sched32 dk) (DState.d_cfg dk) sy1 er1 []).
    pose (G1 := comp_wrg flush rt er1 gf).
    pose (ME := fun (_ : unit) (hk : ZH.gzhooks ZH.zgS) =>
                  ZIface.sbind (GzErrorS.gz_error_h hk G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)))
                    (fun g2 => ZIface.sret (-1, g2, ef))).
    assert (MODEL : WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
                      g1 ext flush (ZH.gs0 dk) = ME tt (ZH.hooksS ZHooksD.G0) GH1)
      by exact (comp_x_deflwr g1 ext flush dk rt gf ef _ SZ DR0 FN0 RSN DL).
    unfold GW.gz_comp_z.
    rewrite (zliftS_ext_gs0 _ (fun hk => ZIface.sbind ((fun _ _ => Prog.MRet (tt, GH1)) hk) (fun a => ME a hk)) dk).
    2: { cbv beta. rewrite MODEL. reflexivity. }
    destruct (gz_error_ret_run G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)) (fun g2 => (-1, g2, ef)) GH1)
      as (a2' & gh2 & E2 & S2 & C2).
    destruct gh2 as [tk2 sc2 cf2 sy2 er2 lg2]. cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. unfold GH1 in S2, C2.
    cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. subst sc2 cf2.
    match goal with |- implM _ _ _ ?POST ?MS0 =>
      refine (ZK.zliftS_seq raw_malloc raw_free psegsUS _ _ ZHooksD.G0 (fun _ _ => Prog.MRet (tt, GH1)) ME dk tt tk1 sy1
                er1 [] a2' tk2 sy2 er2 lg2 st
                (fun r s ms => implM psegsUS (ZH.zliftS raw_malloc raw_free ZHooksD.G0 (ME (fst r)) (snd r)) s POST ms)
                POST MS0 eq_refl _ _ (fun d1 s1 ms1 H => H))
    end.
    { intros l. exact (lfr_gz_error_ret G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)) (fun g2 => (-1, g2, ef)) _ _ _ E2 l). }
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free psegsUS _ ZHooksD.G0 _ dk tt GH1); [reflexivity| reflexivity|].
     
    apply (comp_walk_124U _ ra sp gp tp fc fc m1 st dk LB LBL1 lo B X2 p flush ext g1
             [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m1 dk F
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 s10 s11 x28 x29 x30 x31);
      [exact FLR| exact PRE2| exact RP0| exact XIN2| exact XSB2| exact XOWN2| reflexivity| reflexivity| reflexivity|
       symmetry; exact (ZK.zexit_gs0 dk)| exact FR1| exact FRS| exact ST1| exact WH1| exact SZ| exact DR0| exact RSN|
       exact GPA2| exact EX0| exact EG2| | | ].
    - intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoOk, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
    -  
      intros bi bsi ki b os rt' g' ext' gh' d2 m2 fc2 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y25 y28 y29 y30 y31
             GIN1 LKi EO1' EQd RTR GH DKE2 DS2 DC2 DA2 RP2 FR2 ST2 WMk IBKa REPa XFa C76a.
      rewrite DL in EQd. injection EQd as <- <- <- <-.
      pose proof RP2 as ((MI2 & _) & _).
      assert (G1E : GH1 = ZH.gs0 d2) by exact GH.
      assert (ED2 : ZK.zexit GH1 dk = d2) by (rewrite G1E; symmetry; exact DKE2).
      assert (EER : er1 = DslZlibS.zt_errno (DState.d_t d2)) by exact (f_equal ZH.gs_errno GH).
      assert (DB2 : DState.d_blocks d2 = DState.d_blocks dk)
        by (clear - DKE2; rewrite DKE2; unfold ZK.zexit; destruct dk; reflexivity).
      pose proof XFa as (WVf & BLf & EIf & (osf & EOf) & (qif & NKf & C136f & _) & GPf).
      pose proof (comp_winvx_wcm gf ef WVf) as (MDf & _ & _ & _ & _ & (zf & dsf & ESf & _ & _ & _) &
                                               (bf & osf' & qf & EOf' & _ & _ & EQf & NXf & _) & _ & _ & _).
      assert (NXq : GS.gz_next gf <= qf) by (clear - NXf; lia).
      assert (IHf : GSP.gz_in_heap (Lof dk LBL1) gf LBL1) by exact (comp_in_heap_blks _ g1 gf LBL1 BLf HIN1).
      destruct (comp_rfcells m2 _ p gf REPa MDf) as (C104a & C108a).
      eapply (comp_werr_preLU _ ra sp gp tp fc fc2 m1 st dk LB LBL1 lo B X2 p flush rt _ _
                [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m2 d2 F);
        [exact PRE2| exact RP2| exact XIN2| exact XSB2| exact DS2| exact DC2| exact DA2| exact P0| clear - PB; lia|
         exact FR2| exact FRS| exact ST2| exact MI2| exact C76a| exact C104a| exact C108a| exact FLR| exact RTR|
         rewrite <- EER; exact ER1|].
      intros m3 m4 b0 MU3 WM3 C763 M32 M43 MR MF WM4 MI4 RP4 FR4 ST4 B1 B2 BA.
      apply evt_done.
      cbv beta. cbn [fst snd]. unfold ME. cbv beta.
      rewrite ED2.
      rewrite <- EER in C763, M32, B2, BA.
       
      assert (REP3 : GSP.gzrep psegsUS gz_defrep gz_infrep m3 (Lof dk LBL1) p
                       (if er1 =? WM.EAGAIN_W then GS.gz_set_again 1 gf else gf)).
      { change WM.EAGAIN_W with 11. revert C763 M32. destruct (Z.eqb_spec er1 11) as [E11|N11]; intros C763 M32.
        - refine (@CD.comp_gzrep_again1 gz_defrep gz_infrep FDH FIH m2 m3 (Lof dk LBL1) p gf zf dsf qf REPa WM3 MDf ESf
                    EQf NXq _ C763).
          intros a Hfp Ha. apply (munch1_agree _ _ m2 m3 MU3); [| exact Ha].
          pose proof (@CD.comp_gzfp_below_r2 rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW st m1 m2 _ LB LBL1 p gf a RH1 REPa
                        IHf Hfp) as Hb.
          clear - Hb HAH; lia.
        - rewrite (M32 N11). exact REPa. }
      set (g3 := if er1 =? WM.EAGAIN_W then GS.gz_set_again 1 gf else gf) in REP3.
      assert (G3F : GS.gz_mode g3 = GS.GZ_WRITE /\ GS.gz_strm g3 = GS.GzDef zf dsf /\ GS.gz_next_out g3 = GS.GpBuf qf
                    /\ GS.gz_next g3 <= qf /\ (forall a, GSP.gzfp (Lof dk LBL1) p g3 a -> GSP.gzfp (Lof dk LBL1) p gf a)).
      { unfold g3. destruct (er1 =? WM.EAGAIN_W);
          (split; [exact MDf|]); (split; [exact ESf|]); (split; [exact EQf|]); (split; [exact NXq| intros a H; exact H]). }
      assert (G1E' : G1 = if flush =? 4 then (if rt =? 1 then GS.gz_set_reset 1 g3 else GS.gz_set_finish 1 g3) else g3)
        by reflexivity.
       
      assert (REP4 : GSP.gzrep psegsUS gz_defrep gz_infrep m4 (Lof dk LBL1) p G1).
      { rewrite G1E'. destruct G3F as (MD3 & ES3 & EQ3 & NX3 & FP3).
        destruct (Z.eqb_spec flush 4) as [F4|F4]; [destruct (Z.eqb_spec rt 1) as [R1|R1]|].
        - destruct (MR F4 R1) as (MU4 & C4a).
          refine (comp_gzrep_reset1 m3 m4 (Lof dk LBL1) p g3 zf dsf qf REP3 WM4 MD3 ES3 EQ3 NX3 _ C4a).
          intros a Hfp Ha. apply (munch1_agree _ _ m3 m4 MU4); [| exact Ha].
          pose proof (@CD.comp_gzfp_below_r2 rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW st m1 m2 _ LB LBL1 p gf a RH1 REPa
                        IHf (FP3 a Hfp)) as Hb.
          clear - Hb HAH; lia.
        - destruct (MF F4 R1) as (MU4 & C4a).
          refine (@CD.comp_gzrep_finish1 gz_defrep gz_infrep FDH FIH m3 m4 (Lof dk LBL1) p g3 zf dsf qf REP3 WM4 MD3 ES3
                    EQ3 NX3 _ C4a).
          intros a Hfp Ha. apply (munch1_agree _ _ m3 m4 MU4); [| exact Ha].
          pose proof (@CD.comp_gzfp_below_r2 rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW st m1 m2 _ LB LBL1 p gf a RH1 REPa
                        IHf (FP3 a Hfp)) as Hb.
          clear - Hb HAH; lia.
        - rewrite (M43 F4). exact REP3. }
       
      assert (AG24 : forall a, 0 <= a < 2^64 -> ~ (p + 76 <= a < p + 112) -> m4 (wa a) = m2 (wa a)).
      { intros a Hr Ha.
        assert (E43 : m4 (wa a) = m3 (wa a)).
        { destruct (Z.eq_dec flush 4) as [F4|F4]; [destruct (Z.eq_dec rt 1) as [R1|R1]|].
          - exact (munch1_agree _ _ m3 m4 (proj1 (MR F4 R1)) a Hr ltac:(clear - Ha; lia)).
          - exact (munch1_agree _ _ m3 m4 (proj1 (MF F4 R1)) a Hr ltac:(clear - Ha; lia)).
          - rewrite (M43 F4). reflexivity. }
        rewrite E43. exact (munch1_agree _ _ m2 m3 MU3 a Hr ltac:(clear - Ha; lia)). }
      assert (PV : GSP.gz_ptr_val (blk_addr ki) (GS.gz_next_in gf) = blk_addr ki + qif).
      { destruct NKf as [[(NQ & _)|(NQ & _ & QZ)]|(NQ & _)]; rewrite NQ; cbn [GSP.gz_ptr_val];
          [reflexivity| clear - QZ; lia| reflexivity]. }
      assert (C1364 : rw_cells psegsUS m4 (p + 136) [C8 (wz (blk_addr ki + qif))]).
      { apply (GSP.rw_cells_agree psegsUS m2 m4 _ _ C136f (FR.wmono_trans psegsUS _ _ _ WM3 WM4)).
        intros a Ha. cbn [cells_size csize] in Ha. apply AG24; clear - Ha PB HAH; lia. }
      destruct (comp_wrg_fields flush rt er1 gf) as ((Wm & Wh & Ws & Wi & Wo & Wg & We & Wb & Wf) & WN & WA).
      destruct K7 as (Km & Kh & Ks & Ki & Kg & Ke & Kf).
       
      assert (IBK4 : CD.comp_ibk (Lof dk LBL1) g1 m1 m4).
      { apply (comp_ibk_trans _ g1 m1 m2 m4 IBKa).
        apply (comp_ibk_eq _ g1 gf m2 m4 Ki).
        apply (comp_ibk_ag st LB LBL1 m1 m2 m4 (Lof dk LBL1) p gf RH1 REPa IHf).
        intros a Ha _ Hp. apply AG24; [exact Ha| clear - Hp; lia]. }
       
      assert (RESg1 : forall (g2 : GS.gzst) (gh : ZH.zgS),
                GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)) (ZH.gs0 d2)
                  = Prog.MRet (g2, gh) ->
                WR.gz_wokwc g2 /\ (GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1 -> WR.gz_wokw g2)
                /\ GS.gz_avail_in g2 <= GS.gz_avail_in g1).
      { intros g2 gh E.
        assert (RUN1 : WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0))
                         StrError.strerror_m g1 ext flush (ZH.gs0 dk) = Prog.MRet ((-1, g2, ef), gh)).
        { rewrite MODEL. unfold ME. cbv beta. rewrite G1E. cbv delta [ZIface.sbind ZIface.sret] beta.
          rewrite E. reflexivity. }
        destruct (RR1 _ _ _ _ RUN1) as (WKG & WRS & RAV & _).
        split; [exact WKG|]. split; [| exact RAV].
        intros (_ & _ & _ & (WKs & _) & _). exact (WRS WKs). }
       
      destruct (gz_error_ret_run G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)) (fun g2 => (-1, g2, ef)) (ZH.gs0 d2))
        as (a3 & gh3 & E3 & S3 & C3).
      cbv beta in E3.
      destruct gh3 as [tk3 sc3 cf3 sy3 er3 lg3]. cbn [ZH.gs_sched32 ZH.gs_cfg ZH.gs0] in S3, C3. subst sc3 cf3.
      rewrite (zliftS_ext_gs0
                 (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)))
                              (fun g2 => ZIface.sret (-1, g2, ef)))
                 (fun hk => ZIface.sbind (ZIface.sbind (GzErrorS.gz_error_h hk G1 WM.ZW_ERRNO
                                                          (Some (StrError.strerror_m er1)))
                                                       (fun g2 => ZIface.sret (-1, g2, ef)))
                              (fun a => (fun (a0 : Z * GS.gzst * list Z) (_ : ZH.gzhooks ZH.zgS) => ZIface.sret a0) a hk))
                 d2).
      2: { cbv beta. rewrite E3. symmetry.
           assert (SBR : forall (A : Type) (mm : ZIface.SM ZH.zgS A) (s : ZH.zgS) (v : A * ZH.zgS),
                     mm s = Prog.MRet v -> ZIface.sbind mm (fun a => ZIface.sret a) s = Prog.MRet v).
           { intros A mm s [v1 v2] E. cbv delta [ZIface.sbind ZIface.sret] beta. rewrite E. reflexivity. }
           apply SBR. exact E3. }
      refine (ZK.zliftS_seq raw_malloc raw_free psegsUS _ _ ZHooksD.G0
                (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)))
                             (fun g2 => ZIface.sret (-1, g2, ef)))
                (fun (a0 : Z * GS.gzst * list Z) (_ : ZH.gzhooks ZH.zgS) => ZIface.sret a0) d2
                a3 tk3 sy3 er3 lg3 a3 tk3 sy3 er3 [] st
                (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL1 lo B p m1 g1 dk)
                _ _ E3 (fun l => eq_refl) _ _).
      +  
        pose (cet := @CD.comp_err_tail rc SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       rclientS gz_defrep gz_infrep D T HD_WRITE HT_ERR GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RAUXV_FRAME
                       GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK GZ_RPRES_WEAKEN GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS
                       GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RPRES_BLK
                       GZ_HEAP_APART_XSYS GZ_RHEAP_DISJ GZ_RHEAP_TLS0 str_out GZERROR_STACK_S GZERR_DEPTH GZ_BMAP_KEEP
                       GZ_BMAP_LOOKUP GZ_RHEAP_NODUP H_ERR).
        eapply (cet false WM.ZW_ERRNO (StrError.strerror_m er1) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc fc2
                  m1 st dk LB LBL1 lo B p g1 G1 ef j m4 d2 F b0 _ _ _ _ _ _ _ _ _ _ (wz 0));
          [exact PRE2| exact WH1| exact P0| exact P8| clear - PB; lia| intros HE; vm_compute in HE; discriminate HE|
           unfold GS.gz_s32, WM.ZW_ERRNO; clear; lia| vm_compute; reflexivity| | | exact RESg1| | |
           exact RP4| exact DS2| exact DC2| exact DA2| exact DB2| exact FR4| exact ST4| exact MI4| exact REP4| |
           exact IBK4].
        *  
          unfold gz_samexo, G1. rewrite Wm, Wh, Ws, Wi, Wg, We, Wb, Wf.
          exact (conj Km (conj Kh (conj Ks (conj Ki (conj Kg (conj Ke (conj BLf Kf))))))).
        *  
          intros b5 s5' E5. rewrite EO1' in E5. injection E5 as <- _. exists osf. unfold G1. rewrite Wo. exact EOf.
        * intros q2 H2 _. unfold G1. rewrite WN. exact (GPf q2 H2).
        * intros _. exists bi, bsi, ki. split; [unfold G1; rewrite Wi; exact EIf|]. split; [exact LKi|].
          unfold G1. rewrite WN, PV. exact C1364.
        * intros FBL.
          exact (@CD.comp_err_msg SYS_B RHEAP sched_fp rclientS gz_defrep gz_infrep str_out GZ_STR_OUT_RO GZ_RHEAP_NOT_RO
                   st m1 m4 LB LBL1 (Z_to_bv 64 (bv_unsigned sp - 96)) tp _ p _ b0 er1 RH1 MI4 REP4 FBL B1 B2 BA).
      +  
        intros d1 s1' ms1 HQ.
        apply (proj2 (ZK.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 a3 d1 s1' _ ms1)).
        unfold retD. apply implM_ret. apply evt_done.
        destruct a3 as [[r3 G3] e3].
        assert (MOD3 : WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0))
                         StrError.strerror_m g1 ext flush (ZH.gs0 dk)
                       = Prog.MRet ((r3, G3, e3), ZH.mkGS tk3 (DState.d_sched32 d2) (DState.d_cfg d2) sy3 er3 lg3)).
        { rewrite MODEL. unfold ME. cbv beta. rewrite G1E. exact E3. }
        exact (comp_post_rebase ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fc m m1 st s1' d dk d1 LB LBL LBL1
                 lo B p g g1 G3 r3 e3 ms1 WH PRE RP1 IBK1 BKP LKP DKE WH1 PERM EI1 EO1 GP1 SZ
                 (RRG r3 G3 e3 _ MOD3) HQ).
    - intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoCorrupt, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
  Qed.

   
  Lemma comp_tail_corU :
    forall (gf : GS.gzst) (ef : list Z) (gh0 : ZH.zgS) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word)
           (F : bvmap 5 word) (fc0 fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d dk : DS)
           (LB LBL LBL1 : list block) (p : Z) (g g1 : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z),
      0 <= flush <= 5 ->
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st dk m1 LBL1 fc B ->
      CD.comp_ibk (Lof d LBL) g m m1 ->
      GC.gz_bkeep d dk LBL (GSP.gzfp (Lof d LBL) p g) -> GC.gz_lkeep bmapS d dk LBL LBL1 ->
      DState.d_sched32 dk = DState.d_sched32 d -> DState.d_cfg dk = DState.d_cfg d ->
      DState.d_alloc_n dk = DState.d_alloc_n d -> dk = ZK.zexit (ghost_of dk) d ->
      rw_cells psegsUS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      stk psegsUS m1 lo (bv_unsigned sp + -96) ->
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1 ->
      Permutation (GS.gz_blks g1) (GS.gz_blks g) -> GS.gz_in g1 = GS.gz_in g ->
      (forall b s, GS.gz_out g = Some (b, s) -> exists s1, GS.gz_out g1 = Some (b, s1)) ->
      (forall q0, GS.gz_next_in g = GS.GpBuf q0 -> exists q1, GS.gz_next_in g1 = GS.GpBuf q1) ->
      GS.gz_size g1 <> 0 -> GS.gz_direct g1 = 0 -> GS.gz_finish g1 = 0 ->
      (forall a, GS.gz_next_in g1 = GS.GpAt a -> 0 < GS.gz_avail_in g1 ->
         0 < a /\ GS.gz_avail_in g1 < 2 ^ 31 /\ a + GS.gz_avail_in g1 < 2 ^ 63
         /\ bytes_at psegsUS m a (map (Z_to_bv 8) (WM.zfirst (GS.gz_avail_in g1) ext)) /\ WM.byte_list ext
         /\ GS.gz_avail_in g1 <= Z.of_nat (length ext)
         /\ GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (GS.gz_avail_in g1)
         /\ (forall x, a <= x < a + GS.gz_avail_in g1 -> ~ GSP.gzfp (Lof d LBL) p g x)) ->
      ((forall a, GS.gz_next_in g1 <> GS.GpAt a) \/ GS.gz_avail_in g1 = 0 -> ext = []) ->
      comp_entry_gpat0 LB sp tp (Lof d LBL) p g1 ->
      (forall (r : Z) (G : GS.gzst) (e : list Z) (gh' : ZH.zgS),
         WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
           g1 ext flush (ZH.gs0 dk) = Prog.MRet ((r, G, e), gh') -> comp_rr g G) ->
      negb (GS.gz_reset g1 =? 0) && (GS.gz_avail_in g1 =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
      WM.dloop (ZH.hooksS ZHooksD.G0) (WM.dfuel (comp_g0 g1)) (comp_g0 g1) ext flush 0 (ghost_of dk)
        = Prog.MRet ((WM.CoCorrupt, gf, ef), gh0) ->
      ZH.gs_log gh0 = ZH.gs_log (ghost_of dk) ->
      implM psegsUS (GW.gz_comp_z g1 ext flush dk) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) x10 x11 x12 x13 x14 x15 x16 x17
                 (wz flush) x19 x20 x21 x22 x23 x24 x25 s10 s11 x28 x29 x30 x31)
            F (wz CU.CP_124) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros gf ef gh0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31
           F fc0 fc m m1 j st d dk LB LBL LBL1 p g g1 flush ext lo B
           FLR WH PRE RP1 IBK1 BKP LKP DS DC DA DKE FR1 ST1 WH1 PERM EI1 EO1 GP1 SZ DR0 FN0 GPA EX0 EG0 RRG RSN DL LG.
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & LRd & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof RP1 as ((MI1 & STk1 & _ & RH1 & LR1 & _) & _).
    pose proof WH1 as (MD1 & REP1 & HV1 & (WK1 & NI1) & HIN1).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; zlia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; zlia)).
      clear - H0 H1. zlia. }
    assert (DBk : DState.d_blocks dk = DState.d_blocks d)
      by (clear - DKE; rewrite DKE; unfold ZK.zexit; destruct d; reflexivity).
    assert (P0 : 0 < p /\ p mod 8 = 0).
    { pose proof REP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BS & _).
      pose proof BS as (ks & Lks & Aks & Nks).
      destruct (proj1 (proj2 HIN) (GS.gz_self g) ltac:(left; reflexivity)) as (ks' & Lks' & Iks').
      rewrite Lks in Lks'. injection Lks' as <-.
      pose proof (GZ_RHEAP_POS st (LB ++ LBL) m ks HR ltac:(apply in_or_app; right; exact Iks')) as POS.
      pose proof (GZ_RHEAP_ALIGN st (LB ++ LBL) m ks HR ltac:(apply in_or_app; right; exact Iks')) as ALG.
      split; [zlia|]. clear - Aks ALG. zlia. }
    destruct P0 as (P0 & P8).
     
    assert (LD1 : forall b k, Lof d LBL b = Some k -> Lof dk LBL1 b = Some k)
      by (intros b k Lb; exact (comp_lof_keep st LB LBL LBL1 m1 d dk b k LRd LR1 RH1 DBk LKP Lb)).
    pose proof HIN as (ND0 & HINb & INJ).
    pose proof HIN1 as (ND1 & HINb1 & INJ1).
    assert (B1B : forall b, In b (GS.gz_blks g1) -> In b (GS.gz_blks g)) by (intros b Hb; exact (Permutation_in _ PERM Hb)).
    assert (LDb : forall b k, In b (GS.gz_blks g1) -> Lof dk LBL1 b = Some k -> Lof d LBL b = Some k).
    { intros b k Hb Lb. destruct (HINb b (B1B b Hb)) as (k' & Lk' & _).
      rewrite (LD1 b k' Lk') in Lb. injection Lb as <-. exact Lk'. }
    set (X1 := GSP.gzfp (Lof d LBL) p g) in *.
    set (X2 := GSP.gzfp (Lof dk LBL1) p g1).
    assert (FRS : cells_size [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] = 96%nat)
      by reflexivity.
    assert (STF1 : stk psegsUS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells psegsUS m1 _ _ FR1) as SKf. rewrite FRS in SKf.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SKf by (clear; lia).
      exact (FR.stk_merge psegsUS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SKf
               ltac:(clear - LOD HD_WRITE HATOP; first [lia| zlia])). }
    assert (X1IN : forall a, X1 a -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN Ha)).
     
    assert (RA2 : bv_unsigned ra mod 2 = 0) by (pose proof PRE as (_ & (_ & _ & HRA & _)); exact HRA).
    pose proof (@KIT.gzk_pre_k rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 D T D T 0
                  m st d LB LBL ra ra sp tp fc0 lo B X1 st dk m1 LBL1 fc) as PRE2.
    specialize (PRE2 ltac:(clear; lia) eq_refl ltac:(clear - HD_WRITE; lia) ltac:(clear; lia) ltac:(clear; lia)
                  PRE RP1 X1IN DS DC DA
                  ltac:(replace (bv_unsigned sp - 0) with (bv_unsigned sp) by (clear; lia); exact STF1) RA2).
    replace (bv_unsigned sp - 0) with (bv_unsigned sp) in PRE2 by (clear; lia).
    rewrite wz_unsigned in PRE2.
    pose proof (KIT.gzk_inv_init psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  D T 0 m1 st dk LB LBL1 ra sp tp fc lo B m1 ltac:(clear - HD_WRITE; lia) PRE2
                  (FR.munch_refl _ m1) (FR.wmono_refl psegsUS m1) MI1 STF1) as RP0F.
    assert (RP0 : cpost sp tp LB LBL1 X2 lo m1 st dk m1 LBL1 fc B).
    { apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL1 (fun _ => False)); [exact RP0F| intros x []]. }
     
    assert (XIN2 : forall a, X2 a -> GC.gz_in_blks (LB ++ LBL1) a)
      by (intros a Ha; exact (comp_gzfp_listed_r m1 _ LB LBL1 p g1 a REP1 HIN1 Ha)).
    assert (XSB2 : forall a, p <= a < p + 248 -> X2 a) by (intros a Ha; left; exact Ha).
    pose proof REP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BS & _).
    pose proof REP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BS1 & _ & _ & _ & _ & _ &
                        _ & _ & _ & _ & APT1).
    assert (XSUB : forall a, X2 a -> X1 a)
      by (intros a Ha; exact (comp_gzfp_sub st LB LBL1 m1 _ _ p g g1 a RH1 HIN1 BS BS1 B1B LD1 LDb Ha)).
    assert (XOWN2 : forall b0 k a, In b0 (GSP.gz_owned g1) -> (forall s0, GS.gz_in g1 <> Some (b0, s0)) ->
                      Lof dk LBL1 b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k -> X2 a).
    { intros b0 k a Hb Hn Lk Hr.
      assert (Hb1 : In b0 (GS.gz_blks g1))
        by (unfold GSP.gz_owned in Hb; destruct (GS.gz_blks g1); [destruct Hb| right; exact Hb]).
      right; exists b0, k; split; [exact Hb1| split; [exact (GSP.owned_not_self _ _ _ _ APT1 BS1 Hb)|
                                                     split; [exact Lk| exact Hr]]]. }
    assert (GPA2 : forall a, GS.gz_next_in g1 = GS.GpAt a -> 0 < GS.gz_avail_in g1 ->
       0 < a /\ GS.gz_avail_in g1 < 2 ^ 31 /\ a + GS.gz_avail_in g1 < 2 ^ 63
       /\ bytes_at psegsUS m1 a (map (Z_to_bv 8) (WM.zfirst (GS.gz_avail_in g1) ext)) /\ WM.byte_list ext
       /\ GS.gz_avail_in g1 <= Z.of_nat (length ext)
       /\ GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (GS.gz_avail_in g1)
       /\ (forall x, a <= x < a + GS.gz_avail_in g1 -> ~ X2 x)).
    { intros a NQ AP. destruct (GPA a NQ AP) as (AP0 & AVL & A63 & BYa & BLe & ALe & SK & NX).
      split; [exact AP0|]. split; [exact AVL|]. split; [exact A63|].
      split.
      { apply (comp_bytes_keep sp tp LB LBL X1 lo m st dk m1 LBL1 fc B a (GS.gz_avail_in g1) _ RP1 SK NX AP0
                 ltac:(clear - A63; lia)); [| exact BYa].
        rewrite length_map. unfold WM.zfirst. rewrite length_firstn. clear - AP; lia. }
      split; [exact BLe|]. split; [exact ALe|]. split; [exact SK|].
      intros x Hx H1. exact (NX x Hx (XSUB x H1)). }
    assert (EG2 : comp_entry_gpat0 LB sp tp (Lof dk LBL1) p g1).
    { intros a NQ A0. destruct (EG0 a NQ A0) as [AZ|(n0 & N0 & AP0 & A63 & SK & NX)]; [left; exact AZ| right].
      exists n0. split; [exact N0|]. split; [exact AP0|]. split; [exact A63|]. split; [exact SK|].
      intros x Hx Hf. exact (NX x Hx (comp_gzfp_lof _ _ p g1 x LDb Hf)). }
     
    assert (AV1 : 0 <= GS.gz_avail_in g1).
    { destruct (comp_fields m1 _ p g1 REP1) as (_ & _ & _ & RG).
      unfold GS.gz_ranges, GS.gz_u32, GS.gz_s32, GS.gz_s64 in RG. zlia. }
    pose proof PRE2 as ((_ & _ & _ & _ & _ & (SC2 & _) & _) & _).
    assert (RR1 : forall (r : Z) (G : GS.gzst) (e : list Z) (gh' : ZH.zgS),
               WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
                 g1 ext flush (ZH.gs0 dk) = Prog.MRet ((r, G, e), gh') -> comp_rr g1 G).
    { intros r G e gh' E.
      exact (comp_rr_run g1 ext flush (ZH.gs0 dk) r G e gh' WK1 FLR SZ
               (comp_hax_atU m1 LB sp tp X2 g1 ext AV1 GPA2 EX0) EX0 (SCP.sys_cells_wf _ _ _ _ SC2) E). }
     
    pose proof (keep7_trans _ _ _ (comp_g0_keep7 g1) (dloop_keep7 _ _ _ _ _ _ _ _ _ _ DL)) as K7.
    destruct (dloop_sc _ _ _ _ _ _ _ _ DL) as (SG1 & CG1 & LG1).
    destruct gh0 as [tk1 sc1 cf1 sy1 er1 lg1].
    cbn [ZH.gs_log ZH.gs_sched32 ZH.gs_cfg ghost_of] in LG1, SG1, CG1. subst lg1 sc1 cf1.
    pose (GH1 := ZH.mkGS tk1 (DState.d_sched32 dk) (DState.d_cfg dk) sy1 er1 []).
    pose (ME := fun (_ : unit) (hk : ZH.gzhooks ZH.zgS) =>
                  ZIface.sbind (GzErrorS.gz_error_h hk gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT))
                    (fun g2 => ZIface.sret (-1, g2, ef))).
    assert (MODEL : WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
                      g1 ext flush (ZH.gs0 dk) = ME tt (ZH.hooksS ZHooksD.G0) GH1)
      by exact (comp_x_deflcor g1 ext flush dk gf ef _ SZ DR0 FN0 RSN DL).
    unfold GW.gz_comp_z.
    rewrite (zliftS_ext_gs0 _ (fun hk => ZIface.sbind ((fun _ _ => Prog.MRet (tt, GH1)) hk) (fun a => ME a hk)) dk).
    2: { cbv beta. rewrite MODEL. reflexivity. }
    destruct (gz_error_ret_run gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT) (fun g2 => (-1, g2, ef)) GH1)
      as (a2' & gh2 & E2 & S2 & C2).
    destruct gh2 as [tk2 sc2 cf2 sy2 er2 lg2]. cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. unfold GH1 in S2, C2.
    cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. subst sc2 cf2.
    match goal with |- implM _ _ _ ?POST ?MS0 =>
      refine (ZK.zliftS_seq raw_malloc raw_free psegsUS _ _ ZHooksD.G0 (fun _ _ => Prog.MRet (tt, GH1)) ME dk tt tk1 sy1
                er1 [] a2' tk2 sy2 er2 lg2 st
                (fun r s ms => implM psegsUS (ZH.zliftS raw_malloc raw_free ZHooksD.G0 (ME (fst r)) (snd r)) s POST ms)
                POST MS0 eq_refl _ _ (fun d1 s1 ms1 H => H))
    end.
    { intros l. exact (lfr_gz_error_ret gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT) (fun g2 => (-1, g2, ef)) _ _ _ E2 l). }
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free psegsUS _ ZHooksD.G0 _ dk tt GH1); [reflexivity| reflexivity|].
     
    apply (comp_walk_124U _ ra sp gp tp fc fc m1 st dk LB LBL1 lo B X2 p flush ext g1
             [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m1 dk F
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 s10 s11 x28 x29 x30 x31);
      [exact FLR| exact PRE2| exact RP0| exact XIN2| exact XSB2| exact XOWN2| reflexivity| reflexivity| reflexivity|
       symmetry; exact (ZK.zexit_gs0 dk)| exact FR1| exact FRS| exact ST1| exact WH1| exact SZ| exact DR0| exact RSN|
       exact GPA2| exact EX0| exact EG2| | | ].
    - intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoOk, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
    - intros until 4. match goal with H : WM.dloop _ _ _ _ _ _ _ = Prog.MRet ((WM.CoWrite _, _, _), _) |- _ =>
        rewrite DL in H; discriminate H end.
    -  
      intros bi bsi ki b os g' ext' gh' d' m' fc' y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y28 y29 y30 y31
             GIN1 LKi EO1' EQd GH DKE' DS' DC' DA' RP' FR' ST' WMa IBKa REPa XFa.
      rewrite DL in EQd. injection EQd as <- <- <-.
      pose proof RP' as ((MI' & _) & _).
      apply (CU.cp_cor _ p m' F fc').
      apply evt_done.
      cbv beta. cbn [fst snd]. unfold ME. cbv beta.
      assert (G1E : GH1 = ZH.gs0 d') by exact GH.
      assert (ED : ZK.zexit GH1 dk = d') by (rewrite G1E; symmetry; exact DKE').
      rewrite ED.
      assert (DB' : DState.d_blocks d' = DState.d_blocks dk)
        by (clear - DKE'; rewrite DKE'; unfold ZK.zexit; destruct dk; reflexivity).
       
      pose proof XFa as (WVf & BLf & EIf & (osf & EOf) & (qif & NKf & C136f & _) & GPf).
      destruct K7 as (Km & Kh & Ks & Ki & Kg & Ke & Kf).
      assert (SXo : gz_samexo g1 gf) by exact (conj Km (conj Kh (conj Ks (conj Ki (conj Kg (conj Ke (conj BLf Kf))))))).
      assert (PV : GSP.gz_ptr_val (blk_addr ki) (GS.gz_next_in gf) = blk_addr ki + qif).
      { destruct NKf as [[(NQ & _)|(NQ & _ & QZ)]|(NQ & _)]; rewrite NQ; cbn [GSP.gz_ptr_val];
          [reflexivity| clear - QZ; lia| reflexivity]. }
       
      assert (RESg1 : forall (g2 : GS.gzst) (gh : ZH.zgS),
                GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT) (ZH.gs0 d')
                  = Prog.MRet (g2, gh) ->
                WR.gz_wokwc g2 /\ (GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1 -> WR.gz_wokw g2)
                /\ GS.gz_avail_in g2 <= GS.gz_avail_in g1).
      { intros g2 gh E.
        assert (RUN1 : WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0))
                         StrError.strerror_m g1 ext flush (ZH.gs0 dk) = Prog.MRet ((-1, g2, ef), gh)).
        { rewrite MODEL. unfold ME. cbv beta. rewrite G1E. cbv delta [ZIface.sbind ZIface.sret] beta.
          rewrite E. reflexivity. }
        destruct (RR1 _ _ _ _ RUN1) as (WKG & WRS & RAV & _).
        split; [exact WKG|]. split; [| exact RAV].
        intros (_ & _ & _ & (WKs & _) & _). exact (WRS WKs). }
       
      destruct (gz_error_ret_run gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT) (fun g2 => (-1, g2, ef)) (ZH.gs0 d'))
        as (a3 & gh3 & E3 & S3 & C3).
      cbv beta in E3.
      destruct gh3 as [tk3 sc3 cf3 sy3 er3 lg3]. cbn [ZH.gs_sched32 ZH.gs_cfg ZH.gs0] in S3, C3. subst sc3 cf3.
      rewrite (zliftS_ext_gs0
                 (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT))
                              (fun g2 => ZIface.sret (-1, g2, ef)))
                 (fun hk => ZIface.sbind (ZIface.sbind (GzErrorS.gz_error_h hk gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT))
                                                       (fun g2 => ZIface.sret (-1, g2, ef)))
                              (fun a => (fun (a0 : Z * GS.gzst * list Z) (_ : ZH.gzhooks ZH.zgS) => ZIface.sret a0) a hk))
                 d').
      2: { cbv beta. rewrite E3. symmetry.
           assert (SBR : forall (A : Type) (mm : ZIface.SM ZH.zgS A) (s : ZH.zgS) (v : A * ZH.zgS),
                     mm s = Prog.MRet v -> ZIface.sbind mm (fun a => ZIface.sret a) s = Prog.MRet v).
           { intros A mm s [v1 v2] E. cbv delta [ZIface.sbind ZIface.sret] beta. rewrite E. reflexivity. }
           apply SBR. exact E3. }
      refine (ZK.zliftS_seq raw_malloc raw_free psegsUS _ _ ZHooksD.G0
                (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk gf WM.ZW_STREAM_ERROR (Some WM.MSG_CORRUPT))
                             (fun g2 => ZIface.sret (-1, g2, ef)))
                (fun (a0 : Z * GS.gzst * list Z) (_ : ZH.gzhooks ZH.zgS) => ZIface.sret a0) d'
                a3 tk3 sy3 er3 lg3 a3 tk3 sy3 er3 [] st
                (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL1 lo B p m1 g1 dk)
                _ _ E3 (fun l => eq_refl) _ _).
      +  
        pose (cet := @CD.comp_err_tail rc SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       rclientS gz_defrep gz_infrep D T HD_WRITE HT_ERR GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RAUXV_FRAME
                       GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK GZ_RPRES_WEAKEN GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS
                       GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RPRES_BLK
                       GZ_HEAP_APART_XSYS GZ_RHEAP_DISJ GZ_RHEAP_TLS0 str_out GZERROR_STACK_S GZERR_DEPTH GZ_BMAP_KEEP
                       GZ_BMAP_LOOKUP GZ_RHEAP_NODUP H_ERR).
        eapply (cet true WM.ZW_STREAM_ERROR WM.MSG_CORRUPT ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc fc'
                  m1 st dk LB LBL1 lo B p g1 gf ef j m' d' F (wz AddrUS.a_gz_comp_1));
          [exact PRE2| exact WH1| exact P0| exact P8| clear - PB; lia| intros HE; vm_compute in HE; discriminate HE|
           unfold GS.gz_s32, WM.ZW_STREAM_ERROR; clear; lia| vm_compute; reflexivity| exact SXo| | exact RESg1| | |
           exact RP'| exact DS'| exact DC'| exact DA'| exact DB'| exact FR'| exact ST'| exact MI'| exact REPa| |
           exact IBKa].
        *  
          intros b5 s5' E5. rewrite EO1' in E5. injection E5 as <- _. exists osf. exact EOf.
        * intros q2 H2 _. exact (GPf q2 H2).
        * intros _. exists bi, bsi, ki. split; [exact EIf|]. split; [exact LKi|]. rewrite PV. exact C136f.
        * intros FBL.
          exact (@CD.comp_cor_msg SYS_B RHEAP sched_fp rclientS gz_defrep gz_infrep str_out GZ_STR_OUT_RO GZ_RHEAP_NOT_RO
                   st m1 m' LB LBL1 (Z_to_bv 64 (bv_unsigned sp - 96)) tp _ p gf RH1 MI' REPa FBL).
      +  
        intros d1 s1' ms1 HQ.
        apply (proj2 (ZK.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 a3 d1 s1' _ ms1)).
        unfold retD. apply implM_ret. apply evt_done.
        destruct a3 as [[r3 G3] e3].
        assert (MOD3 : WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0))
                         StrError.strerror_m g1 ext flush (ZH.gs0 dk)
                       = Prog.MRet ((r3, G3, e3), ZH.mkGS tk3 (DState.d_sched32 d') (DState.d_cfg d') sy3 er3 lg3)).
        { rewrite MODEL. unfold ME. cbv beta. rewrite G1E. exact E3. }
        exact (comp_post_rebase ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fc m m1 st s1' d dk d1 LB LBL LBL1
                 lo B p g g1 G3 r3 e3 ms1 WH PRE RP1 IBK1 BKP LKP DKE WH1 PERM EI1 EO1 GP1 SZ
                 (RRG r3 G3 e3 _ MOD3) HQ).
  Qed.

  

  Lemma comp_tailU :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word)
           (F : bvmap 5 word) (fc0 fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d dk : DS)
           (LB LBL LBL1 : list block) (p : Z) (g g1 : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z),
      0 <= flush <= 5 ->
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st dk m1 LBL1 fc B ->
      CD.comp_ibk (Lof d LBL) g m m1 ->
      GC.gz_bkeep d dk LBL (GSP.gzfp (Lof d LBL) p g) -> GC.gz_lkeep bmapS d dk LBL LBL1 ->
      DState.d_sched32 dk = DState.d_sched32 d -> DState.d_cfg dk = DState.d_cfg d ->
      DState.d_alloc_n dk = DState.d_alloc_n d -> dk = ZK.zexit (ghost_of dk) d ->
      rw_cells psegsUS m1 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      stk psegsUS m1 lo (bv_unsigned sp + -96) ->
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m1 dk LBL1 p g1 ->
      Permutation (GS.gz_blks g1) (GS.gz_blks g) -> GS.gz_in g1 = GS.gz_in g ->
      (forall b s, GS.gz_out g = Some (b, s) -> exists s1, GS.gz_out g1 = Some (b, s1)) ->
      (forall q0, GS.gz_next_in g = GS.GpBuf q0 -> exists q1, GS.gz_next_in g1 = GS.GpBuf q1) ->
      GS.gz_size g1 <> 0 -> GS.gz_direct g1 = 0 -> GS.gz_finish g1 = 0 ->
      (forall a, GS.gz_next_in g1 = GS.GpAt a -> 0 < GS.gz_avail_in g1 ->
         0 < a /\ GS.gz_avail_in g1 < 2 ^ 31 /\ a + GS.gz_avail_in g1 < 2 ^ 63
         /\ bytes_at psegsUS m a (map (Z_to_bv 8) (WM.zfirst (GS.gz_avail_in g1) ext)) /\ WM.byte_list ext
         /\ GS.gz_avail_in g1 <= Z.of_nat (length ext)
         /\ GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (GS.gz_avail_in g1)
         /\ (forall x, a <= x < a + GS.gz_avail_in g1 -> ~ GSP.gzfp (Lof d LBL) p g x)) ->
      ((forall a, GS.gz_next_in g1 <> GS.GpAt a) \/ GS.gz_avail_in g1 = 0 -> ext = []) ->
      comp_entry_gpat0 LB sp tp (Lof d LBL) p g1 ->
      (forall (r : Z) (G : GS.gzst) (e : list Z) (gh' : ZH.zgS),
         WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
           g1 ext flush (ZH.gs0 dk) = Prog.MRet ((r, G, e), gh') -> comp_rr g G) ->
      implM psegsUS (GW.gz_comp_z g1 ext flush dk) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) x10 x11 x12 x13 x14 x15 x16 x17
                 (wz flush) x19 x20 x21 x22 x23 x24 x25 s10 s11 x28 x29 x30 x31)
            F (wz CU.CP_124) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31
           F fc0 fc m m1 j st d dk LB LBL LBL1 p g g1 flush ext lo B
           FLR WH PRE RP1 IBK1 BKP LKP DS DC DA DKE FR1 ST1 WH1 PERM EI1 EO1 GP1 SZ DR0 FN0 GPA EX0 EG0 RRG.
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & LRd & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof RP1 as ((MI1 & STk1 & _ & RH1 & LR1 & _) & _).
    pose proof WH1 as (MD1 & REP1 & HV1 & (WK1 & NI1) & HIN1).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; zlia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; zlia)).
      clear - H0 H1. zlia. }
    assert (DBk : DState.d_blocks dk = DState.d_blocks d)
      by (clear - DKE; rewrite DKE; unfold ZK.zexit; destruct d; reflexivity).
    assert (P0 : 0 < p).
    { pose proof REP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BS & _).
      pose proof BS as (ks & Lks & Aks & Nks).
      destruct (proj1 (proj2 HIN) (GS.gz_self g) ltac:(left; reflexivity)) as (ks' & Lks' & Iks').
      rewrite Lks in Lks'. injection Lks' as <-.
      pose proof (GZ_RHEAP_POS st (LB ++ LBL) m ks HR ltac:(apply in_or_app; right; exact Iks')) as POS. zlia. }
     
    assert (LD1 : forall b k, Lof d LBL b = Some k -> Lof dk LBL1 b = Some k)
      by (intros b k Lb; exact (comp_lof_keep st LB LBL LBL1 m1 d dk b k LRd LR1 RH1 DBk LKP Lb)).
    pose proof HIN as (ND0 & HINb & INJ).
    pose proof HIN1 as (ND1 & HINb1 & INJ1).
    assert (B1B : forall b, In b (GS.gz_blks g1) -> In b (GS.gz_blks g)) by (intros b Hb; exact (Permutation_in _ PERM Hb)).
    assert (LDb : forall b k, In b (GS.gz_blks g1) -> Lof dk LBL1 b = Some k -> Lof d LBL b = Some k).
    { intros b k Hb Lb. destruct (HINb b (B1B b Hb)) as (k' & Lk' & _).
      rewrite (LD1 b k' Lk') in Lb. injection Lb as <-. exact Lk'. }
    set (X1 := GSP.gzfp (Lof d LBL) p g) in *.
    set (X2 := GSP.gzfp (Lof dk LBL1) p g1).
    assert (FRS : cells_size [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] = 96%nat)
      by reflexivity.
    assert (STF1 : stk psegsUS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells psegsUS m1 _ _ FR1) as SKf. rewrite FRS in SKf.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SKf by (clear; lia).
      exact (FR.stk_merge psegsUS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SKf
               ltac:(clear - LOD HD_WRITE HATOP; first [lia| zlia])). }
     
    destruct (negb (GS.gz_reset g1 =? 0) && (GS.gz_avail_in g1 =? 0) && (flush =? WM.ZW_NO_FLUSH)) eqn:RSN.
    2: {  
      destruct (dloop_mret (WM.dfuel (comp_g0 g1)) (comp_g0 g1) ext flush 0 (ghost_of dk))
        as (((co & gf) & ef) & gh0 & DL & LG).
      destruct co as [| rt |].
      - exact (comp_tail_okU gf ef gh0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 F fc0 fc m m1 j st d dk LB LBL LBL1 p g g1 flush ext lo B FLR WH PRE RP1 IBK1 BKP LKP DS DC DA DKE FR1 ST1 WH1 PERM EI1 EO1 GP1 SZ DR0 FN0 GPA EX0 EG0 RRG RSN DL LG).
      - exact (comp_tail_wrU rt gf ef gh0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 F fc0 fc m m1 j st d dk LB LBL LBL1 p g g1 flush ext lo B FLR WH PRE RP1 IBK1 BKP LKP DS DC DA DKE FR1 ST1 WH1 PERM EI1 EO1 GP1 SZ DR0 FN0 GPA EX0 EG0 RRG RSN DL LG).
      - exact (comp_tail_corU gf ef gh0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 F fc0 fc m m1 j st d dk LB LBL LBL1 p g g1 flush ext lo B FLR WH PRE RP1 IBK1 BKP LKP DS DC DA DKE FR1 ST1 WH1 PERM EI1 EO1 GP1 SZ DR0 FN0 GPA EX0 EG0 RRG RSN DL LG). }
     
    apply andb_true_iff in RSN. destruct RSN as (RSN & FL0). apply andb_true_iff in RSN. destruct RSN as (RS1 & AV0).
    apply negb_true_iff in RS1. apply Z.eqb_neq in RS1. apply Z.eqb_eq in AV0. apply Z.eqb_eq in FL0.
    unfold WM.ZW_NO_FLUSH in FL0. subst flush.
    assert (MODEL : WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
                      g1 ext 0 (ZH.gs0 dk) = Prog.MRet ((0, g1, ext), ZH.gs0 dk)).
    { unfold WM.gz_comp_x.
      destruct (Z.eqb_spec (GS.gz_size g1) 0) as [E|_]; [contradiction|].
      cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
      rewrite DR0, FN0. cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS ZH.gs0 GzErrorS.gz_error_h WM.werr].
      unfold WM.gz_comp_tail.
      replace (GS.gz_reset g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact RS1).
      rewrite AV0. reflexivity. }
    destruct (RRG 0 g1 ext (ZH.gs0 dk) MODEL) as (WKG1 & WRS & RAV & RHV).
    unfold GW.gz_comp_z.
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free psegsUS _ ZHooksD.G0 _ dk (0, g1, ext) (ZH.gs0 dk)).
    { exact MODEL. }
    { reflexivity. }
    rewrite (ZK.zexit_gs0 dk).
    pose proof WK1 as ((MDW1 & _ & _ & _ & _ & _ & RSR1 & _ & _ & _) & _).
    assert (RSV : GS.gz_reset g1 = 1) by (destruct RSR1 as [H|H]; [contradiction| exact H]).
    destruct (comp_rfcells m1 _ p g1 REP1 MDW1) as (C104 & _).
    destruct (comp_fields m1 _ p g1 REP1) as (_ & _ & C144 & _).
    rewrite RSV in C104. rewrite AV0 in C144.
    apply (CU.cp_rsn _ p 1 m1 F fc); [exact P0| clear - PB HAH; lia| clear; lia| clear; lia| exact C104| exact C144|].
    apply CU.cp_s0.
    eapply (CU.cp_epi _ (bv_unsigned sp) lo j);
      [exact MI1| exact ST1| clear - LOD HD_WRITE HATOP; first [lia| zlia]| exact FR1|].
    intros STF. rewrite wz_unsigned.
    apply evt_done.
     
    unfold comp_c_post5, CD.comp_c_post5, GW.gz_w_post.
    do 14 eexists. exists F, fc, m1, LBL1.
    split; [reflexivity|].
    split; [exact RP1|].
    split; [exact BKP|].
    split; [exact LKP|].
    split; [exact WH1|].
    split.
    { split.
      - intros b0 s0' E0. exists s0'. split; [rewrite EI1; exact E0|].
        destruct (HINb b0 ltac:(apply GSP.in_owned_in in E0; unfold GSP.gz_owned in E0;
                                 destruct (GS.gz_blks g); [destruct E0| right; exact E0])) as (k0 & Lk0 & _).
        rewrite Lk0. exact (LD1 b0 k0 Lk0).
      - intros b0 s0' E0. destruct (EO1 b0 s0' E0) as (s1g & E1g). exists s1g. split; [exact E1g|].
        destruct (HINb b0 ltac:(apply GSP.in_owned_out in E0; unfold GSP.gz_owned in E0;
                                 destruct (GS.gz_blks g); [destruct E0| right; exact E0])) as (k0 & Lk0 & _).
        rewrite Lk0. exact (LD1 b0 k0 Lk0). }
    split.
    { intros (_ & _ & _ & (WKs & _) & _). pose proof (WRS WKs) as WKW1.
      split; [exact MD1|]. split; [exact REP1|]. split; [exact HV1|].
      split; [split; [exact WKW1| exact NI1]| exact HIN1]. }
    split; [exact RAV|].
    split; [intros q2 H2 _; exact (GP1 q2 H2)|].
    exact IBK1.
  Qed.

   
  Lemma comp_body_defl_f0 :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z)
           (g : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z) (j : list byte),
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      CD.comp_handoff ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 lo m m1 j ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> 0 <= flush <= 5 -> bv_signed y18 = flush ->
      (forall a, GS.gz_next_in g = GS.GpAt a -> 0 < GS.gz_avail_in g ->
         0 < a /\ GS.gz_avail_in g < 2 ^ 31 /\ a + GS.gz_avail_in g < 2 ^ 63
         /\ bytes_at psegsUS m a (map (Z_to_bv 8) (WM.zfirst (GS.gz_avail_in g) ext)) /\ WM.byte_list ext
         /\ GS.gz_avail_in g <= Z.of_nat (length ext)
         /\ GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (GS.gz_avail_in g)
         /\ (forall x, a <= x < a + GS.gz_avail_in g -> ~ GSP.gzfp (Lof d LBL) p g x)) ->
      ((forall a, GS.gz_next_in g <> GS.GpAt a) \/ GS.gz_avail_in g = 0 -> ext = []) ->
      comp_entry_gpat0 LB sp tp (Lof d LBL) p g ->
      GS.gz_finish g = 0 ->
      implM psegsUS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz 0) y11 y12 y13 y14 y15 y16 y17
                 y18 y19 y20 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
            F (wz CU.CP_ec) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
           F fc m m1 st d LB LBL p g flush ext lo B j WH PRE (MU1 & WM1 & MI1 & ST1 & FR1) SZ DR0 FLR FLS GPA EX0 EG0 FN0.
     
    rewrite (comp_wz_flush y18 flush FLS (proj1 FLR)).
     
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & _).
    destruct (comp_fields m _ p g REP) as (C40 & C64 & C144 & RG).
    pose proof WK as ((MDW & _) & _).
    destruct (comp_rfcells m _ p g REP MDW) as (C104 & C108).
    rewrite FN0 in C108.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    pose proof (comp_state_align st m d LB LBL p g HR REP HIN) as PA.
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (AV0 : 0 <= GS.gz_avail_in g).
    { unfold GS.gz_ranges, GS.gz_u32, GS.gz_s32, GS.gz_s64 in RG. clear - RG. lia. }
     
    assert (KP := comp_frame_keep m m1 (bv_unsigned sp) lo HATOP
                    ltac:(clear - LOD HD_WRITE; unfold TS.WRITE_DEPTH in *; lia) MU1).
    assert (KPC : forall A cs, rw_cells psegsUS m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= ATOP ->
                    rw_cells psegsUS m1 A cs).
    { intros A cs C H0 H1. apply (GSP.rw_cells_agree psegsUS m m1 _ _ C WM1). intros a Ha. apply KP.
      clear - H0 H1 Ha. lia. }
    pose proof (KPC _ _ C108 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C108'.
     
    assert (STF1 : stk psegsUS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells psegsUS m1 _ _ FR1) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by (clear; lia).
      exact (FR.stk_merge psegsUS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SK
               ltac:(first [clear - LOD HD_WRITE SPR; unfold TS.WRITE_DEPTH in *; lia| lia])). }
    assert (MU1m : FR.munch [(bv_unsigned sp - 96, bv_unsigned sp)] m m1).
    { replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by (clear; lia). exact MU1. }
    assert (RP1 : cpost sp tp LB LBL (GSP.gzfp (Lof d LBL) p g) lo m st d m1 LBL fc B).
    { apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False)); [| intros x []].
      exact (KIT.gzk_inv_init psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               D T 96 m st d LB LBL ra sp tp fc lo B m1
               ltac:(clear - HD_WRITE; unfold TS.WRITE_DEPTH in *; lia) PRE MU1m WM1 MI1 STF1). }
     
    assert (DKE : d = ZK.zexit (ghost_of d) d).
    { first [exact (eq_sym (ZK.zexit_gs0 d))
            | assert (DK0 : forall d0 : DS, d0 = ZK.zexit (ghost_of d0) d0)
                by (intros d0; destruct d0; destruct d_t; reflexivity);
              exact (DK0 d)]. }
     
    assert (RRG : forall (r : Z) (G : GS.gzst) (e : list Z) (gh' : ZH.zgS),
               WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
                 g ext flush (ZH.gs0 d) = Prog.MRet ((r, G, e), gh') -> comp_rr g G).
    { intros r G e gh' ERG.
      exact (comp_rr_run g ext flush (ZH.gs0 d) r G e gh' WK FLR SZ
               (comp_hax_atU m LB sp tp (GSP.gzfp (Lof d LBL) p g) g ext AV0 GPA EX0) EX0
               (SCP.sys_cells_wf _ _ _ _ SC) ERG). }
     
    pose (P0 := fun ms : machine_state =>
                  ms = MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz 0) y11 y12 y13
                              y14 y15 y16 y17 (wz flush) y19 y20 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
                         F (wz CU.CP_124) fc None m1 (seg_rom psegsUS)).
    apply (implM_evt psegsUS _ _ _ P0).
    { apply (CU.cp_fin0 _ p m1 F fc); [clear - PA; lia| clear - PB HAH; lia| exact C108'|].
      apply evt_done. reflexivity. }
    intros ms' ->.
     
    exact (comp_tailU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             y1 y5 y6 y7 (wz 0) y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
             F fc fc m m1 j st d d LB LBL LBL p g g flush ext lo B
             FLR WH PRE RP1 (comp_ibk_below st m m1 _ LB LBL p g HR REP HIN KP)
             (fun x e H => or_introl H) (fun x e k H1 H2 H3 => BMAP_IN _ _ _ _ H3)
             eq_refl eq_refl eq_refl DKE FR1 ST1 (comp_whandle_c_keep st m m1 d LB LBL p g HR WH WM1 KP)
             ltac:(first [apply Permutation_refl| reflexivity]) eq_refl
             (fun b s E => ex_intro _ s E) (fun q0 E => ex_intro _ q0 E)
             SZ DR0 FN0 GPA EX0 EG0 RRG).
  Qed.
End GzCompDeflU.
