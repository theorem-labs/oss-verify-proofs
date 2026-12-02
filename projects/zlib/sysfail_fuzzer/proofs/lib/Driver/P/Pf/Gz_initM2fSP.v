(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Exec ITree Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Prog Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzWrite_m GzRunFacts GzWriteRunPf GzMallocCalleeS GzSizeInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS GzOpenS ZliftSKitP GzWriteDS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzErrorRun GzPathS GzRunS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP GzWalkKitFrameP GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallConcP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRpresFreshP GzReadFrameP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflInitCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import Gz_initWalkSP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzMallocCalleeP GzFreeCalleeP GzErrLocP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import Gz_initKit2SP.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Notation wz z := (Z_to_bv 64 z).

Section GzInitM2fP.
  Context {rc : runConstT}.
  Variable str_out : Z -> Z -> Prop.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr psegsS (Z_to_bv 64 x) = true) -> str_out a n.
   
  Hypothesis GZE : @GzErrLocP.loc_error_stmtD rc CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_bmap
                     CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient
                     GzRepsC.gz_defrepC GzRepsC.gz_infrepC str_out GzWriteDS.GZERROR_DEPTH_P.
   
  Hypothesis DINIT : @GzDeflInitCalleeS.dinit_gz_spec_zS_stmt rc psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres
                       CC.gzc_lbl_rel CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0
                       CC.gzc_bmap GzRepsC.gz_defrepC AddrPS.f_deflateInit2_ ZdStmtDP.P_ZLIB_VERSION_STR
                       ZdStmtDP.ZD_STACK_P.


  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
  Variable fc :
    bv 32.
  Variable m :
    mem.
  Variable st :
    PState.
  Variable d :
    DS.
  Variables (LB LBL : list block).
  Variable p :
    Z.
  Variable g :
    gzst.
  Variables (lo B : Z).
  Variables (m1 m2 : mem).
  Variable d1 :
    DS.
  Variable s1' :
    PState.
  Variables (u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 : word).
  Variable F1 :
    bvmap 5 word.
  Variable fc1 :
    bv 32.
  Variable aa :
    Z.
  Variable bi :
    Prog.blk.
  Variable fi :
    Z → Z.
  Variable HMD :
    gz_mode g = GZ_WRITE.
  Variable Hrep :
    gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m
        (LibBlkMap.bmap (d_blocks d) LBL) p g.
  Variable HHV :
    gz_have g = 0.
  Variable WW :
    GzWriteRun.gz_wokw g.
  Variable HNX :
    gz_size g ≠ 0
      → ∃ (b : N) (s : list Z) (k : block),
          gz_in g = Some (b, s)
          ∧ LibBlkMap.bmap (d_blocks d) LBL b = Some k
            ∧ rw_cells psegsS m (p + 136)
                [c8 (gz_ptr_val (blk_addr k) (gz_next_in g))].
  Variable HHEAP :
    gz_in_heap (LibBlkMap.bmap (d_blocks d) LBL) g LBL.
  Variable HSZ :
    gz_size g = 0.
  Variable DZ :
    gz_direct g = 0.
  Variable PRE :
    GC.gz_call_pre psegsS AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP LibBlkMap.lbl_rel
        SchedRepS.sched_repS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP
        ArmStmtS.prelro_cells0 GzWriteDS.GZINIT_DEPTH_P
        GzWriteDS.GZINIT_TICKS_D m st d LB LBL ra sp tp fc lo B.
  Variable MU1 :
    munch [((bv_unsigned sp) + -16, (bv_unsigned sp))] m m1.
  Variable WM1 :
    wmono psegsS m m1.
  Variable MI1 :
    mem_inv psegsS m1.
  Variable ST1 :
    stk psegsS m1 lo ((bv_unsigned sp) + -16).
  Variable FR1 :
    rw_cells psegsS m1 ((bv_unsigned sp) + -16) [C8 s0; C8 ra].
  Variable k :
    block.
  Variable CP :
    GC.gz_call_post psegsS AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP PSpPres.rpres
        LibBlkMap.lbl_rel SchedRepS.sched_repS SchedRepS.sched_fpS
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok (wz ((bv_unsigned sp) + -16)) tp LB LBL 
        (λ _ : Z, False) lo m1 s1' d1 m2 (k :: LBL) fc1 B.
  Variable EB :
    bi = Z.to_N (d_alloc_n d).
  Variable junk :
    list byte.
  Variable EKA :
    blk_addr k = aa.
  Variable EKS :
    blk_size k = 2 * (gz_want g).
  Variable ED1 :
    d1 =
      sd_alloc_n
        (sd_t (sd_blocks d ((bi, (blk_id k, 2 * (gz_want g))) :: d_blocks d))
           (GzMallocCalleeS.malloc_t d (DslZlibS.zt_errno (d_t d))))
        (DslBytes.m32 (d_alloc_n d + 1)).
  Variable CB2 :
    rw_cells psegsS m2 aa [CB (Z.to_nat (2 * (gz_want g))) junk].
  Variable HR :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP st (LB ++ LBL) m.
  Variable HL :
    LibBlkMap.lbl_rel (d_blocks d) LBL.
  Variable HND :
    List.NoDup (map fst (d_blocks d)).
  Variable HAUX :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok m B.
  Variable HSPB :
    (bv_unsigned sp) <= B.
  Variable HSYS :
    TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent m (DslZlibS.zt_sys (d_t d)).
  Variable HSTK :
    stk psegsS m lo (bv_unsigned sp).
  Variable HLOD :
    lo <= (bv_unsigned sp) - GzWriteDS.GZINIT_DEPTH_P.
  Variable HMI :
    mem_inv psegsS m.
  Variable HSAP :
    TrampSysStmt.SYS_END AddrPS.d_fabsent <= (bv_unsigned sp) - GzWriteDS.GZINIT_DEPTH_P
      ∨ (bv_unsigned sp) <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent.
  Variable HTPS :
    164 <= bv_unsigned tp.
  Variable HERRP :
    TrampSysStmt.errno_pre psegsS AddrPS.d_fabsent GzWriteDS.GZINIT_DEPTH_P m sp tp
        (wz (DslZlibS.zt_errno (d_t d))).
  Variable HSCH :
    SchedRepS.sched_repS m d.
  Variable HATL :
    ATOP <= lo.
  Variable HBRK :
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried.
  Variable HTP :
    tp = wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP.
  Variable HSP16 :
    (bv_unsigned sp) mod 16 = 0.
  Variable HRA :
    bv_unsigned ra mod 2 = 0.
  Variable HFRM :
    frm0 fc.
  Variable HB47 :
    B <= 2 ^ 47.
  Variable HPRL :
    ArmStmtS.prelro_cells0 m.
  Variable HLOC :
    GC.gz_locale_ok psegsS m tp.
  Variable HS32 :
    0 <= d_sched32 d < 2 ^ 32.
  Variable HAN0 :
    0 <= d_alloc_n d.
  Variable HANT :
    d_alloc_n d + GzWriteDS.GZINIT_TICKS_D < 2 ^ 31.
  Variable HCFG :
    Forall (λ b : Z, 0 <= b < 256) (d_cfg d).
  Variable HIDS :
    GC.gz_ids_ok (d_blocks d) (d_alloc_n d).
  Variable WK :
    GzWrite_m.gz_wok g.
  Variable WX :
    GzWriteRun.gz_wokx g.
  Variable XA :
    gz_err g = ZIface.Z_MEM_ERROR → gz_msg g = GzNoMsg.
  Variable XB :
    ∀ (z : ZIface.zstrm) (ds : DeflateState.deflate_state),
        gz_strm g = GzDef z ds
        → Deflate.deflateStateCheck ds = false ∧ GzDinvDef.gz_dinv z ds.
  Variable XC :
    GzPathS.gz_path_ok g.
  Variable WMD :
    gz_mode g = GZ_WRITE.
  Variable W2 :
    8 <= (gz_want g).
  Variable W8 :
    2 * (gz_want g) <= 8388640.
  Variable WDR :
    gz_direct g = 0 ∨ gz_direct g = 1.
  Variable WSK :
    0 <= gz_skip g.
  Variable WAG :
    gz_again g = 0 ∨ gz_again g = 1.
  Variable WRS :
    gz_reset g = 0 ∨ gz_reset g = 1.
  Variable WFN :
    gz_finish g = 0 ∨ gz_finish g = 1.
  Variable WZ0 :
    gz_size g = 0
      → gz_in g = None
        ∧ gz_out g = None ∧ gz_strm g = GzNoStrm ∧ gz_avail_in g = 0.
  Variable WZN :
    gz_size g ≠ 0
      → gz_size g = (gz_want g)
        ∧ (∃ (b : N) (bs : list Z),
             gz_in g = Some (b, bs)
             ∧ GzWrite_m.zlen bs = 2 * (gz_want g) ∧ GzWrite_m.byte_list bs)
          ∧ (gz_avail_in g = 0
             ∧ (gz_next_in g = GpAt 0
                ∨ ∃ q : Z, gz_next_in g = GpBuf q ∧ 0 <= q <= 2 * (gz_want g))
             ∨ ∃ q : Z,
                 gz_next_in g = GpBuf q
                 ∧ 0 <= q ∧ 0 < gz_avail_in g ∧ q + gz_avail_in g <= gz_size g)
            ∧ (gz_direct g = 1 → gz_out g = None ∧ gz_strm g = GzNoStrm)
              ∧ (gz_direct g = 0
                 → ∃ (b : N) (os : list Z) (z : ZIface.zstrm) 
                     (ds : DeflateState.deflate_state) 
                     (q : Z),
                     gz_out g = Some (b, os)
                     ∧ GzWrite_m.zlen os = (gz_want g)
                       ∧ GzWrite_m.byte_list os
                         ∧ gz_strm g = GzDef z ds
                           ∧ DeflateState.ds_gzhead ds = 0
                             ∧ DeflateState.ds_w_size ds = 32768
                               ∧ DeflateState.ds_lit_bufsize ds = 16384
                                 ∧ DeflateHdrpDef.HDRP GzHeader.gz_header_zero
                                     ds
                                   ∧ gz_next_out g = GpBuf q
                                     ∧ 0 <= gz_next g
                                       ∧ gz_next g <= q
                                         ∧ q <= gz_size g
                                           ∧ gz_avail_out g = gz_size g - q).
  Variable SPR :
    0 <= (bv_unsigned sp) < 2 ^ Z.of_N 64.
  Variable PB :
    0 < p ∧ p + 248 <= ATOP.
  Variables (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z).
  Variables (pad1 pad2 zr1 zr2 : list byte).
  Variable HS :
    blk_is (LibBlkMap.bmap (d_blocks d) LBL) (gz_self g) p 248.
  Variable Hc :
    rw_cells psegsS m p
        (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
           zr2).
  Variable L1 :
    length pad1 = 4%nat.
  Variable L2 :
    length pad2 = 4%nat.
  Variable L3 :
    length zr1 = 12%nat.
  Variable L4 :
    length zr2 = 76%nat.
  Variable HRG :
    gz_ranges g.
  Variable Hrest :
    gzrest psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m
        (LibBlkMap.bmap (d_blocks d) LBL) p g pa ma ia oa.
  Variable HBF :
    gz_bufs g = false → gz_in g = None ∧ gz_out g = None.
  Variable HMD2 :
    gz_mode g = GZ_READ ∨ gz_mode g = GZ_WRITE.
  Variable HAP :
    gz_apart (LibBlkMap.bmap (d_blocks d) LBL) g p.
  Variable SWd :
    SysState.sys_wf (DslZlibS.zt_sys (d_t d)).
  Variable W1 :
    0 <= (gz_want g).
  Variable W0 :
    0 <= 2 * (gz_want g).
  Variable DI16 :
    16 <= GzWriteDS.GZINIT_DEPTH_P.
  Variable DIM :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RMALLOC_STACK + 16 <= GzWriteDS.GZINIT_DEPTH_P.
  Variable CP0 :
    GC.gz_call_post psegsS AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP PSpPres.rpres
        LibBlkMap.lbl_rel SchedRepS.sched_repS SchedRepS.sched_fpS
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok sp tp LB LBL (λ _ : Z, False) lo m st d m1 LBL fc
        B.
  Variable NXF :
    ∀ a : Z,
        (bv_unsigned sp) + -16 <= a < (bv_unsigned sp) → ¬ GC.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS tp a.
  Variable USP16 :
    bv_unsigned (wz ((bv_unsigned sp) + -16)) = (bv_unsigned sp) + -16.
  Variable FR2 :
    rw_cells psegsS m2 ((bv_unsigned sp) + -16) [C8 s0; C8 ra].
  Variable S2 :
    stk psegsS m2 ((bv_unsigned sp) + -16) (bv_unsigned sp).
  Variable RH1 :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP st (LB ++ LBL) m1.
  Variable K01 :
    ∀ (A : Z) (cs : list cell),
        (∀ a : Z,
           A <= a < A + Z.of_nat (cells_size cs) → GC.gz_in_blks (LB ++ LBL) a)
        → rw_cells psegsS m A cs → rw_cells psegsS m1 A cs.
  Variable K12 :
    ∀ (A : Z) (cs : list cell),
        (∀ a : Z,
           A <= a < A + Z.of_nat (cells_size cs) → GC.gz_in_blks (LB ++ LBL) a)
        → rw_cells psegsS m1 A cs → rw_cells psegsS m2 A cs.
  Variable IBS :
    ∀ x : Z, p <= x < p + 248 → GC.gz_in_blks (LB ++ LBL) x.
  Variable SZC :
    Z.of_nat
        (cells_size
           (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
              zr2)) =
      248.
  Variable HB0 :
    gz_bufs g = false.
  Variable Hc2 :
    rw_cells psegsS m2 p
        (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
           zr2).
  Variable IN0 :
    gz_in g = None.
  Variable OUT0 :
    gz_out g = None.
  Variable STR0 :
    gz_strm g = GzNoStrm.
  Variable AV0 :
    gz_avail_in g = 0.
  Variable Hrest2 :
    gzrest psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m2
        (LibBlkMap.bmap (d_blocks d) LBL) p g pa ma ia oa.
  Variable EA1 :
    d_alloc_n d1 = d_alloc_n d + 1.
  Variable CP1 :
    GC.gz_call_post psegsS AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP PSpPres.rpres
        LibBlkMap.lbl_rel SchedRepS.sched_repS SchedRepS.sched_fpS
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok sp tp LB LBL (λ _ : Z, False ∨ False) lo m s1' d1
        m2 (k :: LBL) fc1 B.
  Variable IBSk :
    ∀ x : Z, p <= x < p + 248 → GC.gz_in_blks (LB ++ k :: LBL) x.
  Variable MI2 :
    mem_inv psegsS m2.
  Variable ST2x :
    stk psegsS m2 lo ((bv_unsigned sp) + -16).
  Variable RHk :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP s1' (LB ++ k :: LBL) m2.
  Variable ST2s :
    stk psegsS m2 lo (bv_unsigned sp).
  Variable SC2 :
    TrampSysStmt.sys_cells psegsS AddrPS.d_fabsent m2 (DslZlibS.zt_sys (d_t d1)).
  Variable EC2 :
    rw_cells psegsS m2 (bv_unsigned tp + -164)
        [C4 (wz (DslZlibS.zt_errno (d_t d1)))].
  Variable RHV :
    0 <= gz_have g < 2 ^ 32.
  Variable RPO :
    - 2 ^ 63 <= gz_pos g < 2 ^ 63.
  Variable RMD :
    - 2 ^ 31 <= gz_mode g < 2 ^ 31.
  Variable RFD :
    - 2 ^ 31 <= gz_fd g < 2 ^ 31.
  Variable RSZ :
    0 <= gz_size g < 2 ^ 32.
  Variable RWT :
    0 <= gz_want g < 2 ^ 32.
  Variable RDI :
    - 2 ^ 31 <= gz_direct g < 2 ^ 31.
  Variable CIN :
    rw_cells psegsS m2 (p + 48) [c8 ia].
  Variable CDR :
    rw_cells psegsS m2 (p + 64) [c4 (gz_direct g)].
  Variable CWN :
    rw_cells psegsS m2 (p + 44) [c4 (gz_want g)].
  Variable KA0 :
    0 < aa.
  Variable KA1 :
    aa + blk_size k <= ATOP.
  Variable RP28 :
    ret_pc (wz GI_20) = wz GI_20.
  Variable SWd1 :
    SysState.sys_wf (DslZlibS.zt_sys (d_t d1)).
  Variable d2 :
    DS.
  Variable s2' :
    PState.
  Variable ms2 :
    machine_state.
  Variable m3 :
    mem.
  Variable MU3 :
    munch [(p + 48, p + 56)] m2 m3.
  Variable WM3 :
    wmono psegsS m2 m3.
  Variable MI3 :
    mem_inv psegsS m3.
  Variable C3in :
    rw_cells psegsS m3 (p + 48) [C8 (wz aa)].
  Variable CP3 :
    GC.gz_call_post psegsS AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP PSpPres.rpres
        LibBlkMap.lbl_rel SchedRepS.sched_repS SchedRepS.sched_fpS
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok sp tp LB LBL
        (λ a : Z, (False ∨ False) ∨ p + 48 <= a < p + 56) lo m s1' d1 m3
        (k :: LBL) fc1 B.
  Variables (v0 v1 v2 va1 va2 va3 va4 va5 va6 va7 v3 v4 v5 v6 : word).
  Variable F2 :
    bvmap 5 word.
  Variable fc2 :
    bv 32.
  Variable m4 :
    mem.
  Variable EM2 :
    ms2 =
      MS
        (mkR (wz GI_80) (wz ((bv_unsigned sp) + -16)) gp tp v0 v1 v2 
           (wz p) s1 (wz 0) va1 va2 va3 va4 va5 va6 va7 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 v3 v4 v5 v6)
        F2 (ret_pc (wz GI_80)) fc2 None m4 (seg_rom psegsS).
  Variable CPm :
    GC.gz_call_post psegsS AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP PSpPres.rpres
        LibBlkMap.lbl_rel SchedRepS.sched_repS SchedRepS.sched_fpS
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok (wz ((bv_unsigned sp) + -16)) tp LB (k :: LBL) 
        (λ _ : Z, False) lo m3 s2' d2 m4 (k :: LBL) fc2 B.
  Variable ED2 :
    d2 =
      sd_alloc_n (sd_t d1 (GzMallocCalleeS.malloc_t d1 DslZlibS.ENOMEM))
        (DslBytes.m32 (d_alloc_n d1 + 1)).

  Lemma gzi_m2f :
  implM psegsS
    (GLS.ZH.zliftS raw_malloc raw_free ZHooksD.G0
       (λ hk : GLS.ZH.gzhooks GLS.ZH.zgS,
          ZIface.sbind (ZHooksS.gh_free hk bi)
            (λ _ : (),
               ZIface.sbind
                 (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR
                    (Some GzWrite_m.MSG_OOM))
                 (λ g1 : gzst, ZIface.sret (-1, g1))))
       d2)
    s2'
    (GW.gz_w_post psegsS AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP PSpPres.rpres
       LibBlkMap.lbl_rel LibBlkMap.bmap SchedRepS.sched_repS
       SchedRepS.sched_fpS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok
       (GW.gz_whandle psegsS LibBlkMap.bmap GzRepsC.gz_defrepC
          GzRepsC.gz_infrepC)
       ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
    ms2.
  Proof using DINIT GZE GZ_STR_OUT_RO rc str_out ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B m1 m2 d1 s1' u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F1 fc1 aa bi fi HMD Hrep HHV WW HNX HHEAP HSZ DZ PRE MU1 WM1 MI1 ST1 FR1 k CP EB junk EKA EKS ED1 CB2 HR HL HND HAUX HSPB HSYS HSTK HLOD HMI HSAP HTPS HERRP HSCH HATL HBRK HTP HSP16 HRA HFRM HB47 HPRL HLOC HS32 HAN0 HANT HCFG HIDS WK WX XA XB XC WMD W2 W8 WDR WSK WAG WRS WFN WZ0 WZN SPR PB pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HS Hc L1 L2 L3 L4 HRG Hrest HBF HMD2 HAP SWd W1 W0 DI16 DIM CP0 NXF USP16 FR2 S2 RH1 K01 K12 IBS SZC HB0 Hc2 IN0 OUT0 STR0 AV0 Hrest2 EA1 CP1 IBSk MI2 ST2x RHk ST2s SC2 EC2 RHV RPO RMD RFD RSZ RWT RDI CIN CDR CWN KA0 KA1 RP28 SWd1 d2 s2' ms2 m3 MU3 WM3 MI3 C3in CP3 v0 v1 v2 va1 va2 va3 va4 va5 va6 va7 v3 v4 v5 v6 F2 fc2 m4 EM2 CPm ED2.
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
    set (SP := bv_unsigned sp) in *. set (W := gz_want g) in *.
           assert (EB2 : DState.d_blocks d2 = DState.d_blocks d1) by (rewrite ED2; reflexivity).
           assert (EA2 : DState.d_alloc_n d2 = DState.d_alloc_n d1 + 1).
           { rewrite ED2. cbn [DState.d_alloc_n DState.sd_alloc_n DState.sd_t].
             rewrite GzMallocCalleeP.m32_smallP; [reflexivity|]. rewrite EA1.
             unfold GzWriteDS.GZINIT_TICKS_D in HANT. lia. }
            
           assert (FR3 : rw_cells psegsS m3 (SP + -16) [C8 s0; C8 ra]).
           { apply (rw_cells_agree psegsS m2 m3 _ _ FR2 WM3). intros a Ha.
             replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
             apply MU3. cbn [outside]. rewrite Mem.wa_unsigned by lia_c. split; [lia_c| exact I]. }
           assert (FR4 : rw_cells psegsS m4 (SP + -16) [C8 s0; C8 ra]).
           { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := CC.gzc_rclient_above)
               (GZ_RPRES_CLIENT := CC.gzc_rpres_client); [exact CPm| exact USP16| | exact FR3].
             intros a Ha. replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
             split; [intros []|]. apply NXF. lia. }
           pose proof (stk_of_rw_cells psegsS m4 (SP + -16) _ FR4) as S4.
           replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in S4 by reflexivity.
           replace (SP + -16 + 16) with SP in S4 by lia_c.
           pose proof (GK.gzk_cells_nth psegsS m2 p _ 10%nat Hc2 ltac:(cbn [gz_cells length]; lia)) as COUT.
           cbn [gz_cells firstn nth cells_size csize c4 c8 Nat.add] in COUT. change (Z.of_nat 56) with 56 in COUT.
           assert (COUT3 : rw_cells psegsS m3 (p + 56) [C8 (wz oa)]).
           { apply (rw_cells_agree psegsS m2 m3 _ _ COUT WM3). intros a Ha.
             cbn [cells_size csize c8 Nat.add] in Ha. change (Z.of_nat 8) with 8 in Ha.
             apply MU3. cbn [outside].
             rewrite Mem.wa_unsigned by (clear - Ha PB AH; lia).
             split; [clear - Ha; lia| exact I]. }
           assert (K34 : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GC.gz_in_blks (LB ++ LBL) a) ->
                           rw_cells psegsS m3 A cs -> rw_cells psegsS m4 A cs).
           { intros A cs HI C.
             eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsys)
               (GZ_RPRES_BLK := CC.gzc_rpres_blk); [exact CPm| | exact HTP| | exact C].
             - pose proof CP3 as ((_ & _ & _ & RH3 & _) & _). exact RH3.
             - intros a Ha. destruct (HI a Ha) as (k' & Hk' & Hr). split; [| intros []].
               exists k'. split; [| exact Hr]. apply in_app_or in Hk'.
               destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; right; exact H]. }
           assert (COUT4 : rw_cells psegsS m4 (p + 56) [C8 (wz oa)])
             by (apply K34; [intros a Ha; apply IBS; cbn [cells_size csize Nat.add] in Ha;
                             change (Z.of_nat 8) with 8 in Ha; lia| exact COUT3]).
           assert (CIN4 : rw_cells psegsS m4 (p + 48) [C8 (wz aa)])
             by (apply K34; [intros a Ha; apply IBS; cbn [cells_size csize Nat.add] in Ha;
                             change (Z.of_nat 8) with 8 in Ha; lia| exact C3in]).
            
           assert (CP4 : GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                           CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL
                           (fun a => ((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False) lo m s2' d2 m4 (k :: LBL)
                           fc2 B).
           { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := CC.gzc_prelro_rpres)
               (GZ_RAUXV_FRAME := CC.gzc_rauxv_frame) (GZ_RHEAP_BELOW := CC.gzc_rheap_below)
               (GZ_RHEAP_FRAME := CC.gzc_rheap_frame) (GZ_RPRES_CLIENT := CC.gzc_rpres_client)
               (GZ_RPRES_LIST := CC.gzc_rpres_list) (GZ_RPRES_STK := CC.gzc_rpres_stk)
               (GZ_RPRES_TRANS := CC.gzc_rpres_trans) (GZ_RPRES_WEAKEN := CC.gzc_rpres_weaken)
               (GZ_SCHED_BELOW := CC.gzc_sched_below) (GZ_SCHED_FRAME := CC.gzc_sched_frame)
               (GZ_TLS_CLIENT := CC.gzc_tls_client) (k := 16) (D := GzWriteDS.GZINIT_DEPTH_P)
               (TICKS := GzWriteDS.GZINIT_TICKS_D).
             - lia.
             - exact PRE.
             - exact CP3.
             - intros a [[[]|[]]|Hw]. apply IBS. lia.
             - intros i Hi [[[]|[]]|Hw].
               apply (gzi_rheap_tls st (LB ++ LBL) m (bv_unsigned tp - 48 + i) HR (IBS (bv_unsigned tp - 48 + i) ltac:(lia_c))).
               rewrite HTP. lia.
             - rewrite ED1. reflexivity.
             - rewrite ED1. reflexivity.
             - rewrite EA1. lia.
             - rewrite EA1. unfold GzWriteDS.GZINIT_TICKS_D in HANT. lia.
             - replace (SP - 16) with (SP + -16) by lia_c. exact CPm.
             - replace (SP - 16) with (SP + -16) by lia_c. exact S4. }
           assert (SWd2 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d2))) by (rewrite ED2; exact SWd1).
           pose proof CPm as ((MI4 & _) & _).
           assert (RP90 : ret_pc (wz GI_80) = wz GI_80).
           { apply ret_pc_even; unfold GI_80; [split|]; vm_compute; first [discriminate | reflexivity]. }
            
           pose (Pf := fun ms' : machine_state => exists m5 : mem,
             Frame.munch [(p + 56, p + 64)] m4 m5 /\ Frame.wmono psegsS m4 m5 /\ mem_inv psegsS m5
             /\ rw_cells psegsS m5 (p + 56) [C8 (wz 0)] /\ rw_cells psegsS m5 (p + 48) [C8 (wz aa)]
             /\ ms' = MS (mkR (wz GI_e4) (wz (SP + -16)) gp tp v0 v1 v2 (wz p) s1 (wz aa) va1 va2 va3 va4 va5 va6 va7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6)
                        F2 (wz AddrPS.f_free) fc2 None m5 (seg_rom psegsS)).
           subst ms2. rewrite RP90.
           apply (implM_evt psegsS _ s2' _ Pf).
           { apply (gi_m2fail _ p aa (wz oa) m4 F2 fc2 (wz GI_80) (wz (SP + -16)) gp tp v0 v1 v2 s1
                      va1 va2 va3 va4 va5 va6 va7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6
                      ltac:(lia_c) ltac:(lia_c) ltac:(lia_c) MI4 COUT4 CIN4).
             intros m5 MU5 WM5 MI5 C5o C5i. apply evt_done. exists m5.
             split; [exact MU5|]. split; [exact WM5|]. split; [exact MI5|]. split; [exact C5o|].
             split; [exact C5i| reflexivity]. }
           intros ms' (m5 & MU5 & WM5 & MI5 & C5o & C5i & ->).
           assert (BMK : CC.gzc_bmap (DState.d_blocks d2) (k :: LBL) bi = Some k).
           { rewrite EB2, ED1. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks]. apply gzi_bmap_new. }
            
           pose proof CP4 as ((_ & ST4s & _ & _ & _ & _ & SC4 & EC4 & _) & _).
           pose proof CPm as ((_ & ST4c & _) & _). rewrite unsigned_lit in ST4c by lia_c.
           pose proof (DrvAgree.magree_of_munch psegsS [(p + 56, p + 64)] m4 m5 MU5 WM5) as AGW5.
           assert (ST5s : stk psegsS m5 lo SP).
           { apply (Frame.stk_transport_disjoint psegsS [(p + 56, p + 64)] m4 m5 lo SP ST4s MU5 WM5).
             cbn [disjoint_from fst snd]. split; [right; lia_c| exact I]. }
           assert (ST5c : stk psegsS m5 lo (SP + -16)).
           { apply (Frame.stk_transport_disjoint psegsS [(p + 56, p + 64)] m4 m5 lo (SP + -16) ST4c MU5 WM5).
             cbn [disjoint_from fst snd]. split; [right; lia_c| exact I]. }
           assert (CP5 : GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                           CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL
                           (fun a => (((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False) \/ (p + 56 <= a < p + 64))
                           lo m s2' d2 m5 (k :: LBL) fc2 B).
           { eapply GK.gzk_store_cpost with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsys)
               (GZ_RAUXV_TSYS := CC.gzc_rauxv_tsys) (GZ_RHEAP_BELOW := CC.gzc_rheap_below)
               (GZ_RHEAP_TSYS := CC.gzc_rheap_tsys) (GZ_RPRES_TRANS := CC.gzc_rpres_trans)
               (GZ_RPRES_X := CC.gzc_rpres_x) (GZ_SCHED_APART_TSYS := CC.gzc_sched_apart_tsys)
               (GZ_SCHED_BELOW := CC.gzc_sched_below) (GZ_SCHED_DSTATE := CC.gzc_sched_dstate)
               (GZ_SCHED_FRAME := CC.gzc_sched_frame) (GZ_TSYS_BELOW := CC.gzc_tsys_below) (d2 := d2).
             - eapply GK.gzk_cpost_weaken with (GZ_RPRES_WEAKEN := CC.gzc_rpres_weaken); [exact CP4|].
               intros a Ha. left. exact Ha.
             - exact HTP.
             - exact HATL.
             - clear - HLOD DI16. lia.
             - exact HSPB.
             - intros k2 Hk2. destruct (CC.gzc_rheap_below st (LB ++ LBL) m k2 HR Hk2) as (_ & _ & KB). exact KB.
             - exact WM5.
             - exact MI5.
             - exact ST5s.
             - intros x Hs HX Ht. apply MU5. cbn [outside]. split; [| exact I]. intros Hw. apply HX.
               split; [right; exact Hw| apply IBSk; lia].
             - eapply SysCellsP.sys_cells_magree; [exact AGW5| | exact SC4].
               intros a Ha. cbn [outside]. split; [| exact I]. intros Hw.
               apply (CC.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (IBS a ltac:(lia))). left. exact Ha.
             - apply (DrvAgree.rw_cells_magree psegsS _ m4 m5 _ _ AGW5 EC4). intros a Ha.
               cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha.
               cbn [outside]. split; [| exact I]. intros Hw.
               apply (CC.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (IBS a ltac:(lia))).
               rewrite <- HTP. right. left. exact Ha.
             - reflexivity.
             - reflexivity.
             - reflexivity.
             - reflexivity. }
            
           assert (KNOT : forall a, GC.gz_in_blks (LB ++ LBL) a -> ~ (blk_addr k <= a < blk_addr k + blk_size k)).
           { intros a (k' & Hk' & Hr) Hk.
             pose proof (GzBmapLawsInstP.rheap_nodup_P _ _ _ RHk) as ND. rewrite map_app in ND. cbn [map] in ND.
             apply List.NoDup_remove_2 in ND.
             assert (NE : blk_id k' <> blk_id k).
             { intros E. apply ND. rewrite <- map_app. rewrite <- E. apply in_map. exact Hk'. }
             assert (Ik' : In k' (LB ++ k :: LBL)).
             { apply in_app_or in Hk'. destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; right; exact H]. }
             destruct (CC.gzc_rheap_disj _ _ _ k' k RHk Ik' ltac:(apply in_or_app; right; left; reflexivity) NE) as [D|D];
               clear - D Hr Hk; lia. }
           assert (KNL : ~ In k LBL).
           { intros Ik. pose proof (GzBmapLawsInstP.rheap_nodup_P _ _ _ RHk) as ND. rewrite map_app in ND. cbn [map] in ND.
             apply List.NoDup_remove_2 in ND. apply ND. apply in_or_app. right. apply in_map. exact Ik. }
            
           refine (GLS.gzl_seq raw_malloc raw_free psegsS unit (Z * gzst) ZHooksD.G0
                     (fun hk => ZHooksS.gh_free hk bi)
                     (fun _ hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                                    (fun g1 => ZIface.sret (-1, g1)))
                     d2 0 0 1 1 (gz_blks g ++ [bi]) (fun _ kept => Permutation kept (gz_blks g))
                     (fun _ => gz_blks g) (fun _ => GzWriteRun.wrel g) s2' _ _ _ SWd2 _ _ _ _ _).
           ++ eapply GzWriteRunPf.free_perm_runL; [apply Permutation_sym, Permutation_cons_append | intros k0 Pk; exact Pk].
           ++ intros [] kept3 _. apply GzWriteRunPf.init_fail_tail; [lia | lia | exact WW | apply Permutation_refl].
           ++ intros ri.
              repeat (cbv beta iota zeta;
                      first [ apply GzRunFacts.gz_lfr_bind; [first [apply GzWriteRunPf.lfr_error_h | apply GzWriteRunPf.lfr_dinit14]
                                                            | intros ?]
                            | GzWriteRunPf.lfr1 ]).
           ++  
              assert (HPRE5 : GC.gz_call_pre psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_lbl_rel CC.gzc_sched_rep
                                CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RFREE_STACK 0
                                m5 s2' d2 LB (k :: LBL) (wz GI_e4) (wz (SP + -16)) tp fc2 lo B).
              { replace (SP + -16) with (SP - 16) by lia_c.
                eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := CC.gzc_prelro_frame) (GZ_PRELRO_RPRES := CC.gzc_prelro_rpres)
                  (GZ_RAUXV_FRAME := CC.gzc_rauxv_frame) (GZ_RHEAP_FRAME := CC.gzc_rheap_frame)
                  (GZ_RHEAP_TLS0 := gzi_rheap_tls) (GZ_RPRES_CLIENT := CC.gzc_rpres_client)
                  (GZ_SCHED_BELOW := CC.gzc_sched_below) (GZ_SCHED_FRAME := CC.gzc_sched_frame)
                  (GZ_TLS_CLIENT := CC.gzc_tls_client) (TLSB0 := gzi_tls_below) (STACK := GzWriteDS.GZINIT_DEPTH_P)
                  (TICKS := GzWriteDS.GZINIT_TICKS_D) (k := 16).
                - lia.
                - reflexivity.
                - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RFREE_STACK; lia.
                - apply Z.leb_le; vm_compute; reflexivity.
                - exact PRE.
                - exact CP5.
                - intros a [[[[[]|[]]|Ha]|[]]|Ha]; apply IBS; lia.
                - rewrite ED2, ED1. reflexivity.
                - rewrite ED2, ED1. reflexivity.
                - rewrite EA2, EA1. lia.
                - rewrite EA2, EA1. unfold GzWriteDS.GZINIT_TICKS_D in *. lia.
                - replace (SP - 16) with (SP + -16) by lia_c. exact ST5c.
                - unfold GI_e4. vm_compute. reflexivity. }
              assert (LKB : ZHooksD.blk_lookup bi (DState.d_blocks d2) <> None).
              { rewrite EB2, ED1. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks ZHooksD.blk_lookup].
                rewrite N.eqb_refl. discriminate. }
              assert (IDL : GzCloseCalleeS.ids_listed CC.gzc_bmap d2 (k :: LBL) [bi]).
              { split; [solve [ apply (proj2 (stdpp.base.NoDup_ListNoDup _)); apply List.NoDup_cons;
                                [intros []| apply List.NoDup_nil]
                              | apply List.NoDup_cons; [intros []| apply List.NoDup_nil] ]|].
                intros b [<-|[]]. split; [exact LKB| exists k; split; [exact BMK| left; reflexivity]]. }
              assert (A0K : bv_unsigned (wz aa) = blk_addr k) by (rewrite unsigned_lit by lia_c; exact (eq_sym EKA)).
              exact (GzFreeCalleeP.free_spec_zSP (wz GI_e4) (wz (SP + -16)) gp tp v0 v1 v2 (wz p) s1 (wz aa)
                       va1 va2 va3 va4 va5 va6 va7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6 F2 fc2 m5 s2' d2 LB (k :: LBL)
                       bi k lo B IDL BMK A0K HPRE5).
           ++  
              intros [] d3 s3' ms3 (w0 & w1 & w2 & wa0 & wa1 & wa2 & wa3 & wa4 & wa5 & wa6 & wa7 & w3 & w4 & w5 & w6 & F3 & fc3
                                    & m6 & LBL3 & EM3 & CPf & FPf & _).
              subst ms3.
              assert (RP118 : ret_pc (wz GI_e4) = wz GI_e4).
              { apply ret_pc_even; unfold GI_e4; [split|]; vm_compute; first [discriminate | reflexivity]. }
              rewrite RP118.
              pose proof CPf as ((MI6 & ST6c & _) & _). rewrite unsigned_lit in ST6c by lia_c.
              assert (FR5 : rw_cells psegsS m5 (SP + -16) [C8 s0; C8 ra]).
              { apply (rw_cells_agree psegsS m4 m5 _ _ FR4 WM5). intros a Ha.
                replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
                apply MU5. cbn [outside]. rewrite Mem.wa_unsigned by lia_c. split; [lia_c| exact I]. }
              assert (FR6 : rw_cells psegsS m6 (SP + -16) [C8 s0; C8 ra]).
              { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := CC.gzc_rclient_above)
                  (GZ_RPRES_CLIENT := CC.gzc_rpres_client); [exact CPf| exact USP16| | exact FR5].
                intros a Ha. replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
                split; [| apply NXF; lia].
                intros (b1 & k1 & [<-|[]] & Lk1 & Hk1).
                rewrite BMK in Lk1. injection Lk1 as <-. rewrite EKA, EKS in Hk1.
                pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k RHk
                              ltac:(apply in_or_app; right; left; reflexivity)) as (_ & _ & _ & KB1 & _).
                rewrite EKA, EKS in KB1. clear - KB1 Hk1 Ha HATL HLOD DI16. lia. }
              pose proof (stk_of_rw_cells psegsS m6 (SP + -16) _ FR6) as S6.
              replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in S6 by reflexivity.
              replace (SP + -16 + 16) with SP in S6 by lia_c.
               
              destruct FPf as (ED3 & LKD3 & LST3 & BM3).
              assert (ES3 : DState.d_sched32 d3 = DState.d_sched32 d2) by (rewrite ED3; reflexivity).
              assert (EC3 : DState.d_cfg d3 = DState.d_cfg d2) by (rewrite ED3; reflexivity).
              assert (EA3 : DState.d_alloc_n d3 = DState.d_alloc_n d2) by (rewrite ED3; reflexivity).
              assert (ET3 : DState.d_t d3 = DState.d_t d2) by (rewrite ED3; reflexivity).
              match type of CPf with GC.gz_call_post _ _ _ _ _ _ _ _ _ _ _ _ ?X _ _ _ _ _ _ _ _ =>
                set (XK := X) in CPf end.
               
              assert (CP6 : GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                              CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL
                              (fun a => ((((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False) \/ (p + 56 <= a < p + 64))
                                        \/ XK a)
                              lo m s3' d3 m6 LBL3 fc3 B).
              { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := CC.gzc_prelro_rpres)
                  (GZ_RAUXV_FRAME := CC.gzc_rauxv_frame) (GZ_RHEAP_BELOW := CC.gzc_rheap_below)
                  (GZ_RHEAP_FRAME := CC.gzc_rheap_frame) (GZ_RPRES_CLIENT := CC.gzc_rpres_client)
                  (GZ_RPRES_LIST := CC.gzc_rpres_list) (GZ_RPRES_STK := CC.gzc_rpres_stk)
                  (GZ_RPRES_TRANS := CC.gzc_rpres_trans) (GZ_RPRES_WEAKEN := CC.gzc_rpres_weaken)
                  (GZ_SCHED_BELOW := CC.gzc_sched_below) (GZ_SCHED_FRAME := CC.gzc_sched_frame)
                  (GZ_TLS_CLIENT := CC.gzc_tls_client) (k := 16) (D := GzWriteDS.GZINIT_DEPTH_P)
                  (TICKS := GzWriteDS.GZINIT_TICKS_D).
                - lia.
                - exact PRE.
                - exact CP5.
                - intros a [[[[[]|[]]|Hw]|[]]|Hw]; apply IBS; lia.
                - intros i Hi [[[[[]|[]]|Hw]|[]]|Hw];
                    (apply (gzi_rheap_tls st (LB ++ LBL) m (bv_unsigned tp - 48 + i) HR
                              (IBS (bv_unsigned tp - 48 + i) ltac:(lia_c))); rewrite HTP; lia).
                - rewrite ED2, ED1. reflexivity.
                - rewrite ED2, ED1. reflexivity.
                - rewrite EA2, EA1. lia.
                - rewrite EA2, EA1. unfold GzWriteDS.GZINIT_TICKS_D in HANT. lia.
                - replace (SP - 16) with (SP + -16) by lia_c. exact CPf.
                - replace (SP - 16) with (SP + -16) by lia_c. exact S6. }
               
              assert (CP6c : GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                               CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL
                               (fun a => (((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False) \/ (p + 56 <= a < p + 64))
                               lo m s3' d3 m6 LBL3 fc3 B).
              { eapply GKF.gzk_cpost_clip with (GZ_RPRES_RESTRICT := GzRpresFreshP.gz_rpres_restrictP); [exact CP6| |].
                - intros a [Ha|HK] HC; [exact Ha| exfalso].
                  subst XK. destruct HK as (b1 & k1 & [<-|[]] & Lk1 & Hk1).
                  rewrite BMK in Lk1. injection Lk1 as <-.
                  apply (GzRpresFreshP.gz_rclient_freshP _ (LB ++ LBL) (LB ++ k :: LBL) m2 SP a RHk).
                  + exists k. split; [apply in_or_app; right; left; reflexivity| exact Hk1].
                  + intros HI. exact (KNOT a HI Hk1).
                  + pose proof (CC.gzc_rheap_below _ _ _ k RHk ltac:(apply in_or_app; right; left; reflexivity))
                      as (_ & _ & KB). clear - KB Hk1 HATL HLOD DI16. lia.
                  + exact HC.
                - intros k0 Hk0. left. apply LST3; [right; exact Hk0|].
                  intros b [<-|[]] E. rewrite BMK in E. injection E as E. subst k0. exact (KNL Hk0). }
              pose proof gzi_depths2 as (DE0 & DE16).
              assert (HPRE6 : GC.gz_call_pre psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_lbl_rel CC.gzc_sched_rep
                                CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 GzWriteDS.GZERROR_DEPTH_P GzOpenS.GZERROR_TICKS
                                m6 s3' d3 LB LBL3 (wz GI_64) (wz (SP + -16)) tp fc3 lo B).
              { replace (SP + -16) with (SP - 16) by lia_c.
                eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := CC.gzc_prelro_frame) (GZ_PRELRO_RPRES := CC.gzc_prelro_rpres)
                  (GZ_RAUXV_FRAME := CC.gzc_rauxv_frame) (GZ_RHEAP_FRAME := CC.gzc_rheap_frame)
                  (GZ_RHEAP_TLS0 := gzi_rheap_tls) (GZ_RPRES_CLIENT := CC.gzc_rpres_client)
                  (GZ_SCHED_BELOW := CC.gzc_sched_below) (GZ_SCHED_FRAME := CC.gzc_sched_frame)
                  (GZ_TLS_CLIENT := CC.gzc_tls_client) (TLSB0 := gzi_tls_below) (STACK := GzWriteDS.GZINIT_DEPTH_P)
                  (TICKS := GzWriteDS.GZINIT_TICKS_D) (k := 16).
                - lia.
                - reflexivity.
                - exact DE0.
                - exact DE16.
                - exact PRE.
                - exact CP6c.
                - intros a [[[[[]|[]]|Ha]|[]]|Ha]; apply IBS; lia.
                - rewrite ES3, ED2, ED1. reflexivity.
                - rewrite EC3, ED2, ED1. reflexivity.
                - rewrite EA3, EA2, EA1. lia.
                - rewrite EA3, EA2, EA1. unfold GzOpenS.GZERROR_TICKS, GzWriteDS.GZINIT_TICKS_D in *. lia.
                - replace (SP - 16) with (SP + -16) by lia_c. exact ST6c.
                - unfold GI_64. vm_compute. reflexivity. }
               
              pose proof CP5 as ((_ & _ & _ & RH5 & _) & _).
              pose proof CPf as ((_ & _ & _ & RH6 & _) & _).
              assert (K56 : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GC.gz_in_blks (LB ++ LBL) a) ->
                              rw_cells psegsS m5 A cs -> rw_cells psegsS m6 A cs).
              { intros A cs HI C.
                eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsys)
                  (GZ_RPRES_BLK := CC.gzc_rpres_blk); [exact CPf| exact RH5| exact HTP| | exact C].
                intros a Ha. split.
                - destruct (HI a Ha) as (k' & Hk' & Hr). exists k'. split; [| exact Hr]. apply in_app_or in Hk'.
                  destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; right; exact H].
                - intros HX. unfold XK in HX. destruct HX as (b1 & k1 & [<-|[]] & Lk1 & Hk1).
                  rewrite BMK in Lk1. injection Lk1 as <-. exact (KNOT a (HI a Ha) Hk1). }
              assert (KK : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) ->
                                           GC.gz_in_blks (LB ++ LBL) a /\ ~ (p + 48 <= a < p + 64)) ->
                             rw_cells psegsS m2 A cs -> rw_cells psegsS m6 A cs).
              { intros A cs HI C.
                assert (BND : forall a, A <= a < A + Z.of_nat (cells_size cs) -> 0 <= a < ATOP).
                { intros a Ha. destruct (HI a Ha) as ((k' & Hk' & Hr) & _).
                  destruct (CC.gzc_rheap_below st (LB ++ LBL) m k' HR Hk') as (B0 & B1 & B2). clear - B0 B1 B2 Hr; lia. }
                assert (C3 : rw_cells psegsS m3 A cs).
                { apply (rw_cells_agree psegsS m2 m3 A cs C WM3). intros a Ha.
                  pose proof (BND a Ha) as Ba. pose proof (proj2 (HI a Ha)) as Na.
                  apply MU3. cbn [outside]. rewrite Mem.wa_unsigned by (clear - Ba AH; lia).
                  split; [clear - Na; lia| exact I]. }
                assert (C4 : rw_cells psegsS m4 A cs) by (apply K34; [intros a Ha; exact (proj1 (HI a Ha))| exact C3]).
                assert (C5 : rw_cells psegsS m5 A cs).
                { apply (rw_cells_agree psegsS m4 m5 A cs C4 WM5). intros a Ha.
                  pose proof (BND a Ha) as Ba. pose proof (proj2 (HI a Ha)) as Na.
                  apply MU5. cbn [outside]. rewrite Mem.wa_unsigned by (clear - Ba AH; lia).
                  split; [clear - Na; lia| exact I]. }
                exact (K56 A cs (fun a Ha => proj1 (HI a Ha)) C5). }
               
              assert (Hc6 : rw_cells psegsS m6 p (gz_cells g pa ma aa 0 nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
              { pose proof Hc2 as Hc2'.
                change (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) with
                  (firstn 9 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
                   ++ c8 ia :: ([] ++ c8 oa :: skipn 11 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)))
                  in Hc2'.
                destruct (GK.gzk_cells_split psegsS m2 p _ _ _ Hc2') as (P1 & _ & P23).
                destruct (GK.gzk_cells_split psegsS m2 _ _ _ _ P23) as (P20 & _ & P3).
                assert (RD0 : gz_rd g = false) by (unfold gz_rd; rewrite WMD; reflexivity).
                assert (NL0 : gz_next_live g = false) by (unfold gz_next_live; rewrite RD0, HB0; reflexivity).
                assert (HD0 : gz_has_def g = false) by (unfold gz_has_def; rewrite STR0; reflexivity).
                assert (EQC : firstn 9 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
                              ++ C8 (wz aa) :: ([] ++ C8 (wz 0) :: skipn 11 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no
                                                                                  ao pad1 pad2 zr1 zr2))
                              = gz_cells g pa ma aa 0 nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
                { unfold gz_cells. rewrite NL0, HD0, AV0. reflexivity. }
                rewrite <- EQC.
                replace (Z.of_nat (cells_size (firstn 9 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
                                                         zr2)))) with 48 in P23, P3 by reflexivity.
                replace (Z.of_nat (csize (c8 ia))) with 8 in P23, P3 by reflexivity.
                replace (Z.of_nat (cells_size (@nil cell))) with 0 in P3 by reflexivity.
                replace (Z.of_nat (csize (c8 oa))) with 8 in P3 by reflexivity.
                apply GK.gzk_cells_join.
                - apply KK; [| exact P1]. intros a Ha.
                  replace (Z.of_nat (cells_size (firstn 9 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                                                           zr1 zr2)))) with 48 in Ha by reflexivity.
                  split; [apply IBS; lia| lia].
                - replace (Z.of_nat (cells_size (firstn 9 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                                                           zr1 zr2)))) with 48 by reflexivity.
                  apply K56; [| exact C5i]. intros a Ha. cbn [cells_size csize Nat.add] in Ha.
                  change (Z.of_nat 8) with 8 in Ha. apply IBS. lia.
                - replace (Z.of_nat (cells_size (firstn 9 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                                                           zr1 zr2)))) with 48 by reflexivity.
                  replace (Z.of_nat (csize (C8 (wz aa)))) with 8 by reflexivity.
                  apply GK.gzk_cells_join.
                  + apply KK; [intros a Ha; exfalso; cbn [cells_size] in Ha; lia| exact P20].
                  + replace (Z.of_nat (cells_size (@nil cell))) with 0 by reflexivity.
                    replace (p + 48 + 8 + 0) with (p + 56) by lia.
                    apply K56; [| exact C5o]. intros a Ha. cbn [cells_size csize Nat.add] in Ha.
                    change (Z.of_nat 8) with 8 in Ha. apply IBS. lia.
                  + replace (Z.of_nat (cells_size (@nil cell))) with 0 by reflexivity.
                    replace (Z.of_nat (csize (C8 (wz 0)))) with 8 by reflexivity.
                    apply KK; [| exact P3]. intros a Ha.
                    replace (Z.of_nat (cells_size (skipn 11 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                                                              zr1 zr2)))) with 184 in Ha by reflexivity.
                    split; [apply IBS; lia| lia]. }
               
              assert (REP6o : gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m6 (CC.gzc_bmap (DState.d_blocks d) LBL)
                                p g).
              { exists pa, ma, aa, 0, nx, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
                split; [exact HS|]. split; [exact Hc6|]. split; [exact L1|]. split; [exact L2|].
                split; [exact L3|]. split; [exact L4|]. split; [exact HRG|].
                split; [| split; [exact HBF| split; [exact HMD2| exact HAP]]].
                apply (gzi_rest_keep m2 m6 LB LBL (DState.d_blocks d) p g pa ma ia oa aa 0);
                  [| exact Hrest2| exact HAP| exact HB0| exact STR0| exact IN0| exact OUT0].
                intros A cs HI C. apply KK; [| exact C]. intros a Ha. destruct (HI a Ha) as (H1 & H2).
                split; [exact H1| lia]. }
              assert (BNE : forall b k0, CC.gzc_bmap (DState.d_blocks d) LBL b = Some k0 -> b <> bi).
              { intros b k0 Hb E. pose proof (gzi_bmap_in _ _ _ _ Hb) as Hin. rewrite E in Hin.
                destruct HIDS as (HF & _). rewrite Forall_forall in HF. apply in_map_iff in Hin.
                destruct Hin as (x & Ex & Ix). specialize (HF x Ix). rewrite Ex, EB in HF.
                rewrite Z2N.id in HF by lia. lia. }
              assert (HLB : forall b k0, CC.gzc_bmap (DState.d_blocks d) LBL b = Some k0 ->
                              CC.gzc_bmap (DState.d_blocks d3) LBL3 b = Some k0).
              { intros b k0 Hb. apply (BM3 b k0).
                - intros [E|[]]. exact (BNE b k0 Hb (eq_sym E)).
                - rewrite EB2, ED1. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks].
                  rewrite gzi_bmap_old by exact (BNE b k0 Hb). exact Hb. }
              pose proof HHEAP as (HNDg & HINg & HINJg).
              assert (HL3 : forall b, In b (gz_blks g) ->
                              CC.gzc_bmap (DState.d_blocks d3) LBL3 b = CC.gzc_bmap (DState.d_blocks d) LBL b).
              { intros b Hb. destruct (HINg b Hb) as (k0 & Hk0 & _). rewrite Hk0. exact (HLB b k0 Hk0). }
              assert (REP6 : gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m6
                               (CC.gzc_bmap (DState.d_blocks d3) LBL3) p g).
              { apply (gzrep_agree psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m6 m6
                         (CC.gzc_bmap (DState.d_blocks d) LBL) _ p g GzReadFrameP.gz_defrepC_heap_frame
                         GzReadFrameP.gz_infrepC_heap_frame REP6o (Frame.wmono_refl _ _) HL3).
                intros a _. reflexivity. }
              assert (HEAP6 : gz_in_heap (CC.gzc_bmap (DState.d_blocks d3) LBL3) g LBL3).
              { split; [exact HNDg|]. split.
                - intros b Hb. destruct (HINg b Hb) as (k0 & Hk0 & Ik0). exists k0.
                  split; [exact (HLB b k0 Hk0)|]. apply LST3; [right; exact Ik0|].
                  intros b' [<-|[]] E. rewrite BMK in E. injection E as E. subst k0. exact (KNL Ik0).
                - intros b1 b2 k1 k2 H1 H2 E1 E2 Eid. rewrite (HL3 b1 H1) in E1. rewrite (HL3 b2 H2) in E2.
                  exact (HINJg b1 b2 k1 k2 H1 H2 E1 E2 Eid). }
               
              assert (UP : bv_unsigned (wz p) = p) by (rewrite unsigned_lit by (clear - PB AH; lia); reflexivity).
              pose proof gzi_msg_img as (IMG0 & IMG1). pose proof gzi_msg_lo47 as LO47.
              assert (UAM : bv_unsigned (wz AddrPS.a_gz_init_1) = AddrPS.a_gz_init_1)
                by (rewrite unsigned_lit by lia; reflexivity).
              pose proof (ro_bytes_b_sound psegsS _ _ gzi_msg_ro) as RO1.
              assert (MSGF : GzOpenS.cstr psegsS str_out m6 (bv_unsigned (wz AddrPS.a_gz_init_1)) GzWrite_m.MSG_OOM
                             /\ 0 < bv_unsigned (wz AddrPS.a_gz_init_1) /\ Z.of_nat (length GzWrite_m.MSG_OOM) <= 40
                             /\ exists slack : list byte,
                                  GzErrLocP.loc_msg_slack m6 (bv_unsigned (wz AddrPS.a_gz_init_1)) GzWrite_m.MSG_OOM slack
                                  /\ GzErrLocP.loc_kept_ro CC.gzc_sched_fp CC.gzc_rclient (LB ++ LBL3) (wz (SP + -16)) tp
                                       (bv_unsigned (wz AddrPS.a_gz_init_1))
                                       (Z.of_nat (length GzWrite_m.MSG_OOM) + 1 + Z.of_nat (length slack))
                                  /\ GzErrLocP.loc_msg_avoids_x (CC.gzc_bmap (DState.d_blocks d3) LBL3) p g
                                       (bv_unsigned (wz AddrPS.a_gz_init_1))
                                       (Z.of_nat (length GzWrite_m.MSG_OOM) + 1 + Z.of_nat (length slack))
                                  /\ bv_unsigned (wz AddrPS.a_gz_init_1) + Z.of_nat (length GzWrite_m.MSG_OOM) + 1
                                     + Z.of_nat (length slack) <= 2 ^ 47).
              { rewrite UAM, gzi_msg_len. split; [| split; [lia| split; [lia|]]].
                - unfold GzOpenS.cstr, GC.cstr_at. split; [| split; [exact gzi_msg_chars|]].
                  + apply (ro_bytes_at psegsS m6 _ _ MI6); [lia| | exact RO1].
                    rewrite DrvAgree.zbytes_length, length_app, Nat2Z.inj_add, gzi_msg_len. cbn [length]. lia.
                  + rewrite gzi_msg_len. apply GZ_STR_OUT_RO; [lia|]. intros x Hx. apply gzi_msg_roaddr. clear - Hx. lia.
                - pose proof gzi_slack_le as SL8. exists gzi_slack. split; [| split; [| split]].
                  + unfold GzErrLocP.loc_msg_slack. rewrite gzi_msg_len. split.
                    * replace (AddrPS.a_gz_init_1 + 13 + 1) with (AddrPS.a_gz_init_1 + 14) by lia.
                      apply (ro_bytes_at psegsS m6 _ _ MI6); [lia| lia| exact (ro_bytes_b_sound psegsS _ _ gzi_slack_ro)].
                    * rewrite <- gzi_slack_len. replace (AddrPS.a_gz_init_1 + 13 + 1) with (AddrPS.a_gz_init_1 + 14) by lia. lia.
                  + intros x Hx. right. apply gzi_msg_roaddr. lia.
                  + intros x Hx HX.
                    pose proof (gzi_errx_fp _ m6 p g x REP6 HX) as HF.
                    destruct (gzi_fp_in_blks LB LBL3 m6 d3 p g x REP6 HEAP6 HF) as (k1 & Hk1 & Hr).
                    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ (LB ++ LBL3) m6 k1 RH6 Hk1)
                      as (_ & _ & _ & _ & HI).
                    clear - HI Hr Hx IMG0 IMG1 SL8. lia.
                  + lia. }
               
              assert (SWd3 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d3))) by (rewrite ET3; exact SWd2).
              assert (REQ : forall s, Some GzWrite_m.MSG_OOM = Some s ->
                              forall b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT
                                          (ZHooksD.ZA b (gz_msg_size g s))).
              { intros s Es b. injection Es as <-. pose proof XC as PC1.
                unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in PC1.
                apply GzWriteRunPf.req_okT_of_bool. unfold gz_msg_size. rewrite gzi_msg_len.
                apply andb_true_intro. split; apply Z.leb_le; clear - PC1; lia. }
              pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) (gz_blks g) XA
                            (Permutation_refl _) REQ) as RL3.
              destruct (RL3 (ZHooksS.gs0 d3) SWd3) as (a3g & gh3 & es3 & E3 & LG3 & SC3x & CF3x & EV3 & TK3 & NT3 & _ & _
                                                        & SW3 & HR3).
              pose proof HPRE6 as ((_ & _ & ND3 & _) & _).
              cbv beta iota.
              refine (GLS.gzl_seq raw_malloc raw_free psegsS gzst (Z * gzst) ZHooksD.G0
                        (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                        (fun g2 _ => ZIface.sret (-1, g2)) d3 1 1 0 0 (gz_blks g)
                        (fun g2 kept => Permutation (gz_blks g2) kept
                                        /\ exists alloc, g2 = gz_error_m g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) alloc)
                        (fun g2 => gz_blks g2) (fun _ _ _ => True) s3'
                        (fun (r : gzst * DS) (s3x : PState) (ms7 : machine_state) =>
                           GzErrLocP.loc_error_postD CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_bmap
                             CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
                             (wz GI_64) (wz (SP + -16)) gp tp (wz p) s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F3 fc3 LB LBL3 lo B p g
                             (CC.gzc_bmap (DState.d_blocks d3) LBL3) m6 d3 r s3x ms7
                           /\ (fst r = a3g /\ DState.d_sched32 (snd r) = DState.d_sched32 d3
                               /\ DState.d_cfg (snd r) = DState.d_cfg d3 /\ DState.d_alloc_n (snd r) = ZHooksS.gs_tick gh3)
                           /\ (forall x e, ZHooksD.blk_lookup x (DState.d_blocks (snd r)) = Some e ->
                                 ZHooksD.blk_lookup x (DState.d_blocks d3) = Some e \/ DState.d_alloc_n d3 <= Z.of_N x))
                        _ _ SWd3 RL3 _ _ _ _).
              ** intros g2 kept _. apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
              ** intros g2. apply GzRunFacts.gz_lfr_ret.
              **  
                 pose (Pc := fun ms' : machine_state =>
                   ms' = MS (mkR (wz GI_64) (wz (SP + -16)) gp tp w0 w1 w2 (wz p) s1 (wz p) (wz (-4))
                                (wz AddrPS.a_gz_init_1) wa3 wa4 wa5 wa6 wa7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6)
                           F3 (wz AddrPS.f_gz_error) fc3 None m6 (seg_rom psegsS)).
                 apply (implM_evt psegsS _ s3' _ Pc).
                 { apply (gi_fr3 _ p m6 F3 fc3 (wz GI_e4) (wz (SP + -16)) gp tp w0 w1 w2 s1 wa0 wa1 wa2 wa3 wa4 wa5 wa6 wa7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6).
                   apply evt_done. reflexivity. }
                 intros ms' ->.
                 assert (EV3' : GzRunS.gz_events_ok (DState.d_alloc_n d3) (gz_blks g) [] (rev (ZHooksS.gs_log gh3))).
                 { rewrite LG3, app_nil_r, rev_involutive. exact EV3. }
                 assert (TB3 : DState.d_alloc_n d3 + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh3))) < 2 ^ 31).
                 { rewrite LG3, app_nil_r, rev_involutive, EA3, EA2, EA1. unfold GzWriteDS.GZINIT_TICKS_D in HANT.
                   clear - HANT NT3. lia. }
                 eapply implM_mono.
                 { exact (GLS.gzl_implM_leaves psegsS gzst
                            (GzOpenS.gz_error_z g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM)) d3 s3' _ _ _
                            (GLS.gzl_implM_leaves psegsS gzst
                               (GzOpenS.gz_error_z g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM)) d3 s3' _ _ _
                               (GZE (wz GI_64) (wz (SP + -16)) gp tp w0 w1 w2 (wz p) s1 (wz p) (wz (-4))
                                    (wz AddrPS.a_gz_init_1) wa3 wa4 wa5 wa6 wa7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 F3
                                    fc3 m6 s3' d3 LB LBL3 p g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) lo B UP
                                    ltac:(vm_compute; reflexivity) ltac:(unfold gz_s32, ZIface.Z_MEM_ERROR; lia)
                                    MSGF XC REP6 HEAP6 HPRE6)
                               (GLS.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0
                                  (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM)) d3 a3g gh3
                                  E3))
                            (GLS.gzl_fresh raw_malloc raw_free gzst ZHooksD.G0
                               (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                               d3 a3g gh3 (gz_blks g) E3 EV3' ltac:(rewrite EA3, EA2, EA1; clear - HAN0; lia) TB3 ND3)). }
                 intros r s' ms'' [[HQ HLV] HFR].
                 split; [exact HQ|]. destruct HLV as (LV1 & LV2 & LV3 & LV4 & _). split; [| exact HFR].
                 split; [exact LV1|]. split; [exact LV2|]. split; [exact LV3| exact LV4].
              **  
                 intros a3x d4 st4 ms4 ((F4 & fc4 & FREG & (POST4 & LKP4)) & (LA4 & LS4x & LC4x & LAL4) & FRS4).
                 cbn [fst snd] in LA4, LS4x, LC4x, LAL4, FRS4, LKP4. subst a3x.
                 unfold GzErrLocP.loc_error_post in POST4.
                 destruct POST4 as (y0 & y1 & y2 & ya0 & ya1 & ya2 & ya3 & ya4 & ya5 & ya6 & ya7 & y3 & y4 & y5 & y6 & m7 & LBL4
                                    & -> & CP7 & BK7 & LK7 & REP7 & HEAP7).
                 apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS _ ZHooksD.G0 (-1, a3g) d4 st4 _ _)).
                 apply implM_ret.
                 assert (RP74 : ret_pc (wz GI_64) = wz GI_64).
                 { apply ret_pc_even; unfold GI_64; [split|]; vm_compute; first [discriminate | reflexivity]. }
                 rewrite RP74.
                 pose proof CP7 as ((MI7 & ST7c & _) & _). rewrite unsigned_lit in ST7c by lia_c.
                 assert (FR7 : rw_cells psegsS m7 (SP + -16) [C8 s0; C8 ra]).
                 { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := CC.gzc_rclient_above)
                     (GZ_RPRES_CLIENT := CC.gzc_rpres_client) (m1 := m6) (m2 := m7) (S := SP + -16) (cs := [C8 s0; C8 ra]);
                     [exact CP7| exact USP16| | exact FR6].
                   intros a Ha. replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
                   split; [| apply NXF; lia].
                   intros HX. pose proof (gzi_errx_fp _ m6 p g a REP6 HX) as HF.
                   pose proof (gzi_fp_below _ LB LBL3 m6 d3 p g a RH6 REP6 HEAP6 HF) as HB. clear - HB Ha HATL HLOD DI16. lia. }
                 apply (gi_err _ SP lo ra s0 m7 F4 fc4 (wz GI_64) gp tp y0 y1 y2 (wz p) s1 ya0 ya1 ya2 ya3 ya4 ya5 ya6 ya7
                          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y3 y4 y5 y6 MI7 ST7c ltac:(lia_c) FR7).
                 intros ST7. apply evt_done.
                 replace (wz SP) with sp by (unfold SP; symmetry; apply Z_to_bv_bv_unsigned).
                 pose proof (stk_of_rw_cells psegsS m7 (SP + -16) _ FR7) as S7.
                 replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in S7 by reflexivity.
                 replace (SP + -16 + 16) with SP in S7 by lia_c.
                  
                 assert (CP8 : GC.gz_call_post psegsS AddrPS.d_fabsent CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel
                                 CC.gzc_sched_rep CC.gzc_sched_fp CC.gzc_rauxv_ok sp tp LB LBL
                                 (fun a => ((((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False) \/ (p + 56 <= a < p + 64))
                                           \/ GzOpenS.gz_error_x (CC.gzc_bmap (DState.d_blocks d3) LBL3) p g a)
                                 lo m st4 d4 m7 LBL4 fc4 B).
                 { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := CC.gzc_prelro_rpres)
                     (GZ_RAUXV_FRAME := CC.gzc_rauxv_frame) (GZ_RHEAP_BELOW := CC.gzc_rheap_below)
                     (GZ_RHEAP_FRAME := CC.gzc_rheap_frame) (GZ_RPRES_CLIENT := CC.gzc_rpres_client)
                     (GZ_RPRES_LIST := CC.gzc_rpres_list) (GZ_RPRES_STK := CC.gzc_rpres_stk)
                     (GZ_RPRES_TRANS := CC.gzc_rpres_trans) (GZ_RPRES_WEAKEN := CC.gzc_rpres_weaken)
                     (GZ_SCHED_BELOW := CC.gzc_sched_below) (GZ_SCHED_FRAME := CC.gzc_sched_frame)
                     (GZ_TLS_CLIENT := CC.gzc_tls_client) (k := 16) (D := GzWriteDS.GZINIT_DEPTH_P)
                     (TICKS := GzWriteDS.GZINIT_TICKS_D).
                   - lia.
                   - exact PRE.
                   - exact CP6c.
                   - intros a [[[[[]|[]]|Hw]|[]]|Hw]; apply IBS; lia.
                   - intros i Hi [[[[[]|[]]|Hw]|[]]|Hw];
                       (apply (gzi_rheap_tls st (LB ++ LBL) m (bv_unsigned tp - 48 + i) HR
                                 (IBS (bv_unsigned tp - 48 + i) ltac:(lia_c))); rewrite HTP; lia).
                   - rewrite ES3, ED2, ED1. reflexivity.
                   - rewrite EC3, ED2, ED1. reflexivity.
                   - rewrite EA3, EA2, EA1. lia.
                   - rewrite EA3, EA2, EA1. unfold GzWriteDS.GZINIT_TICKS_D in HANT. lia.
                   - replace (SP - 16) with (SP + -16) by lia_c. exact CP7.
                   - replace (SP - 16) with (SP + -16) by lia_c. exact S7. }
                  
                 assert (LIN : forall (bl : list (N * (bptr * Z))) x e, ZHooksD.blk_lookup x bl = Some e -> In x (map fst bl)).
                 { induction bl as [|[b' pq] bl IH]; intros x e H; cbn [ZHooksD.blk_lookup] in H; [discriminate H|].
                   revert H. destruct (N.eqb_spec b' x) as [->|_]; intros H; [left; reflexivity| right; exact (IH _ _ H)]. }
                 assert (LKX : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                                 ZHooksD.blk_lookup x (DState.d_blocks d3) = Some e).
                 { intros x e Hx.
                   assert (NE : x <> bi).
                   { intros E. pose proof (LIN _ _ _ Hx) as Hin. rewrite E in Hin.
                     destruct HIDS as (HF & _). rewrite Forall_forall in HF. apply in_map_iff in Hin.
                     destruct Hin as (y & Ey & Iy). specialize (HF y Iy). rewrite Ey, EB in HF.
                     rewrite Z2N.id in HF by lia. lia. }
                   rewrite LKD3. replace (existsb (N.eqb x) [bi]) with false
                     by (cbn [existsb]; destruct (N.eqb_spec x bi); [contradiction| reflexivity]).
                   rewrite EB2, ED1. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks ZHooksD.blk_lookup].
                   destruct (N.eqb_spec bi x) as [E|_]; [exfalso; exact (NE (eq_sym E))| exact Hx]. }
                 assert (FPX : forall a, GzOpenS.gz_error_x (CC.gzc_bmap (DState.d_blocks d3) LBL3) p g a ->
                                 gzfp (CC.gzc_bmap (DState.d_blocks d) LBL) p g a).
                 { intros a HX. pose proof (gzi_errx_fp _ m6 p g a REP6 HX) as HF.
                   destruct HF as [HF|(b & k1 & Hb & Hne & Hk1 & Hr)]; [left; exact HF|].
                   right. exists b, k1. split; [exact Hb|]. split; [exact Hne|].
                   split; [rewrite <- (HL3 b Hb); exact Hk1| exact Hr]. }
                 eapply GKF.gzk_wpost with (GZ_RPRES_WEAKEN := CC.gzc_rpres_weaken); [exact CP8| | | | ].
                 --- intros a [[[[[[]|[]]|Hw]|[]]|Hw]|HX]; [left; lia| left; lia| exact (FPX a HX)].
                 --- intros x e Hx. destruct (BK7 x e (LKX x e Hx)) as [H|H]; [left; exact H| right].
                     intros k0 Hk0 Hid a Ha.
                     assert (Hk03 : In k0 LBL3).
                     { apply LST3; [right; exact Hk0|]. intros b' [<-|[]] E. rewrite BMK in E. injection E as E.
                       subst k0. exact (KNL Hk0). }
                     exact (FPX a (H k0 Hk03 Hid a Ha)).
                 --- intros x e k0 H1 H2 H3. exact (LK7 x e k0 (LKX x e H1) H2 (HLB x k0 H3)).
                 --- destruct HR3 as (_ & alloc & EAg).
                     pose proof (GzErrorRun.gz_error_m_wokw g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) alloc WW) as W3.
                     rewrite <- EAg in W3. pose proof W3 as ((MD3 & _) & _).
                     split; [exact MD3|]. split; [exact REP7|]. split; [rewrite EAg; exact HHV|].
                     split; [| exact HEAP7]. split; [exact W3|].
                     intros HS3. exfalso. apply HS3. rewrite EAg. exact HSZ.
  Qed.
End GzInitM2fP.
