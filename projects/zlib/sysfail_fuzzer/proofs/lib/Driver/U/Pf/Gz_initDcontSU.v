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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzWriteDSU GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRpresFreshU GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsInstP GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflInitCalleeS LibBlkMapKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import Gz_initWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzMallocCalleeSU GzFreeCalleeSU GzErrLocSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import Gz_initKitSU.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Notation wz z := (Z_to_bv 64 z).

Section GzInitDcontU.
  Context {rc : runConstT}.
  Variable str_out : Z -> Z -> Prop.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr psegsUS (Z_to_bv 64 x) = true) -> str_out a n.
   
  Hypothesis GZE : @GzErrLocSU.loc_error_stmtD rc CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU
                     CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU
                     GzRepsC.gz_defrepC GzRepsC.gz_infrepC str_out GzWriteDSU.GZERROR_DEPTH_U.
   
  Hypothesis DINIT : @GzDeflInitCalleeS.dinit_gz_spec_zS_stmt rc psegsUS AddrUS.d_fabsent CC.gzc_RHEAPU CC.gzc_rpresU
                       CC.gzc_lbl_relU CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U
                       CC.gzc_bmapU GzRepsC.gz_defrepC AddrUS.f_deflateInit2_ ZdStmtDU.U_ZLIB_VERSION_STR
                       ZdStmtDU.ZD_STACK_U.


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
  Variable Hptr :
    GzHandleSU.gz_ptrU p.
  Variable HMD :
    gz_mode g = GZ_WRITE.
  Variable Hrep :
    gzrep psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m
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
            ∧ rw_cells psegsUS m (p + 136)
                [c8 (gz_ptr_val (blk_addr k) (gz_next_in g))].
  Variable HHEAP :
    gz_in_heap (LibBlkMap.bmap (d_blocks d) LBL) g LBL.
  Variable HSZ :
    gz_size g = 0.
  Variable DZ :
    gz_direct g = 0.
  Variable PRE :
    GC.gz_call_pre psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel
        SchedRepSU.sched_repSU RMallocTree.rauxv_ok RMallocRep.RATP
        ArmStmtSU.prelro_cells0 GzWriteDSU.GZINIT_DEPTH_U
        GzWriteDS.GZINIT_TICKS_D m st d LB LBL ra sp tp fc lo B.
  Variable MU1 :
    munch [((bv_unsigned sp) + -16, (bv_unsigned sp))] m m1.
  Variable WM1 :
    wmono psegsUS m m1.
  Variable MI1 :
    mem_inv psegsUS m1.
  Variable ST1 :
    stk psegsUS m1 lo ((bv_unsigned sp) + -16).
  Variable FR1 :
    rw_cells psegsUS m1 ((bv_unsigned sp) + -16) [C8 s0; C8 ra].
  Variable k :
    block.
  Variable CP :
    GC.gz_call_post psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP USpPres.rpres
        LibBlkMap.lbl_rel SchedRepSU.sched_repSU SchedRepSU.sched_fpSU
        RMallocTree.rauxv_ok (wz ((bv_unsigned sp) + -16)) tp LB LBL 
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
    rw_cells psegsUS m2 aa [CB (Z.to_nat (2 * (gz_want g))) junk].
  Variable HR :
    RMalloc_iface.RHEAP st (LB ++ LBL) m.
  Variable HL :
    LibBlkMap.lbl_rel (d_blocks d) LBL.
  Variable HND :
    List.NoDup (map fst (d_blocks d)).
  Variable HAUX :
    RMallocTree.rauxv_ok m B.
  Variable HSPB :
    (bv_unsigned sp) <= B.
  Variable HSYS :
    TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m (DslZlibS.zt_sys (d_t d)).
  Variable HSTK :
    stk psegsUS m lo (bv_unsigned sp).
  Variable HLOD :
    lo <= (bv_unsigned sp) - GzWriteDSU.GZINIT_DEPTH_U.
  Variable HMI :
    mem_inv psegsUS m.
  Variable HSAP :
    TrampSysStmt.SYS_END AddrUS.d_fabsent <= (bv_unsigned sp) - GzWriteDSU.GZINIT_DEPTH_U
      ∨ (bv_unsigned sp) <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent.
  Variable HTPS :
    164 <= bv_unsigned tp.
  Variable HERRP :
    TrampSysStmt.errno_pre psegsUS AddrUS.d_fabsent GzWriteDSU.GZINIT_DEPTH_U m sp tp
        (wz (DslZlibS.zt_errno (d_t d))).
  Variable HSCH :
    SchedRepSU.sched_repSU m d.
  Variable HATL :
    ATOP <= lo.
  Variable HBRK :
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried.
  Variable HTP :
    tp = wz RMallocRep.RATP.
  Variable HSP16 :
    (bv_unsigned sp) mod 16 = 0.
  Variable HRA :
    bv_unsigned ra mod 2 = 0.
  Variable HFRM :
    frm0 fc.
  Variable HB47 :
    B <= 2 ^ 47.
  Variable HPRL :
    ArmStmtSU.prelro_cells0 m.
  Variable HLOC :
    GC.gz_locale_ok psegsUS m tp.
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
    rw_cells psegsUS m p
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
    gzrest psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m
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
    16 <= GzWriteDSU.GZINIT_DEPTH_U.
  Variable DIM :
    RMalloc_iface.RMALLOC_STACK + 16 <= GzWriteDSU.GZINIT_DEPTH_U.
  Variable CP0 :
    GC.gz_call_post psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP USpPres.rpres
        LibBlkMap.lbl_rel SchedRepSU.sched_repSU SchedRepSU.sched_fpSU
        RMallocTree.rauxv_ok sp tp LB LBL (λ _ : Z, False) lo m st d m1 LBL fc
        B.
  Variable NXF :
    ∀ a : Z,
        (bv_unsigned sp) + -16 <= a < (bv_unsigned sp) → ¬ GC.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU tp a.
  Variable USP16 :
    bv_unsigned (wz ((bv_unsigned sp) + -16)) = (bv_unsigned sp) + -16.
  Variable FR2 :
    rw_cells psegsUS m2 ((bv_unsigned sp) + -16) [C8 s0; C8 ra].
  Variable S2 :
    stk psegsUS m2 ((bv_unsigned sp) + -16) (bv_unsigned sp).
  Variable RH1 :
    RMalloc_iface.RHEAP st (LB ++ LBL) m1.
  Variable K01 :
    ∀ (A : Z) (cs : list cell),
        (∀ a : Z,
           A <= a < A + Z.of_nat (cells_size cs) → GC.gz_in_blks (LB ++ LBL) a)
        → rw_cells psegsUS m A cs → rw_cells psegsUS m1 A cs.
  Variable K12 :
    ∀ (A : Z) (cs : list cell),
        (∀ a : Z,
           A <= a < A + Z.of_nat (cells_size cs) → GC.gz_in_blks (LB ++ LBL) a)
        → rw_cells psegsUS m1 A cs → rw_cells psegsUS m2 A cs.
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
    rw_cells psegsUS m2 p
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
    gzrest psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m2
        (LibBlkMap.bmap (d_blocks d) LBL) p g pa ma ia oa.
  Variable EA1 :
    d_alloc_n d1 = d_alloc_n d + 1.
  Variable CP1 :
    GC.gz_call_post psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP USpPres.rpres
        LibBlkMap.lbl_rel SchedRepSU.sched_repSU SchedRepSU.sched_fpSU
        RMallocTree.rauxv_ok sp tp LB LBL (λ _ : Z, False ∨ False) lo m s1' d1
        m2 (k :: LBL) fc1 B.
  Variable IBSk :
    ∀ x : Z, p <= x < p + 248 → GC.gz_in_blks (LB ++ k :: LBL) x.
  Variable MI2 :
    mem_inv psegsUS m2.
  Variable ST2x :
    stk psegsUS m2 lo ((bv_unsigned sp) + -16).
  Variable RHk :
    RMalloc_iface.RHEAP s1' (LB ++ k :: LBL) m2.
  Variable ST2s :
    stk psegsUS m2 lo (bv_unsigned sp).
  Variable SC2 :
    TrampSysStmt.sys_cells psegsUS AddrUS.d_fabsent m2 (DslZlibS.zt_sys (d_t d1)).
  Variable EC2 :
    rw_cells psegsUS m2 (bv_unsigned tp + -164)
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
    rw_cells psegsUS m2 (p + 48) [c8 ia].
  Variable CDR :
    rw_cells psegsUS m2 (p + 64) [c4 (gz_direct g)].
  Variable CWN :
    rw_cells psegsUS m2 (p + 44) [c4 (gz_want g)].
  Variable KA0 :
    0 < aa.
  Variable KA1 :
    aa + blk_size k <= ATOP.
  Variable RP28 :
    ret_pc (wz GI_28) = wz GI_28.
  Variable SWd1 :
    SysState.sys_wf (DslZlibS.zt_sys (d_t d1)).
  Variable bo :
    Prog.blk.
  Variable fo :
    Z → Z.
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
    wmono psegsUS m2 m3.
  Variable MI3 :
    mem_inv psegsUS m3.
  Variable C3in :
    rw_cells psegsUS m3 (p + 48) [C8 (wz aa)].
  Variable CP3 :
    GC.gz_call_post psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP USpPres.rpres
        LibBlkMap.lbl_rel SchedRepSU.sched_repSU SchedRepSU.sched_fpSU
        RMallocTree.rauxv_ok sp tp LB LBL
        (λ a : Z, (False ∨ False) ∨ p + 48 <= a < p + 56) lo m s1' d1 m3
        (k :: LBL) fc1 B.
  Variables (v0 v1 v2 va1 va2 va3 va4 va5 va6 va7 v3 v4 v5 v6 : word).
  Variable F2 :
    bvmap 5 word.
  Variable fc2 :
    bv 32.
  Variable m4 :
    mem.
  Variable ob :
    Z.
  Variable EM2 :
    ms2 =
      MS
        (mkR (wz GI_90) (wz ((bv_unsigned sp) + -16)) gp tp v0 v1 v2 
           (wz p) s1 (wz ob) va1 va2 va3 va4 va5 va6 va7 s2 s3 s4 s5 s6 s7 s8
           s9 s10 s11 v3 v4 v5 v6)
        F2 (ret_pc (wz GI_90)) fc2 None m4 (seg_rom psegsUS).
  Variable kb :
    block.
  Variable CPm :
    GC.gz_call_post psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP USpPres.rpres
        LibBlkMap.lbl_rel SchedRepSU.sched_repSU SchedRepSU.sched_fpSU
        RMallocTree.rauxv_ok (wz ((bv_unsigned sp) + -16)) tp LB (k :: LBL) 
        (λ _ : Z, False) lo m3 s2' d2 m4 (kb :: k :: LBL) fc2 B.
  Variable EBo :
    bo = Z.to_N (d_alloc_n d1).
  Variable junkb :
    list byte.
  Variable EKAb :
    blk_addr kb = ob.
  Variable EKSb :
    blk_size kb = (gz_want g).
  Variable ED2 :
    d2 =
      sd_alloc_n
        (sd_t (sd_blocks d1 ((bo, (blk_id kb, (gz_want g))) :: d_blocks d1))
           (GzMallocCalleeS.malloc_t d1 (DslZlibS.zt_errno (d_t d1))))
        (DslBytes.m32 (d_alloc_n d1 + 1)).
  Variable CBo :
    rw_cells psegsUS m4 ob [CB (Z.to_nat (gz_want g)) junkb].
  Variable SWd2 :
    SysState.sys_wf (DslZlibS.zt_sys (d_t d2)).
  Variable RLD :
    GzRunFacts.gz_runL 5 5 ZHooksD.G0
        (λ hk : ZHooksS.gzhooks ZHooksS.zgS,
           Api14.deflateInit2_14_m (ZHooksS.gh_z hk)
             {|
               ZIface.zc_input := [];
               ZIface.zc_avail_out := 0;
               ZIface.zc_strm := ZIface.zstrm0
             |} (gz_level g) 8 31 8 (gz_strategy g))
        ((gz_blks g ++ [bi]) ++ [bo])
        (λ (rd : option DeflateState.deflate_state * ZIface.ZRet) 
           (kept : list N),
           GzWriteRunPf.dinit_rel ((gz_blks g ++ [bi]) ++ [bo]) rd kept
           ∧ ∃ gh gh' : ZHooksS.zgS,
               Api14.deflateInit2_14_m
                 (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0))
                 {|
                   ZIface.zc_input := [];
                   ZIface.zc_avail_out := 0;
                   ZIface.zc_strm := ZIface.zstrm0
                 |} (gz_level g) 8 31 8 (gz_strategy g) gh =
               Prog.MRet (rd, gh')).
  Variable a1d :
    option DeflateState.deflate_state * ZIface.ZRet.
  Variable gh1d :
    ZHooksS.zgS.
  Variable es1d :
    list ZHooksD.zev.
  Variable E1d :
    Api14.deflateInit2_14_m (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0))
        {|
          ZIface.zc_input := [];
          ZIface.zc_avail_out := 0;
          ZIface.zc_strm := ZIface.zstrm0
        |} (gz_level g) 8 31 8 (gz_strategy g) (ZHooksS.gs0 d2) =
      Prog.MRet (a1d, gh1d).
  Variable HR1d :
    GzWriteRunPf.dinit_rel ((gz_blks g ++ [bi]) ++ [bo]) a1d
        (GzRunS.gz_kept ((gz_blks g ++ [bi]) ++ [bo]) es1d)
      ∧ ∃ gh gh' : ZHooksS.zgS,
          Api14.deflateInit2_14_m (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0))
            {|
              ZIface.zc_input := [];
              ZIface.zc_avail_out := 0;
              ZIface.zc_strm := ZIface.zstrm0
            |} (gz_level g) 8 31 8 (gz_strategy g) gh =
          Prog.MRet (a1d, gh').
  Variable od :
    option DeflateState.deflate_state.
  Variable zr :
    ZIface.ZRet.
  Variable d3 :
    DS.
  Variable s3' :
    PState.
  Variable ms3 :
    machine_state.
  Variable HQ :
    ∃ m5 : mem,
          munch
            [(p + 56, p + 64); (p + 200, p + 208); (
             p + 208, p + 216); (p + 216, p + 224)]
            m4 m5
          ∧ wmono psegsUS m4 m5
            ∧ mem_inv psegsUS m5
              ∧ rw_cells psegsUS m5 (p + 56) [C8 (wz ob)]
                ∧ GC.gz_call_post psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP
                    USpPres.rpres LibBlkMap.lbl_rel SchedRepSU.sched_repSU
                    SchedRepSU.sched_fpSU RMallocTree.rauxv_ok sp tp LB LBL (λ a : Z,
        (((False ∨ False) ∨ p + 48 <= a < p + 56) ∨ False)
        ∨ p + 56 <= a < p + 64 ∨ p + 200 <= a < p + 224)
                    lo m s2' d2 m5 (kb :: k :: LBL) fc2 B
                  ∧ GzDeflInitCalleeS.dinit_post psegsUS AddrUS.d_fabsent
                      RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel
                      SchedRepSU.sched_repSU SchedRepSU.sched_fpSU
                      RMallocTree.rauxv_ok LibBlkMap.bmap GzRepsC.gz_defrepC
                      (wz GI_cc) (wz ((bv_unsigned sp) + -16)) gp tp 
                      (wz p) s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB
                      (kb :: k :: LBL) (p + 136) lo B m5 d2 (od, zr, d3) s3' ms3
                    ∧ (od, zr) = a1d.

  Lemma gzi_dcont :
  implM psegsUS
    (GLS.ZH.zliftS raw_malloc raw_free ZHooksD.G0
       (λ hk : GLS.ZH.gzhooks GLS.ZH.zgS,
          match od with
          | Some ds =>
              if ZIface.zr_rc zr =? ZIface.Z_OK
              then
               ZIface.sret
                 (0,
                  gz_set_next 0
                    (gz_set_next_out (GpBuf 0)
                       (gz_set_avail_out (gz_want g)
                          (gz_set_size (gz_want g)
                             (gz_set_next_in (GpAt 0)
                                (gz_set_strm (GzDef (ZIface.zr_strm zr) ds)
                                   (gz_set_out
                                      (Some (bo, GzWrite_m.fresh_bytes fo (gz_want g)))
                                      (gz_set_in
                                         (Some
                                            (bi,
                                             GzWrite_m.fresh_bytes fi (2 * (gz_want g))))
                                         g))))))))
              else
               ZIface.sbind (ZHooksS.gh_free hk bo)
                 (λ _ : (),
                    ZIface.sbind (ZHooksS.gh_free hk bi)
                      (λ _ : (),
                         ZIface.sbind
                           (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR
                              (Some GzWrite_m.MSG_OOM))
                           (λ g1 : gzst, ZIface.sret (-1, g1))))
          | None =>
              ZIface.sbind (ZHooksS.gh_free hk bo)
                (λ _ : (),
                   ZIface.sbind (ZHooksS.gh_free hk bi)
                     (λ _ : (),
                        ZIface.sbind
                          (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR
                             (Some GzWrite_m.MSG_OOM))
                          (λ g1 : gzst, ZIface.sret (-1, g1))))
          end)
       d3)
    s3'
    (GW.gz_w_post psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP USpPres.rpres
       LibBlkMap.lbl_rel LibBlkMap.bmap SchedRepSU.sched_repSU
       SchedRepSU.sched_fpSU RMallocTree.rauxv_ok
       (GW.gz_whandle psegsUS LibBlkMap.bmap GzRepsC.gz_defrepC
          GzRepsC.gz_infrepC)
       ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
    ms3.
  Proof using DINIT GZE GZ_STR_OUT_RO rc str_out ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B m1 m2 d1 s1' u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F1 fc1 aa bi fi Hptr HMD Hrep HHV WW HNX HHEAP HSZ DZ PRE MU1 WM1 MI1 ST1 FR1 k CP EB junk EKA EKS ED1 CB2 HR HL HND HAUX HSPB HSYS HSTK HLOD HMI HSAP HTPS HERRP HSCH HATL HBRK HTP HSP16 HRA HFRM HB47 HPRL HLOC HS32 HAN0 HANT HCFG HIDS WK WX XA XB XC WMD W2 W8 WDR WSK WAG WRS WFN WZ0 WZN SPR PB pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HS Hc L1 L2 L3 L4 HRG Hrest HBF HMD2 HAP SWd W1 W0 DI16 DIM CP0 NXF USP16 FR2 S2 RH1 K01 K12 IBS SZC HB0 Hc2 IN0 OUT0 STR0 AV0 Hrest2 EA1 CP1 IBSk MI2 ST2x RHk ST2s SC2 EC2 RHV RPO RMD RFD RSZ RWT RDI CIN CDR CWN KA0 KA1 RP28 SWd1 bo fo d2 s2' ms2 m3 MU3 WM3 MI3 C3in CP3 v0 v1 v2 va1 va2 va3 va4 va5 va6 va7 v3 v4 v5 v6 F2 fc2 m4 ob EM2 kb CPm EBo junkb EKAb EKSb ED2 CBo SWd2 RLD a1d gh1d es1d E1d HR1d od zr d3 s3' ms3 HQ.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (SP := bv_unsigned sp) in *. set (W := gz_want g) in *.
    destruct HQ as (m5 & MU5 & WM5 & MI5 & C56 & CP5b & DP & FA). cbn [fst] in FA.
    destruct DP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F6 & fc6 & m6
                    & LBL6 & EM6 & RC32 & CP6d & BK6 & LK6 & TK6 & ES6 & EC6 & ET6 & RES6).
    subst ms3.
    assert (RPcc : ret_pc (wz GI_cc) = wz GI_cc).
    { apply ret_pc_even; unfold GI_cc; [split|]; vm_compute; first [discriminate | reflexivity]. }
    rewrite RPcc.
    idtac "DC0".
     
    assert (FR3 : rw_cells psegsUS m3 (SP + -16) [C8 s0; C8 ra]).
    { apply (rw_cells_agree psegsUS m2 m3 _ _ FR2 WM3). intros a Ha.
      replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
      apply MU3. cbn [outside]. rewrite Mem.wa_unsigned by (clear - Ha SPR HATL HLOD DI16 AL; lia).
      split; [clear - Ha PB HATL HLOD DI16; lia| exact I]. }
    assert (FR4 : rw_cells psegsUS m4 (SP + -16) [C8 s0; C8 ra]).
    { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := CC.gzc_rclient_aboveU)
        (GZ_RPRES_CLIENT := CC.gzc_rpres_clientU); [exact CPm| exact USP16| | exact FR3].
      intros a Ha. replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
      split; [intros []|]. apply NXF. lia. }
    assert (FR5 : rw_cells psegsUS m5 (SP + -16) [C8 s0; C8 ra]).
    { apply (rw_cells_agree psegsUS m4 m5 _ _ FR4 WM5). intros a Ha.
      replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
      apply MU5. cbn [outside]. rewrite Mem.wa_unsigned by (clear - Ha SPR HATL HLOD DI16 AL; lia).
      repeat split; try exact I; intros Hw; clear - Ha Hw PB HATL HLOD DI16; lia. }
    assert (FR6 : rw_cells psegsUS m6 (SP + -16) [C8 s0; C8 ra]).
    { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := CC.gzc_rclient_aboveU)
        (GZ_RPRES_CLIENT := CC.gzc_rpres_clientU); [exact CP6d| exact USP16| | exact FR5].
      intros a Ha. replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
      split; [| apply NXF; lia].
      unfold GzDeflInitCalleeS.gzdi_win. clear - Ha PB HATL HLOD DI16. lia. }
    pose proof (stk_of_rw_cells psegsUS m6 (SP + -16) _ FR6) as S6.
    replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in S6 by reflexivity.
    replace (SP + -16 + 16) with SP in S6 by lia_c.
    pose proof CP6d as ((MI6 & ST6c & _) & _).
    rewrite unsigned_lit in ST6c by (clear - SPR HATL HLOD DI16 AL; lia).
    assert (EA2 : DState.d_alloc_n d2 = DState.d_alloc_n d1 + 1).
    { rewrite ED2. cbn [DState.d_alloc_n DState.sd_alloc_n DState.sd_t DState.sd_blocks].
      rewrite GzMallocCalleeSU.m32_smallU; [reflexivity|]. rewrite EA1.
      unfold GzWriteDS.GZINIT_TICKS_D in HANT. lia. }
    idtac "DC1".
     
    assert (CP6 : GC.gz_call_post psegsUS AddrUS.d_fabsent CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU
                    CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU sp tp LB LBL
                    (fun a => ((((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False)
                               \/ ((p + 56 <= a < p + 64) \/ (p + 200 <= a < p + 224)))
                              \/ GzDeflInitCalleeS.gzdi_win (p + 136) a)
                    lo m s3' d3 m6 LBL6 fc6 B).
    { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := CC.gzc_prelro_rpresU)
        (GZ_RAUXV_FRAME := CC.gzc_rauxv_frameU) (GZ_RHEAP_BELOW := CC.gzc_rheap_belowU)
        (GZ_RHEAP_FRAME := CC.gzc_rheap_frameU) (GZ_RPRES_CLIENT := CC.gzc_rpres_clientU)
        (GZ_RPRES_LIST := CC.gzc_rpres_listU) (GZ_RPRES_STK := CC.gzc_rpres_stkU)
        (GZ_RPRES_TRANS := CC.gzc_rpres_transU) (GZ_RPRES_WEAKEN := CC.gzc_rpres_weakenU)
        (GZ_SCHED_BELOW := CC.gzc_sched_belowU) (GZ_SCHED_FRAME := CC.gzc_sched_frameU)
        (GZ_TLS_CLIENT := CC.gzc_tls_clientU) (k := 16) (D := GzWriteDSU.GZINIT_DEPTH_U)
        (TICKS := GzWriteDS.GZINIT_TICKS_D).
      - lia.
      - exact PRE.
      - exact CP5b.
      - intros a [[[[[]|[]]|Hw]|[]]|[Hw|Hw]]; apply IBS; lia.
      - intros i Hi [[[[[]|[]]|Hw]|[]]|[Hw|Hw]];
          (apply (gzi_rheap_tls st (LB ++ LBL) m (bv_unsigned tp - 48 + i) HR
                    (IBS (bv_unsigned tp - 48 + i) ltac:(clear - Hw; lia))); rewrite HTP; clear - Hi; lia).
      - rewrite ED2, ED1. reflexivity.
      - rewrite ED2, ED1. reflexivity.
      - rewrite EA2, EA1. lia.
      - rewrite EA2, EA1. unfold GzWriteDS.GZINIT_TICKS_D in HANT. lia.
      - replace (SP - 16) with (SP + -16) by lia_c. exact CP6d.
      - replace (SP - 16) with (SP + -16) by lia_c. exact S6. }
    idtac "DC2".
    destruct od as [ds|].
    -  
      destruct RES6 as (RCOK & DREP & DSK & DGZ & DBL & jt & jw & CJ16 & CJ40).
      cbv beta iota. rewrite RCOK, Z.eqb_refl.
      idtac "DOK0".
       
      rewrite <- FA in HR1d.
      destruct HR1d as (DRL & gh0 & gh1 & EQI). unfold GzWriteRunPf.dinit_rel in DRL. cbn [fst snd] in DRL.
      destruct DRL as (KEPTd & RC & CK & GH & HD & DV).
      pose proof EQI as EQI'. apply GzSizeInv.deflateInit2_14_wcfg in EQI'. unfold GzSizeInv.gz_wcfg in EQI'.
      injection EQI' as EWi ELi.
      idtac "DOK1".
       
      assert (RD0 : gz_rd g = false) by (unfold gz_rd; rewrite WMD; reflexivity).
      assert (NL0 : gz_next_live g = false) by (unfold gz_next_live; rewrite RD0, HB0; reflexivity).
      assert (HD0 : gz_has_def g = false) by (unfold gz_has_def; rewrite STR0; reflexivity).
      assert (EL : gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                   = [c4 (gz_have g); CB 4 pad1; c8 nx; c8 (gz_pos g); c4 (gz_mode g); c4 (gz_fd g); c8 pa; c4 (gz_size g);
                      c4 (gz_want g); c8 ia; c8 oa; c4 (gz_direct g); c4 jk; c4 hw; c4 (gz_again g); c8 st0; c4 ef;
                      c4 (gz_past g); c4 (gz_level g); c4 (gz_strategy g); c4 (gz_reset g); c4 (gz_finish g); c8 (gz_skip g);
                      c4 (gz_err g); CB 4 pad2; c8 ma; c8 ni; c4 (gz_avail_in g); CB 12 zr1; c8 no; c4 ao; CB 76 zr2]).
      { unfold gz_cells, pick. rewrite NL0, HD0, AV0, RD0. reflexivity. }
      rewrite EL in Hc.
      assert (SUB : forall (mm : mem) A cs i n, rw_cells psegsUS mm A cs ->
                      rw_cells psegsUS mm (A + Z.of_nat (cells_size (firstn i cs))) (firstn n (skipn i cs))).
      { intros mm A cs i n H. rewrite <- (firstn_skipn i cs) in H.
        apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsUS mm A _ _)) in H.
        destruct H as (_ & H). rewrite <- (firstn_skipn n (skipn i cs)) in H.
        apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsUS mm _ _ _)) in H.
        exact (proj1 H). }
       
      assert (K06 : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) ->
                                    GC.gz_in_blks (LB ++ LBL) a
                                    /\ ~ ((((((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False)
                                           \/ ((p + 56 <= a < p + 64) \/ (p + 200 <= a < p + 224)))
                                          \/ GzDeflInitCalleeS.gzdi_win (p + 136) a))) ->
                      rw_cells psegsUS m A cs -> rw_cells psegsUS m6 A cs).
      { intros A cs HI C.
        eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
          (GZ_RPRES_BLK := CC.gzc_rpres_blkU); [exact CP6| exact HR| exact HTP| | exact C].
        intros a Ha. exact (HI a Ha). }
      assert (KH : forall i lo' hi', (forall a, p + lo' <= a < p + hi' -> ~ ((((((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False)
                                                         \/ ((p + 56 <= a < p + 64) \/ (p + 200 <= a < p + 224)))
                                                        \/ GzDeflInitCalleeS.gzdi_win (p + 136) a))) ->
                     0 <= lo' -> hi' <= 248 ->
                     Z.of_nat (cells_size (firstn i (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)))
                       = lo' ->
                     lo' + Z.of_nat (cells_size (firstn 1 (skipn i (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
                                                                      zr1 zr2)))) = hi' ->
                     rw_cells psegsUS m6 (p + lo')
                       (firstn 1 (skipn i (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)))).
      { intros i lo' hi' HN L0 H0 E0 E1'. apply K06.
        - intros a Ha. assert (Hb : p + lo' <= a < p + hi') by (clear - Ha E1'; lia).
          split; [apply IBS; clear - Hb L0 H0; lia| exact (HN a Hb)].
        - rewrite <- E0. rewrite EL. apply SUB. exact Hc. }
      idtac "DOK2".
      pose proof (KH 7%nat 40 44 ltac:(intros a Ha; unfold GzDeflInitCalleeS.gzdi_win; clear - Ha; lia)
                    ltac:(lia) ltac:(lia) ltac:(rewrite EL; reflexivity) ltac:(rewrite EL; reflexivity)) as C40.
      rewrite EL in C40. cbn [firstn skipn] in C40.
      pose proof (KH 8%nat 44 48 ltac:(intros a Ha; unfold GzDeflInitCalleeS.gzdi_win; clear - Ha; lia)
                    ltac:(lia) ltac:(lia) ltac:(rewrite EL; reflexivity) ltac:(rewrite EL; reflexivity)) as C44.
      rewrite EL in C44. cbn [firstn skipn] in C44.
      pose proof (KH 11%nat 64 68 ltac:(intros a Ha; unfold GzDeflInitCalleeS.gzdi_win; clear - Ha; lia)
                    ltac:(lia) ltac:(lia) ltac:(rewrite EL; reflexivity) ltac:(rewrite EL; reflexivity)) as C64.
      rewrite EL in C64. cbn [firstn skipn] in C64.
      pose proof (KH 26%nat 136 144 ltac:(intros a Ha; unfold GzDeflInitCalleeS.gzdi_win; clear - Ha; lia)
                    ltac:(lia) ltac:(lia) ltac:(rewrite EL; reflexivity) ltac:(rewrite EL; reflexivity)) as C136.
      rewrite EL in C136. cbn [firstn skipn] in C136.
      pose proof (KH 29%nat 160 168 ltac:(intros a Ha; unfold GzDeflInitCalleeS.gzdi_win; clear - Ha; lia)
                    ltac:(lia) ltac:(lia) ltac:(rewrite EL; reflexivity) ltac:(rewrite EL; reflexivity)) as C160.
      rewrite EL in C160. cbn [firstn skipn] in C160.
      pose proof (KH 30%nat 168 172 ltac:(intros a Ha; unfold GzDeflInitCalleeS.gzdi_win; clear - Ha; lia)
                    ltac:(lia) ltac:(lia) ltac:(rewrite EL; reflexivity) ltac:(rewrite EL; reflexivity)) as C168.
      rewrite EL in C168. cbn [firstn skipn] in C168.
      pose proof (KH 2%nat 8 16 ltac:(intros a Ha; unfold GzDeflInitCalleeS.gzdi_win; clear - Ha; lia)
                    ltac:(lia) ltac:(lia) ltac:(rewrite EL; reflexivity) ltac:(rewrite EL; reflexivity)) as C8n.
      rewrite EL in C8n. cbn [firstn skipn] in C8n.
      pose proof CPm as ((MI4 & ST4c & _ & RHm & LR4 & _) & _).
      rewrite unsigned_lit in ST4c by (clear - SPR HATL HLOD DI16 AL; lia).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ kb RHm
                    ltac:(apply in_or_app; right; left; reflexivity)) as (KB0 & _ & _ & KB1 & _).
      rewrite EKAb in KB0, KB1.
      pose proof CP5b as ((_ & _ & _ & RH5 & _) & _).
      assert (C66 : rw_cells psegsUS m6 (p + 56) [C8 (wz ob)]).
      { eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
          (GZ_RPRES_BLK := CC.gzc_rpres_blkU); [exact CP6d| exact RH5| exact HTP| | exact C56].
        intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 8) with 8 in Ha. split.
        - destruct (IBS a ltac:(clear - Ha; lia)) as (k' & Hk' & Hr). exists k'. split; [| exact Hr]. apply in_app_or in Hk'.
          destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; right; right; exact H].
        - unfold GzDeflInitCalleeS.gzdi_win. clear - Ha. lia. }
      idtac "DOK3".
       
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d3 s3' _ _)).
      apply implM_ret.
      replace (wz (ZIface.zr_rc zr)) with (wz 0) by (rewrite RCOK; reflexivity).
      apply gi_dok.
      apply (gi_set _ p W (gz_direct g) (wz ni) (wz (gz_size g)) m6 F6 fc6 (wz GI_cc) (wz (SP + -16)) gp tp t0' t1' t2' s1
               (wz 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
               ltac:(clear - PB; lia) ltac:(clear - PB AH; lia) ltac:(clear - W2 W8; lia) ltac:(rewrite DZ; clear; lia) MI6
               C44 C64 C136 C40).
      intros m7 MU7 WM7 MI7 C136z C40w.
      rewrite DZ.
      idtac "DOK4".
      assert (K67 : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) ->
                                    p <= a < p + 248 /\ ~ (p + 136 <= a < p + 144) /\ ~ (p + 40 <= a < p + 44)) ->
                      rw_cells psegsUS m6 A cs -> rw_cells psegsUS m7 A cs).
      { intros A cs HI C. apply (rw_cells_agree psegsUS m6 m7 A cs C WM7). intros a Ha.
        destruct (HI a Ha) as (Hp & N1 & N2).
        apply MU7. cbn [outside]. rewrite Mem.wa_unsigned by (clear - Hp PB AH; lia).
        repeat split; try exact I; clear - N1 N2; lia. }
      assert (C56_7 : rw_cells psegsUS m7 (p + 56) [C8 (wz ob)]).
      { apply K67; [| exact C66]. intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 8) with 8 in Ha.
        clear - Ha. lia. }
      assert (C160_7 : rw_cells psegsUS m7 (p + 160) [c8 no]).
      { apply K67; [| exact C160]. intros a Ha. cbn [cells_size csize Nat.add c8] in Ha. change (Z.of_nat 8) with 8 in Ha.
        clear - Ha. lia. }
      assert (C168_7 : rw_cells psegsUS m7 (p + 168) [c4 ao]).
      { apply K67; [| exact C168]. intros a Ha. cbn [cells_size csize Nat.add c4] in Ha. change (Z.of_nat 4) with 4 in Ha.
        clear - Ha. lia. }
      assert (C8_7 : rw_cells psegsUS m7 (p + 8) [c8 nx]).
      { apply K67; [| exact C8n]. intros a Ha. cbn [cells_size csize Nat.add c8] in Ha. change (Z.of_nat 8) with 8 in Ha.
        clear - Ha. lia. }
      apply (gi_fin0 _ p W ob (wz no) (wz ao) (wz nx) m7 F6 fc6 (wz GI_cc) (wz (SP + -16)) gp tp t0' t1' t2' s1
               (wz 0) a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
               ltac:(clear - PB; lia) ltac:(clear - PB AH; lia) ltac:(clear - W2 W8; lia)
               ltac:(clear - KB0 KB1 AH EKSb W1; lia) MI7 C56_7 C160_7 C168_7 C8_7).
      intros mF MUF WMF MIF C160o C168w C8o.
      idtac "DOK5".
       
      assert (FR7 : rw_cells psegsUS m7 (SP + -16) [C8 s0; C8 ra]).
      { apply (rw_cells_agree psegsUS m6 m7 _ _ FR6 WM7). intros a Ha.
        replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
        apply MU7. cbn [outside]. rewrite Mem.wa_unsigned by (clear - Ha SPR HATL HLOD DI16 AL; lia).
        repeat split; try exact I; intros Hw; clear - Ha Hw PB HATL HLOD DI16; lia. }
      assert (FRF : rw_cells psegsUS mF (SP + -16) [C8 s0; C8 ra]).
      { apply (rw_cells_agree psegsUS m7 mF _ _ FR7 WMF). intros a Ha.
        replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
        apply MUF. cbn [outside]. rewrite Mem.wa_unsigned by (clear - Ha SPR HATL HLOD DI16 AL; lia).
        repeat split; try exact I; intros Hw; clear - Ha Hw PB HATL HLOD DI16; lia. }
      assert (ST7c : stk psegsUS m7 lo (SP + -16)).
      { apply (Frame.stk_transport_disjoint psegsUS _ m6 m7 lo (SP + -16) ST6c MU7 WM7).
        cbn [disjoint_from fst snd]. repeat split; right; clear - PB HATL HLOD DI16 SPR; lia. }
      assert (STFc : stk psegsUS mF lo (SP + -16)).
      { apply (Frame.stk_transport_disjoint psegsUS _ m7 mF lo (SP + -16) ST7c MUF WMF).
        cbn [disjoint_from fst snd]. repeat split; right; clear - PB HATL HLOD DI16 SPR; lia. }
      pose proof CP6 as ((_ & ST6s & _ & _ & _ & _ & SC6 & EC6x & _) & _).
      assert (ST7s : stk psegsUS m7 lo SP).
      { apply (Frame.stk_transport_disjoint psegsUS _ m6 m7 lo SP ST6s MU7 WM7).
        cbn [disjoint_from fst snd]. repeat split; right; clear - PB HATL HLOD DI16 SPR; lia. }
      apply (gi_epi100 _ SP lo ra s0 mF F6 fc6 (wz GI_cc) gp tp t0' t1' t2' (wz p) s1 (wz 0) (wz W) (wz ob)
               a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' MIF STFc ltac:(clear - HLOD DI16; lia)
               FRF).
      intros STF. apply evt_done.
      replace (wz SP) with sp by (unfold SP; symmetry; apply Z_to_bv_bv_unsigned).
      idtac "DOK6".
       
      pose proof CP6d as ((_ & _ & _ & RH6 & LR6 & _ & _ & _ & _ & KL6) & _ & ND6 & IDS6).
      destruct HS as (kh & Lkh & Akh & Skh).
      assert (IKh : In kh LBL6).
      { destruct (KL6 kh ltac:(right; right; exact (LibBlkMap.bmap_In _ _ _ _ Lkh))) as [H|H]; [exact H| exfalso].
        specialize (H p ltac:(rewrite Akh; clear - Skh; lia)). unfold GzDeflInitCalleeS.gzdi_win in H. clear - H. lia. }
      assert (IBS6 : forall x, p <= x < p + 248 -> GC.gz_in_blks (LB ++ LBL6) x).
      { intros x Hx. exists kh. split; [apply in_or_app; right; exact IKh|]. rewrite Akh. clear - Hx Skh. lia. }
      pose proof (DrvAgree.magree_of_munch psegsUS [(p + 136, p + 144); (p + 40, p + 44)] m6 m7 MU7 WM7) as AGW7.
      assert (CP7 : GC.gz_call_post psegsUS AddrUS.d_fabsent CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU
                      CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU sp tp LB LBL
                      (fun a => ((((((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False)
                                  \/ ((p + 56 <= a < p + 64) \/ (p + 200 <= a < p + 224)))
                                 \/ GzDeflInitCalleeS.gzdi_win (p + 136) a)
                                \/ ((p + 136 <= a < p + 144) \/ (p + 40 <= a < p + 44))))
                      lo m s3' d3 m7 LBL6 fc6 B).
      { eapply GK.gzk_store_cpost with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
          (GZ_RAUXV_TSYS := CC.gzc_rauxv_tsysU) (GZ_RHEAP_BELOW := CC.gzc_rheap_belowU)
          (GZ_RHEAP_TSYS := CC.gzc_rheap_tsysU) (GZ_RPRES_TRANS := CC.gzc_rpres_transU)
          (GZ_RPRES_X := CC.gzc_rpres_xU) (GZ_SCHED_APART_TSYS := CC.gzc_sched_apart_tsysU)
          (GZ_SCHED_BELOW := CC.gzc_sched_belowU) (GZ_SCHED_DSTATE := CC.gzc_sched_dstateU)
          (GZ_SCHED_FRAME := CC.gzc_sched_frameU) (GZ_TSYS_BELOW := CC.gzc_tsys_belowU) (d2 := d3).
        - eapply GK.gzk_cpost_weaken with (GZ_RPRES_WEAKEN := CC.gzc_rpres_weakenU); [exact CP6|].
          intros a Ha. left. exact Ha.
        - exact HTP.
        - exact HATL.
        - clear - HLOD DI16. lia.
        - exact HSPB.
        - intros k2 Hk2. destruct (CC.gzc_rheap_belowU st (LB ++ LBL) m k2 HR Hk2) as (_ & _ & KB). exact KB.
        - exact WM7.
        - exact MI7.
        - exact ST7s.
        - intros x Hs HX Ht. apply MU7. cbn [outside].
          repeat split; try exact I; intros Hw; apply HX;
            (split; [right; clear - Hw; lia| apply IBS6; clear - Hw; lia]).
        - eapply SysCellsP.sys_cells_magree; [exact AGW7| | exact SC6].
          intros a Ha. cbn [outside]. repeat split; try exact I; intros Hw;
            apply (CC.gzc_heap_apart_xsysU st (LB ++ LBL) m a HR (IBS a ltac:(clear - Hw; lia))); left; exact Ha.
        - apply (DrvAgree.rw_cells_magree psegsUS _ m6 m7 _ _ AGW7 EC6x). intros a Ha.
          cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha.
          cbn [outside]. repeat split; try exact I; intros Hw;
            apply (CC.gzc_heap_apart_xsysU st (LB ++ LBL) m a HR (IBS a ltac:(clear - Hw; lia)));
            rewrite <- HTP; right; left; exact Ha.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      idtac "DOK7".
      assert (STFs : stk psegsUS mF lo SP).
      { apply (Frame.stk_transport_disjoint psegsUS _ m7 mF lo SP ST7s MUF WMF).
        cbn [disjoint_from fst snd]. repeat split; right; clear - PB HATL HLOD DI16 SPR; lia. }
      pose proof CP7 as ((_ & _ & _ & _ & _ & _ & SC7 & EC7x & _) & _).
      pose proof (DrvAgree.magree_of_munch psegsUS [(p + 160, p + 168); (p + 168, p + 172); (p + 8, p + 16)] m7 mF MUF WMF)
        as AGWF.
      assert (CPF : GC.gz_call_post psegsUS AddrUS.d_fabsent CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU
                      CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU sp tp LB LBL
                      (fun a => (((((((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False)
                                   \/ ((p + 56 <= a < p + 64) \/ (p + 200 <= a < p + 224)))
                                  \/ GzDeflInitCalleeS.gzdi_win (p + 136) a)
                                 \/ ((p + 136 <= a < p + 144) \/ (p + 40 <= a < p + 44)))
                                \/ ((p + 160 <= a < p + 168) \/ (p + 168 <= a < p + 172) \/ (p + 8 <= a < p + 16))))
                      lo m s3' d3 mF LBL6 fc6 B).
      { eapply GK.gzk_store_cpost with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
          (GZ_RAUXV_TSYS := CC.gzc_rauxv_tsysU) (GZ_RHEAP_BELOW := CC.gzc_rheap_belowU)
          (GZ_RHEAP_TSYS := CC.gzc_rheap_tsysU) (GZ_RPRES_TRANS := CC.gzc_rpres_transU)
          (GZ_RPRES_X := CC.gzc_rpres_xU) (GZ_SCHED_APART_TSYS := CC.gzc_sched_apart_tsysU)
          (GZ_SCHED_BELOW := CC.gzc_sched_belowU) (GZ_SCHED_DSTATE := CC.gzc_sched_dstateU)
          (GZ_SCHED_FRAME := CC.gzc_sched_frameU) (GZ_TSYS_BELOW := CC.gzc_tsys_belowU) (d2 := d3).
        - eapply GK.gzk_cpost_weaken with (GZ_RPRES_WEAKEN := CC.gzc_rpres_weakenU); [exact CP7|].
          intros a Ha. left. exact Ha.
        - exact HTP.
        - exact HATL.
        - clear - HLOD DI16. lia.
        - exact HSPB.
        - intros k2 Hk2. destruct (CC.gzc_rheap_belowU st (LB ++ LBL) m k2 HR Hk2) as (_ & _ & KB). exact KB.
        - exact WMF.
        - exact MIF.
        - exact STFs.
        - intros x Hs HX Ht. apply MUF. cbn [outside].
          repeat split; try exact I; intros Hw; apply HX;
            (split; [right; clear - Hw; lia| apply IBS6; clear - Hw; lia]).
        - eapply SysCellsP.sys_cells_magree; [exact AGWF| | exact SC7].
          intros a Ha. cbn [outside]. repeat split; try exact I; intros Hw;
            apply (CC.gzc_heap_apart_xsysU st (LB ++ LBL) m a HR (IBS a ltac:(clear - Hw; lia))); left; exact Ha.
        - apply (DrvAgree.rw_cells_magree psegsUS _ m7 mF _ _ AGWF EC7x). intros a Ha.
          cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha.
          cbn [outside]. repeat split; try exact I; intros Hw;
            apply (CC.gzc_heap_apart_xsysU st (LB ++ LBL) m a HR (IBS a ltac:(clear - Hw; lia)));
            rewrite <- HTP; right; left; exact Ha.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      idtac "DOK8".
       
      assert (LIN : forall (bl : list (N * (bptr * Z))) x e, ZHooksD.blk_lookup x bl = Some e -> In x (map fst bl)).
      { induction bl as [|[b' pq] bl IH]; intros x e H; cbn [ZHooksD.blk_lookup] in H; [discriminate H|].
        revert H. destruct (N.eqb_spec b' x) as [->|_]; intros H; [left; reflexivity| right; exact (IH _ _ H)]. }
      assert (OLD : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                      Z.of_N x < DState.d_alloc_n d /\ x <> bi /\ x <> bo).
      { intros x e Hx. pose proof (LIN _ _ _ Hx) as Hin.
        destruct HIDS as (HF & _). rewrite Forall_forall in HF. apply in_map_iff in Hin.
        destruct Hin as (y & Ey & Iy). specialize (HF y Iy). rewrite Ey in HF.
        assert (LT : Z.of_N x < DState.d_alloc_n d) by (clear - HF; lia).
        split; [exact LT|]. split; intros E.
        - rewrite E, EB in LT. rewrite Z2N.id in LT by (clear - HAN0; lia). clear - LT. lia.
        - rewrite E, EBo, EA1 in LT. rewrite Z2N.id in LT by (clear - HAN0; lia). clear - LT. lia. }
      assert (L2X : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                      ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e).
      { intros x e Hx. destruct (OLD x e Hx) as (_ & NBi & NBo).
        rewrite ED2, ED1. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks ZHooksD.blk_lookup].
        destruct (N.eqb_spec bo x) as [E|_]; [exfalso; exact (NBo (eq_sym E))|].
        destruct (N.eqb_spec bi x) as [E|_]; [exfalso; exact (NBi (eq_sym E))| exact Hx]. }
      eapply GKF.gzk_wpost with (GZ_RPRES_WEAKEN := CC.gzc_rpres_weakenU); [exact CPF| | | | ].
      + intros a Ha. left. unfold GzDeflInitCalleeS.gzdi_win in Ha. clear - Ha. lia.
      + intros x e Hx. pose proof (L2X x e Hx) as Lk2.
        destruct (BK6 x e Lk2) as [Lk3|VAC]; [left; exact Lk3| right].
        intros k0 Hk0 Hid a Ha. exfalso. exact (VAC k0 ltac:(right; right; exact Hk0) Hid a Ha).
      + intros x e k0 H1 H2 H3. pose proof (L2X x e H1) as Lk2. destruct (OLD x e H1) as (_ & NBi & NBo).
        assert (B2 : CC.gzc_bmapU (DState.d_blocks d2) (kb :: k :: LBL) x = Some k0).
        { rewrite ED2, ED1. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks].
          rewrite gzi_bmap_old by exact NBo. rewrite gzi_bmap_old by exact NBi. exact H3. }
        exact (LK6 x e k0 Lk2 H2 B2).
      + idtac "DOK9".
         
        match goal with |- context [gz_set_next 0 ?X] => set (g2 := gz_set_next 0 X) end.
        assert (JW0 : (W =? 0) = false) by (apply Z.eqb_neq; clear - W2; lia).
         
        pose proof (GzBmapLawsInstP.rheap_nodup_U _ _ _ RH6) as JNDa.
        assert (JNDL : List.NoDup (map blk_id LBL6)).
        { rewrite map_app in JNDa.
          assert (NDR : forall (A : Type) (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l2).
          { clear. intros A l1. induction l1 as [|x l1 IH]; intros l2 H; [exact H|]. inversion H; subst. apply IH. assumption. }
          exact (NDR _ _ _ JNDa). }
        assert (JBM : forall x k0, LibBlkMap.bmap (DState.d_blocks d2) (kb :: k :: LBL) x = Some k0 -> 0 < blk_size k0 ->
                        LibBlkMap.bmap (DState.d_blocks d3) LBL6 x = Some k0 /\ In k0 LBL6).
        { intros x k0 B2 S0.
          pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ LR4 B2) as LK2.
          assert (LK3 : ZHooksD.blk_lookup x (DState.d_blocks d3) = Some (blk_id k0, blk_size k0)).
          { destruct (BK6 x _ LK2) as [H|H]; [exact H| exfalso].
            exact (H k0 (LibBlkMap.bmap_In _ _ _ _ B2) eq_refl (blk_addr k0) ltac:(clear - S0; lia)). }
          pose proof (LK6 x _ k0 LK2 LK3 B2) as IK.
          split; [| exact IK].
          apply (LibBlkMapKeep.bmap_keep (DState.d_blocks d2) (kb :: k :: LBL) (DState.d_blocks d3) LBL6
                   x k0 LR4 LR6 JNDL B2); [rewrite LK3, LK2; reflexivity| exact IK]. }
        assert (JOLD : forall x k0, LibBlkMap.bmap (DState.d_blocks d) LBL x = Some k0 -> Z.of_N x < DState.d_alloc_n d).
        { intros x k0 Hx. pose proof (gzi_bmap_in _ _ _ _ Hx) as Hin.
          destruct HIDS as (HF & _). rewrite Forall_forall in HF. apply in_map_iff in Hin.
          destruct Hin as (y & Ey & Iy). specialize (HF y Iy). rewrite Ey in HF. exact HF. }
        assert (JZi : Z.of_N bi = DState.d_alloc_n d) by (rewrite EB; apply Z2N.id; clear - HAN0; lia).
        assert (JZo : Z.of_N bo = DState.d_alloc_n d + 1) by (rewrite EBo, EA1; apply Z2N.id; clear - HAN0; lia).
        assert (JB2 : forall x k0, LibBlkMap.bmap (DState.d_blocks d) LBL x = Some k0 ->
                        LibBlkMap.bmap (DState.d_blocks d2) (kb :: k :: LBL) x = Some k0).
        { intros x k0 Hx. pose proof (JOLD x k0 Hx) as Lx.
          assert (NBi : x <> bi) by (intros E; rewrite E, JZi in Lx; clear - Lx; lia).
          assert (NBo : x <> bo) by (intros E; rewrite E, JZo in Lx; clear - Lx; lia).
          rewrite ED2, ED1. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks].
          rewrite gzi_bmap_old by exact NBo. rewrite gzi_bmap_old by exact NBi. exact Hx. }
        assert (JK0 : forall x k0, LibBlkMap.bmap (DState.d_blocks d) LBL x = Some k0 -> 0 < blk_size k0 ->
                        LibBlkMap.bmap (DState.d_blocks d3) LBL6 x = Some k0 /\ In k0 LBL6)
          by (intros x k0 Hx S0; exact (JBM x k0 (JB2 x k0 Hx) S0)).
        assert (JBNE : bi <> bo) by (intros E; apply (f_equal Z.of_N) in E; rewrite JZi, JZo in E; clear - E; lia).
        assert (JBMi : LibBlkMap.bmap (DState.d_blocks d2) (kb :: k :: LBL) bi = Some k).
        { rewrite ED2, ED1. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks].
          rewrite gzi_bmap_old by exact JBNE. apply gzi_bmap_new. }
        assert (JBMo : LibBlkMap.bmap (DState.d_blocks d2) (kb :: k :: LBL) bo = Some kb).
        { rewrite ED2. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks]. apply gzi_bmap_new. }
        destruct (JBM bi k JBMi ltac:(rewrite EKS; clear - W2; lia)) as (JL6i & JIk).
        destruct (JBM bo kb JBMo ltac:(rewrite EKSb; clear - W2; lia)) as (JL6o & JIkb).
        destruct (JK0 (gz_self g) kh Lkh ltac:(clear - Skh; lia)) as (JL6s & _).
        assert (JAP : forall x k0, LibBlkMap.bmap (DState.d_blocks d3) LBL6 x = Some k0 -> x <> gz_self g ->
                        blk_addr k0 + blk_size k0 <= p \/ p + 248 <= blk_addr k0).
        { intros x k0 Hx NE.
          assert (NI : blk_id k0 <> blk_id kh)
            by (intros E; apply NE; exact (GzInHeapS.bmap_blk_id_inj _ _ _ _ _ _ JNDL Hx JL6s E)).
          destruct (CC.gzc_rheap_disjU s3' (LB ++ LBL6) m6 k0 kh RH6
                      ltac:(apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Hx))
                      ltac:(apply in_or_app; right; exact IKh) NI) as [HD'|HD'];
            [left| right]; clear - HD' Akh Skh; lia. }
        assert (JRG : forall k0, In k0 LBL6 -> 0 < blk_addr k0 /\ blk_addr k0 + blk_size k0 <= ATOP).
        { intros k0 Hk0. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k0 RH6
                                       ltac:(apply in_or_app; right; exact Hk0)) as (R0 & _ & _ & R1 & _).
          split; [exact R0| exact R1]. }
        pose proof (JOLD (gz_self g) kh Lkh) as JSo.
        assert (JSi : bi <> gz_self g) by (intros E; rewrite <- E, JZi in JSo; clear - JSo; lia).
        assert (JSb : bo <> gz_self g) by (intros E; rewrite <- E, JZo in JSo; clear - JSo; lia).
        pose proof (JAP bi k JL6i JSi) as JAPk. rewrite EKA, EKS in JAPk.
        pose proof (JAP bo kb JL6o JSb) as JAPb. rewrite EKAb, EKSb in JAPb.
        idtac "DOK9a".
         
        pose proof (Frame.wmono_trans psegsUS m6 m7 mF WM7 WMF) as JWM.
        assert (JAG : forall a, 0 <= a < 2 ^ 64 -> ~ (p + 8 <= a < p + 16) -> ~ (p + 40 <= a < p + 44) ->
                        ~ (p + 136 <= a < p + 144) -> ~ (p + 160 <= a < p + 172) -> mF (Mem.wa a) = m6 (Mem.wa a)).
        { intros a Ha N1 N2 N3 N4.
          assert (WA : bv_unsigned (Mem.wa a) = a) by (apply Mem.wa_unsigned; clear - Ha; lia).
          transitivity (m7 (Mem.wa a)).
          - apply MUF. cbn [outside]. rewrite WA. repeat split; try exact I; clear - N1 N4; lia.
          - apply MU7. cbn [outside]. rewrite WA. repeat split; try exact I; clear - N2 N3; lia. }
        assert (JK6 : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) -> 0 <= a < 2 ^ 64 /\
                          ~ (p + 8 <= a < p + 16) /\ ~ (p + 40 <= a < p + 44) /\ ~ (p + 136 <= a < p + 144) /\
                          ~ (p + 160 <= a < p + 172)) ->
                        rw_cells psegsUS m6 A cs -> rw_cells psegsUS mF A cs).
        { intros A cs HI C. apply (rw_cells_agree psegsUS m6 mF A cs C JWM). intros a Ha.
          destruct (HI a Ha) as (H0 & N1 & N2 & N3 & N4). exact (JAG a H0 N1 N2 N3 N4). }
        assert (JK7 : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) -> p <= a < p + 248 /\
                          ~ (p + 8 <= a < p + 16) /\ ~ (p + 160 <= a < p + 172)) ->
                        rw_cells psegsUS m7 A cs -> rw_cells psegsUS mF A cs).
        { intros A cs HI C. apply (rw_cells_agree psegsUS m7 mF A cs C WMF). intros a Ha.
          destruct (HI a Ha) as (Hp & N1 & N2). apply MUF. cbn [outside].
          rewrite Mem.wa_unsigned by (clear - Hp PB AH; lia). repeat split; try exact I; clear - N1 N2; lia. }
        assert (JK0F : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GC.gz_in_blks (LB ++ LBL) a /\
                           (~ (p <= a < p + 248) \/ p <= a < p + 8 \/ p + 16 <= a < p + 40 \/ p + 44 <= a < p + 48
                            \/ p + 64 <= a < p + 136 \/ p + 144 <= a < p + 152 \/ p + 172 <= a < p + 176)) ->
                         rw_cells psegsUS m A cs -> rw_cells psegsUS mF A cs).
        { intros A cs HI C.
          eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
            (GZ_RPRES_BLK := CC.gzc_rpres_blkU); [exact CPF| exact HR| exact HTP| | exact C].
          intros a Ha. destruct (HI a Ha) as (H1 & H2). split; [exact H1|].
          cbv beta. unfold GzDeflInitCalleeS.gzdi_win. clear - H2. lia. }
        assert (JSF : forall A cs n, Z.of_nat (cells_size cs) = n -> p <= A -> A + n <= p + 248 ->
                        (forall a, A <= a < A + n -> p <= a < p + 8 \/ p + 16 <= a < p + 40 \/ p + 44 <= a < p + 48
                            \/ p + 64 <= a < p + 136 \/ p + 144 <= a < p + 152 \/ p + 172 <= a < p + 176) ->
                        rw_cells psegsUS m A cs -> rw_cells psegsUS mF A cs).
        { intros A cs n En LA HA HN C. apply JK0F; [| exact C]. intros a Ha. rewrite En in Ha.
          split; [apply IBS; clear - Ha LA HA; lia| right; exact (HN a Ha)]. }
        idtac "DOK9b".
         
        match type of Hc with rw_cells _ _ _ ?LL => set (Lc := LL) in Hc end.
        pose proof (SUB m p Lc 0%nat 2%nat Hc) as JP1.
        replace (Z.of_nat (cells_size (firstn 0 Lc))) with 0 in JP1 by reflexivity.
        change (firstn 2 (skipn 0 Lc)) with [c4 (gz_have g); CB 4 pad1] in JP1.
        replace (p + 0) with p in JP1 by (clear; lia).
        assert (JQ1 : rw_cells psegsUS mF p [c4 (gz_have g); CB 4 pad1]).
        { apply (JSF p _ 8); [reflexivity| clear; lia| clear; lia| intros a Ha; clear - Ha; lia| exact JP1]. }
        pose proof (SUB m p Lc 3%nat 4%nat Hc) as JP3.
        replace (Z.of_nat (cells_size (firstn 3 Lc))) with 16 in JP3 by reflexivity.
        change (firstn 4 (skipn 3 Lc)) with [c8 (gz_pos g); c4 (gz_mode g); c4 (gz_fd g); c8 pa] in JP3.
        assert (JQ3 : rw_cells psegsUS mF (p + 16) [c8 (gz_pos g); c4 (gz_mode g); c4 (gz_fd g); c8 pa]).
        { apply (JSF (p + 16) _ 24); [reflexivity| clear; lia| clear; lia| intros a Ha; clear - Ha; lia| exact JP3]. }
        pose proof (SUB m p Lc 8%nat 1%nat Hc) as JP5.
        replace (Z.of_nat (cells_size (firstn 8 Lc))) with 44 in JP5 by reflexivity.
        change (firstn 1 (skipn 8 Lc)) with [c4 (gz_want g)] in JP5.
        assert (JQ5 : rw_cells psegsUS mF (p + 44) [c4 (gz_want g)]).
        { apply (JSF (p + 44) _ 4); [reflexivity| clear; lia| clear; lia| intros a Ha; clear - Ha; lia| exact JP5]. }
        pose proof (SUB m p Lc 11%nat 15%nat Hc) as JP8.
        replace (Z.of_nat (cells_size (firstn 11 Lc))) with 64 in JP8 by reflexivity.
        change (firstn 15 (skipn 11 Lc)) with [c4 (gz_direct g); c4 jk; c4 hw; c4 (gz_again g); c8 st0; c4 ef;
          c4 (gz_past g); c4 (gz_level g); c4 (gz_strategy g); c4 (gz_reset g); c4 (gz_finish g); c8 (gz_skip g);
          c4 (gz_err g); CB 4 pad2; c8 ma] in JP8.
        assert (JQ8 : rw_cells psegsUS mF (p + 64) [c4 (gz_direct g); c4 jk; c4 hw; c4 (gz_again g); c8 st0; c4 ef;
                        c4 (gz_past g); c4 (gz_level g); c4 (gz_strategy g); c4 (gz_reset g); c4 (gz_finish g);
                        c8 (gz_skip g); c4 (gz_err g); CB 4 pad2; c8 ma]).
        { apply (JSF (p + 64) _ 72); [reflexivity| clear; lia| clear; lia| intros a Ha; clear - Ha; lia| exact JP8]. }
        pose proof (SUB m p Lc 27%nat 1%nat Hc) as JP10.
        replace (Z.of_nat (cells_size (firstn 27 Lc))) with 144 in JP10 by reflexivity.
        change (firstn 1 (skipn 27 Lc)) with [c4 (gz_avail_in g)] in JP10.
        assert (JQ10 : rw_cells psegsUS mF (p + 144) [c4 (gz_avail_in g)]).
        { apply (JSF (p + 144) _ 4); [reflexivity| clear; lia| clear; lia| intros a Ha; clear - Ha; lia| exact JP10]. }
        pose proof (SUB m p Lc 28%nat 1%nat Hc) as JP11.
        replace (Z.of_nat (cells_size (firstn 28 Lc))) with 148 in JP11 by reflexivity.
        change (firstn 1 (skipn 28 Lc)) with [CB 12 zr1] in JP11.
        pose proof (SUB m p Lc 31%nat 1%nat Hc) as JP14.
        replace (Z.of_nat (cells_size (firstn 31 Lc))) with 172 in JP14 by reflexivity.
        change (firstn 1 (skipn 31 Lc)) with [CB 76 zr2] in JP14.
        assert (JE3s : rw_cells psegsUS m (p + 148) [CB 4 (firstn 4 zr1); CB 8 (skipn 4 zr1)]).
        { refine (gzi_same_bytes m (p + 148) _ _ _ _ _ JP11).
          - cbn [cells_wf cell_wf]. rewrite firstn_length_le by (clear - L3; lia). rewrite length_skipn, L3. cbn.
            repeat split.
          - cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite firstn_skipn. reflexivity.
          - reflexivity. }
        assert (JE5s : rw_cells psegsUS m (p + 172) [CB 4 (firstn 4 zr2); CB 72 (skipn 4 zr2)]).
        { refine (gzi_same_bytes m (p + 172) _ _ _ _ _ JP14).
          - cbn [cells_wf cell_wf]. rewrite firstn_length_le by (clear - L4; lia). rewrite length_skipn, L4. cbn.
            repeat split.
          - cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite firstn_skipn. reflexivity.
          - reflexivity. }
        change [CB 4 (firstn 4 zr1); CB 8 (skipn 4 zr1)] with ([] ++ CB 4 (firstn 4 zr1) :: [CB 8 (skipn 4 zr1)]) in JE3s.
        destruct (GK.gzk_cells_split psegsUS m (p + 148) [] (CB 4 (firstn 4 zr1)) _ JE3s) as (_ & JE3h & _).
        change [CB 4 (firstn 4 zr2); CB 72 (skipn 4 zr2)] with ([] ++ CB 4 (firstn 4 zr2) :: [CB 72 (skipn 4 zr2)]) in JE5s.
        destruct (GK.gzk_cells_split psegsUS m (p + 172) [] (CB 4 (firstn 4 zr2)) _ JE5s) as (_ & JE5h & _).
        cbn [cells_size Nat.add] in JE3h, JE5h. replace (p + 148 + Z.of_nat 0) with (p + 148) in JE3h by (clear; lia).
        replace (p + 172 + Z.of_nat 0) with (p + 172) in JE5h by (clear; lia).
        assert (JQ11a : rw_cells psegsUS mF (p + 148) [CB 4 (firstn 4 zr1)]).
        { apply (JSF (p + 148) _ 4); [reflexivity| clear; lia| clear; lia| intros a Ha; clear - Ha; lia| exact JE3h]. }
        assert (JQ14a : rw_cells psegsUS mF (p + 172) [CB 4 (firstn 4 zr2)]).
        { apply (JSF (p + 172) _ 4); [reflexivity| clear; lia| clear; lia| intros a Ha; clear - Ha; lia| exact JE5h]. }
         
        assert (JC8t : rw_cells psegsUS mF (p + 152) [CB 8 jt]).
        { replace (p + 152) with (p + 136 + 16) by (clear; lia).
          apply JK6; [| exact CJ16]. intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 8) with 8 in Ha.
          clear - Ha PB AH; lia. }
        assert (JC8w : rw_cells psegsUS mF (p + 176) [CB 72 jw]).
        { replace (p + 176) with (p + 136 + 40) by (clear; lia).
          apply JK6; [| exact CJ40]. intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 72) with 72 in Ha.
          clear - Ha PB AH; lia. }
        assert (JQ4 : rw_cells psegsUS mF (p + 40) [C4 (wz W)]).
        { apply JK7; [| exact C40w]. intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha.
          clear - Ha; lia. }
        assert (JQ7 : rw_cells psegsUS mF (p + 56) [C8 (wz ob)]).
        { apply JK7; [| exact C56_7]. intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 8) with 8 in Ha.
          clear - Ha; lia. }
        assert (JQ9 : rw_cells psegsUS mF (p + 136) [C8 (wz 0)]).
        { apply JK7; [| exact C136z]. intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 8) with 8 in Ha.
          clear - Ha; lia. }
        assert (JIN48 : forall a, p + 48 <= a < p + 56 -> GC.gz_in_blks (LB ++ kb :: k :: LBL) a).
        { intros a Ha. destruct (IBS a ltac:(clear - Ha; lia)) as (k' & Hk' & Hr). exists k'. split; [| exact Hr].
          apply in_app_or in Hk'. destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; right; right; exact H]. }
        pose proof CP3 as ((_ & _ & _ & JRH3 & _) & _).
        assert (JC4i : rw_cells psegsUS m4 (p + 48) [C8 (wz aa)]).
        { eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
            (GZ_RPRES_BLK := CC.gzc_rpres_blkU); [exact CPm| exact JRH3| exact HTP| | exact C3in].
          intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 8) with 8 in Ha.
          split; [| intros []]. destruct (IBS a ltac:(clear - Ha; lia)) as (k' & Hk' & Hr). exists k'.
          split; [| exact Hr]. apply in_app_or in Hk'.
          destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; right; exact H]. }
        assert (JC5i : rw_cells psegsUS m5 (p + 48) [C8 (wz aa)]).
        { apply (rw_cells_agree psegsUS m4 m5 _ _ JC4i WM5). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
          change (Z.of_nat 8) with 8 in Ha.
          apply MU5. cbn [outside]. rewrite Mem.wa_unsigned by (clear - Ha PB AH; lia).
          repeat split; try exact I; intros Hw; clear - Ha Hw; lia. }
        assert (JC6i : rw_cells psegsUS m6 (p + 48) [C8 (wz aa)]).
        { eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
            (GZ_RPRES_BLK := CC.gzc_rpres_blkU); [exact CP6d| exact RH5| exact HTP| | exact JC5i].
          intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 8) with 8 in Ha.
          split; [exact (JIN48 a ltac:(clear - Ha; lia))| unfold GzDeflInitCalleeS.gzdi_win; clear - Ha; lia]. }
        assert (JQ6 : rw_cells psegsUS mF (p + 48) [C8 (wz aa)]).
        { apply JK6; [| exact JC6i]. intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 8) with 8 in Ha.
          clear - Ha PB AH; lia. }
        set (zr1' := firstn 4 zr1 ++ jt). set (zr2' := firstn 4 zr2 ++ jw).
        assert (JLJT : length jt = 8%nat).
        { destruct CJ16 as ((WF & _) & _). pose proof (cells_bytes_length _ WF) as LJ.
          cbn [cells_bytes cbytes cells_size csize Nat.add] in LJ. rewrite app_nil_r in LJ. exact LJ. }
        assert (JLJW : length jw = 72%nat).
        { destruct CJ40 as ((WF & _) & _). pose proof (cells_bytes_length _ WF) as LJ.
          cbn [cells_bytes cbytes cells_size csize Nat.add] in LJ. rewrite app_nil_r in LJ. exact LJ. }
        assert (JL3 : length zr1' = 12%nat)
          by (unfold zr1'; rewrite length_app, firstn_length_le by (clear - L3; lia); clear - JLJT; lia).
        assert (JL4 : length zr2' = 76%nat)
          by (unfold zr2'; rewrite length_app, firstn_length_le by (clear - L4; lia); clear - JLJW; lia).
        assert (JQ11 : rw_cells psegsUS mF (p + 148) [CB 12 zr1']).
        { assert (J : rw_cells psegsUS mF (p + 148) [CB 4 (firstn 4 zr1); CB 8 jt]).
          { change [CB 4 (firstn 4 zr1); CB 8 jt] with ([CB 4 (firstn 4 zr1)] ++ CB 8 jt :: []).
            destruct (GK.gzk_cells_split psegsUS mF (p + 152) [] (CB 8 jt) [] JC8t) as (_ & _ & J0).
            apply GK.gzk_cells_join; [exact JQ11a| |].
            - cbn [cells_size csize Nat.add]. replace (p + 148 + Z.of_nat 4) with (p + 152) by (clear; lia). exact JC8t.
            - cbn [cells_size csize Nat.add]. cbn [cells_size csize Nat.add] in J0.
              replace (p + 148 + Z.of_nat 4 + Z.of_nat 8) with (p + 152 + Z.of_nat 0 + Z.of_nat 8) by (clear; lia).
              exact J0. }
          refine (gzi_same_bytes mF (p + 148) _ _ _ _ _ J).
          - cbn [cells_wf cell_wf]. rewrite JL3. repeat split.
          - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
          - cbn [cells_size csize Nat.add]. reflexivity. }
        assert (JQ14 : rw_cells psegsUS mF (p + 172) [CB 76 zr2']).
        { assert (J : rw_cells psegsUS mF (p + 172) [CB 4 (firstn 4 zr2); CB 72 jw]).
          { change [CB 4 (firstn 4 zr2); CB 72 jw] with ([CB 4 (firstn 4 zr2)] ++ CB 72 jw :: []).
            destruct (GK.gzk_cells_split psegsUS mF (p + 176) [] (CB 72 jw) [] JC8w) as (_ & _ & J0).
            apply GK.gzk_cells_join; [exact JQ14a| |].
            - cbn [cells_size csize Nat.add]. replace (p + 172 + Z.of_nat 4) with (p + 176) by (clear; lia). exact JC8w.
            - cbn [cells_size csize Nat.add]. cbn [cells_size csize Nat.add] in J0.
              replace (p + 172 + Z.of_nat 4 + Z.of_nat 72) with (p + 176 + Z.of_nat 0 + Z.of_nat 72) by (clear; lia).
              exact J0. }
          refine (gzi_same_bytes mF (p + 172) _ _ _ _ _ J).
          - cbn [cells_wf cell_wf]. rewrite JL4. repeat split.
          - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
          - cbn [cells_size csize Nat.add]. reflexivity. }
        idtac "DOK9c".
         
        assert (JJN : forall (mm : mem) A Bq cs ds0 n, rw_cells psegsUS mm A cs -> Z.of_nat (cells_size cs) = n ->
                        Bq = A + n -> rw_cells psegsUS mm Bq ds0 -> rw_cells psegsUS mm A (cs ++ ds0)).
        { intros mm A Bq cs ds0 n H1 En E H2.
          apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsUS mm A cs ds0)).
          split; [exact H1| rewrite En, <- E; exact H2]. }
        assert (JEC : gz_cells g2 pa ma aa ob nx st0 jk hw ef rs fn 0 no ao pad1 pad2 zr1' zr2'
                      = [c4 (gz_have g); CB 4 pad1] ++ [C8 (wz ob)] ++ [c8 (gz_pos g); c4 (gz_mode g); c4 (gz_fd g); c8 pa]
                        ++ [C4 (wz W)] ++ [c4 (gz_want g)] ++ [C8 (wz aa)] ++ [C8 (wz ob)]
                        ++ [c4 (gz_direct g); c4 jk; c4 hw; c4 (gz_again g); c8 st0; c4 ef; c4 (gz_past g);
                            c4 (gz_level g); c4 (gz_strategy g); c4 (gz_reset g); c4 (gz_finish g); c8 (gz_skip g);
                            c4 (gz_err g); CB 4 pad2; c8 ma]
                        ++ [C8 (wz 0)] ++ [c4 (gz_avail_in g)] ++ [CB 12 zr1'] ++ [C8 (wz ob)] ++ [C4 (wz W)]
                        ++ [CB 76 zr2']).
        { unfold g2, gz_cells, pick, gz_next_live, gz_bufs, gz_rd, gz_has_def, gz_ptr_val.
          cbn [gz_set_next gz_set_next_out gz_set_avail_out gz_set_size gz_set_next_in gz_set_strm gz_set_out gz_set_in
               gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start gz_eof
               gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_next_in gz_avail_in gz_next_out
               gz_avail_out gz_strm app].
          rewrite WMD, AV0, DZ, JW0, !Z.add_0_r. reflexivity. }
        assert (JHc : rw_cells psegsUS mF p (gz_cells g2 pa ma aa ob nx st0 jk hw ef rs fn 0 no ao pad1 pad2 zr1' zr2')).
        { rewrite JEC.
          apply (JJN mF p (p + 8) _ _ 8); [exact JQ1| reflexivity| clear; lia|].
          apply (JJN mF (p + 8) (p + 16) _ _ 8); [exact C8o| reflexivity| clear; lia|].
          apply (JJN mF (p + 16) (p + 40) _ _ 24); [exact JQ3| reflexivity| clear; lia|].
          apply (JJN mF (p + 40) (p + 44) _ _ 4); [exact JQ4| reflexivity| clear; lia|].
          apply (JJN mF (p + 44) (p + 48) _ _ 4); [exact JQ5| reflexivity| clear; lia|].
          apply (JJN mF (p + 48) (p + 56) _ _ 8); [exact JQ6| reflexivity| clear; lia|].
          apply (JJN mF (p + 56) (p + 64) _ _ 8); [exact JQ7| reflexivity| clear; lia|].
          apply (JJN mF (p + 64) (p + 136) _ _ 72); [exact JQ8| reflexivity| clear; lia|].
          apply (JJN mF (p + 136) (p + 144) _ _ 8); [exact JQ9| reflexivity| clear; lia|].
          apply (JJN mF (p + 144) (p + 148) _ _ 4); [exact JQ10| reflexivity| clear; lia|].
          apply (JJN mF (p + 148) (p + 160) _ _ 12); [exact JQ11| reflexivity| clear; lia|].
          apply (JJN mF (p + 160) (p + 168) _ _ 8); [exact C160o| reflexivity| clear; lia|].
          apply (JJN mF (p + 168) (p + 172) _ _ 4); [exact C168w| reflexivity| clear; lia| exact JQ14]. }
        idtac "DOK9d".
         
        assert (JDND : List.NoDup (gz_def_blks ds)).
        { clear - DREP.
          destruct DREP as (HA & ds' & DQ & (S & pp & gh & SA) & _).
          rewrite <- (GzReadFrameHU.grfh_deq_def_blks ds ds' DQ).
          destruct SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DSZ & _ & _ & _ & _ & _ & DBK & _ & DAP & _).
          destruct DSZ as (WB & HB & EW & _ & EH & _ & _ & ELB & _ & AW & AP & AH' & AB & _).
          destruct DBK as ((k0 & L0 & P0 & _) & (bw & Ew & k1 & L1' & P1 & _) & (bp & Ep & k2 & L2' & P2 & _)
                           & (bh & Eh & k3 & L3' & P3 & _) & (bb & Eb & k4 & L4' & P4 & _) & _).
          destruct DAP as (_ & F1 & F2 & F3 & F4 & _).
          apply Forall_cons_iff in F1 as (D01 & F1). apply Forall_cons_iff in F1 as (D02 & F1).
          apply Forall_cons_iff in F1 as (D03 & F1). apply Forall_cons_iff in F1 as (D04 & _).
          apply Forall_cons_iff in F2 as (D12 & F2). apply Forall_cons_iff in F2 as (D13 & F2).
          apply Forall_cons_iff in F2 as (D14 & _).
          apply Forall_cons_iff in F3 as (D23 & F3). apply Forall_cons_iff in F3 as (D24 & _).
          apply Forall_cons_iff in F4 as (D34 & _).
          cbv beta in D01, D02, D03, D04, D12, D13, D14, D23, D24, D34.
          cbn [fst snd] in D01, D02, D03, D04, D12, D13, D14, D23, D24, D34.
          assert (Q0 : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DS6u.ds6u_SIZE) by (vm_compute; reflexivity).
          assert (PW : 0 < 2 ^ DeflateState.ds_w_bits ds') by (apply Z.pow_pos_nonneg; clear - WB; lia).
          assert (PH : 0 < 2 ^ DeflateState.ds_hash_bits ds') by (apply Z.pow_pos_nonneg; clear - HB; lia).
          assert (PL : 0 < 2 ^ (DeflateState.ds_hash_bits ds' - 1)) by (apply Z.pow_pos_nonneg; clear - HB; lia).
          assert (Q1 : 0 < ZIface.arr_len (DeflateState.ds_window ds')) by (clear - AW EW PW; lia).
          assert (Q2 : 0 < 2 * ZIface.arr_len (DeflateState.ds_prev ds')) by (clear - AP EW PW; lia).
          assert (Q3 : 0 < 2 * ZIface.arr_len (DeflateState.ds_head ds')) by (clear - AH' EH PH; lia).
          assert (Q4 : 0 < ZIface.arr_len (DeflateState.ds_pending_buf ds')) by (clear - AB ELB PL; lia).
          assert (N01 : S <> DSLayout.p_window pp) by (clear - D01 Q0 Q1; lia).
          assert (N02 : S <> DSLayout.p_prev pp) by (clear - D02 Q0 Q2; lia).
          assert (N03 : S <> DSLayout.p_head pp) by (clear - D03 Q0 Q3; lia).
          assert (N04 : S <> DSLayout.p_pending_buf pp) by (clear - D04 Q0 Q4; lia).
          assert (N12 : DSLayout.p_window pp <> DSLayout.p_prev pp) by (clear - D12 Q1 Q2; lia).
          assert (N13 : DSLayout.p_window pp <> DSLayout.p_head pp) by (clear - D13 Q1 Q3; lia).
          assert (N14 : DSLayout.p_window pp <> DSLayout.p_pending_buf pp) by (clear - D14 Q1 Q4; lia).
          assert (N23 : DSLayout.p_prev pp <> DSLayout.p_head pp) by (clear - D23 Q2 Q3; lia).
          assert (N24 : DSLayout.p_prev pp <> DSLayout.p_pending_buf pp) by (clear - D24 Q2 Q4; lia).
          assert (N34 : DSLayout.p_head pp <> DSLayout.p_pending_buf pp) by (clear - D34 Q3 Q4; lia).
          assert (KNE : forall (h : Z) b1 b2 k1' k2' a1 a2, LibBlkMap.bmap (DState.d_blocks d3) LBL6 b1 = Some k1' ->
                          LibBlkMap.bmap (DState.d_blocks d3) LBL6 b2 = Some k2' -> a1 = blk_addr k1' + h ->
                          a2 = blk_addr k2' + h -> a1 <> a2 -> b1 = b2 -> False).
          { intros h b1 b2 k1' k2' a1 a2 H1 H2 E1' E2' NA Ebq. rewrite Ebq, H2 in H1. injection H1 as <-.
            apply NA. rewrite E1', E2'. reflexivity. }
          unfold gz_def_blks. rewrite Ew, Ep, Eh, Eb. cbn [gz_oblk app].
          repeat constructor; cbn [In]; intros Hin; repeat destruct Hin as [Hin|Hin]; try contradiction;
            match goal with
            | Hin : ?b2 = ?b1 |- False =>
                match goal with
                | La : LibBlkMap.bmap _ _ b1 = Some ?ka, Lb : LibBlkMap.bmap _ _ b2 = Some ?kb,
                  Pa : ?pa = blk_addr ?ka + ?h, Pb : ?pb = blk_addr ?kb + ?h |- _ =>
                    exact (KNE h b1 b2 ka kb pa pb La Lb Pa Pb
                             ltac:(first [assumption | apply not_eq_sym; assumption]) (eq_sym Hin))
                end
            end. }
        idtac "DOK9e".
         
        pose proof HHEAP as (JHNDg & JHINg & _).
        assert (JBG : gz_blks g = [gz_self g; gz_path_blk g] ++ match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end).
        { unfold gz_blks. rewrite IN0, OUT0, STR0. cbn [app gz_strm_blks]. rewrite app_nil_r. reflexivity. }
        assert (JBL : gz_blks g2 = [gz_self g; gz_path_blk g; bi; bo]
                                   ++ match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end ++ gz_def_blks ds).
        { unfold g2, gz_blks. cbn [gz_set_next gz_set_next_out gz_set_avail_out gz_set_size gz_set_next_in gz_set_strm
                                   gz_set_out gz_set_in gz_self gz_path_blk gz_in gz_out gz_msg gz_strm gz_strm_blks app].
          reflexivity. }
        assert (JOK : forall x, In x (gz_blks g) -> Z.of_N x < DState.d_alloc_n d).
        { intros x Hx. destruct (JHINg x Hx) as (k0 & Hk0 & _). exact (JOLD x k0 Hk0). }
        assert (JDK : forall x, In x (gz_def_blks ds) -> DState.d_alloc_n d + 2 <= Z.of_N x).
        { intros x Hx. destruct (DBL x Hx) as ((Lo & _) & _). rewrite EA2, EA1 in Lo. clear - Lo. lia. }
        assert (JND2 : List.NoDup (gz_blks g2)).
        { rewrite JBL.
          assert (NDAPP : forall (l1 l2 : list N), List.NoDup l1 -> List.NoDup l2 ->
                            (forall x, In x l1 -> In x l2 -> False) -> List.NoDup (l1 ++ l2)).
          { clear. intros l1. induction l1 as [|y l1 IH]; intros l2 H1 H2 H3; [exact H2|].
            apply NoDup_cons_iff in H1. destruct H1 as (N1 & N2). cbn [app]. constructor.
            - intros Hin. apply in_app_or in Hin.
              destruct Hin as [Hin|Hin]; [exact (N1 Hin)| exact (H3 y (or_introl eq_refl) Hin)].
            - apply IH; [exact N2| exact H2|]. intros x Hx1 Hx2. exact (H3 x (or_intror Hx1) Hx2). }
          pose proof (proj1 (stdpp.base.NoDup_ListNoDup _) JHNDg) as NDg. rewrite JBG in NDg.
          assert (PM : Permutation ([gz_self g; gz_path_blk g; bi; bo]
                                      ++ match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end ++ gz_def_blks ds)
                         (([gz_self g; gz_path_blk g] ++ match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end)
                          ++ (bi :: bo :: gz_def_blks ds))).
          { cbn [app]. apply perm_skip. apply perm_skip.
            eapply perm_trans; [apply perm_skip; apply Permutation_middle| apply Permutation_middle]. }
          apply (Permutation_NoDup (Permutation_sym PM)).
          apply NDAPP; [exact NDg| |].
          - constructor; [| constructor; [| exact JDND]].
            + intros [E|E]; [exact (JBNE (eq_sym E))|]. pose proof (JDK bi E) as Lb. rewrite JZi in Lb. clear - Lb. lia.
            + intros E. pose proof (JDK bo E) as Lb. rewrite JZo in Lb. clear - Lb. lia.
          - intros x Hx1 Hx2. rewrite <- JBG in Hx1. pose proof (JOK x Hx1) as Lx.
            destruct Hx2 as [E|[E|Hd]].
            + rewrite <- E, JZi in Lx. clear - Lx. lia.
            + rewrite <- E, JZo in Lx. clear - Lx. lia.
            + pose proof (JDK x Hd) as Lb. clear - Lx Lb. lia. }
        assert (JPOS : forall b k0, In b (gz_blks g) -> LibBlkMap.bmap (DState.d_blocks d) LBL b = Some k0 -> 0 < blk_size k0).
        { intros b k0 Hb Hk0. destruct Hrest as (PB0 & _ & MO & _).
          rewrite JBG in Hb. destruct Hb as [<-|[<-|Hb]].
          - rewrite Lkh in Hk0. injection Hk0 as <-. clear - Skh. lia.
          - destruct PB0 as (k1 & Hk1 & _ & S1). rewrite Hk1 in Hk0. injection Hk0 as <-. clear - S1. lia.
          - unfold msg_ok in MO. destruct (gz_msg g) as [|b1 s1m]; cbn [In] in Hb; [destruct Hb|].
            destruct Hb as [<-|[]]. destruct MO as (_ & (k1 & Hk1 & _ & S1) & _).
            rewrite Hk1 in Hk0. injection Hk0 as <-. clear - S1. lia. }
        assert (JOL6 : forall b, In b (gz_blks g) -> exists k0, LibBlkMap.bmap (DState.d_blocks d3) LBL6 b = Some k0
                          /\ In k0 LBL6 /\ LibBlkMap.bmap (DState.d_blocks d) LBL b = Some k0).
        { intros b Hb. destruct (JHINg b Hb) as (k0 & Hk0 & _). destruct (JK0 b k0 Hk0 (JPOS b k0 Hb Hk0)) as (H1 & H2).
          exists k0. split; [exact H1| split; [exact H2| exact Hk0]]. }
        assert (JIB : forall b a n, In b (gz_owned g) -> blk_is (LibBlkMap.bmap (DState.d_blocks d) LBL) b a n ->
                        forall x, a <= x < a + n -> GC.gz_in_blks (LB ++ LBL) x /\ ~ (p <= x < p + 248)).
        { intros b a n Hown (k0 & Hk & Ea & Hn) x Hx. split.
          - exists k0. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Hk)| clear - Ea Hn Hx; lia].
          - destruct (HAP b k0 Hown Hk) as [H|H]; clear - H Ea Hn Hx; lia. }
        idtac "DOK9f".
         
        assert (JLSi : length (GzWrite_m.fresh_bytes fi (2 * W)) = Z.to_nat (2 * W)).
        { pose proof (GzWriteRunPf.zlen_fresh fi (2 * W) ltac:(clear - W2; lia)) as Z1. unfold GzWrite_m.zlen in Z1.
          clear - Z1. lia. }
        assert (JLSo : length (GzWrite_m.fresh_bytes fo W) = Z.to_nat W).
        { pose proof (GzWriteRunPf.zlen_fresh fo W ltac:(clear - W2; lia)) as Z1. unfold GzWrite_m.zlen in Z1.
          clear - Z1. lia. }
        assert (JCB2F : rw_cells psegsUS mF aa [CB (Z.to_nat (2 * W)) junk]).
        { assert (Kr : forall a, aa <= a < aa + 2 * W -> 0 <= a < 2 ^ 64 /\ ~ (p <= a < p + 248)).
          { intros a Ha. rewrite EKS in KA1. clear - Ha KA0 KA1 JAPk AH. lia. }
          assert (JCm3 : rw_cells psegsUS m3 aa [CB (Z.to_nat (2 * W)) junk]).
          { apply (rw_cells_agree psegsUS m2 m3 _ _ CB2 WM3). intros a Ha.
            cbn [cells_size csize] in Ha. rewrite Nat.add_0_r, Z2Nat.id in Ha by (clear - W2; lia).
            destruct (Kr a Ha) as (H0 & H1). apply MU3. cbn [outside]. rewrite Mem.wa_unsigned by exact H0.
            repeat split; try exact I; intros Hw; apply H1; clear - Hw; lia. }
          assert (JCm4 : rw_cells psegsUS m4 aa [CB (Z.to_nat (2 * W)) junk]).
          { eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
              (GZ_RPRES_BLK := CC.gzc_rpres_blkU); [exact CPm| exact JRH3| exact HTP| | exact JCm3].
            intros a Ha. cbn [cells_size csize] in Ha. rewrite Nat.add_0_r, Z2Nat.id in Ha by (clear - W2; lia).
            split; [| intros []]. exists k.
            split; [apply in_or_app; right; left; reflexivity| rewrite EKA, EKS; clear - Ha; lia]. }
          assert (JCm5 : rw_cells psegsUS m5 aa [CB (Z.to_nat (2 * W)) junk]).
          { apply (rw_cells_agree psegsUS m4 m5 _ _ JCm4 WM5). intros a Ha.
            cbn [cells_size csize] in Ha. rewrite Nat.add_0_r, Z2Nat.id in Ha by (clear - W2; lia).
            destruct (Kr a Ha) as (H0 & H1). apply MU5. cbn [outside]. rewrite Mem.wa_unsigned by exact H0.
            repeat split; try exact I; intros Hw; apply H1; clear - Hw; lia. }
          assert (JCm6 : rw_cells psegsUS m6 aa [CB (Z.to_nat (2 * W)) junk]).
          { eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
              (GZ_RPRES_BLK := CC.gzc_rpres_blkU); [exact CP6d| exact RH5| exact HTP| | exact JCm5].
            intros a Ha. cbn [cells_size csize] in Ha. rewrite Nat.add_0_r, Z2Nat.id in Ha by (clear - W2; lia).
            destruct (Kr a Ha) as (H0 & H1). split.
            - exists k. split; [apply in_or_app; right; right; left; reflexivity| rewrite EKA, EKS; clear - Ha; lia].
            - unfold GzDeflInitCalleeS.gzdi_win. intros Hw. apply H1. clear - Hw. lia. }
          apply JK6; [| exact JCm6]. intros a Ha. cbn [cells_size csize] in Ha.
          rewrite Nat.add_0_r, Z2Nat.id in Ha by (clear - W2; lia).
          destruct (Kr a Ha) as (H0 & H1). split; [exact H0|]. clear - H1. repeat split; intros Hw; apply H1; lia. }
        assert (JCBoF : rw_cells psegsUS mF ob [CB (Z.to_nat W) junkb]).
        { assert (Kr : forall a, ob <= a < ob + W -> 0 <= a < 2 ^ 64 /\ ~ (p <= a < p + 248)).
          { intros a Ha. rewrite EKSb in KB1. clear - Ha KB0 KB1 JAPb AH. lia. }
          assert (JCm5 : rw_cells psegsUS m5 ob [CB (Z.to_nat W) junkb]).
          { apply (rw_cells_agree psegsUS m4 m5 _ _ CBo WM5). intros a Ha.
            cbn [cells_size csize] in Ha. rewrite Nat.add_0_r, Z2Nat.id in Ha by (clear - W2; lia).
            destruct (Kr a Ha) as (H0 & H1). apply MU5. cbn [outside]. rewrite Mem.wa_unsigned by exact H0.
            repeat split; try exact I; intros Hw; apply H1; clear - Hw; lia. }
          assert (JCm6 : rw_cells psegsUS m6 ob [CB (Z.to_nat W) junkb]).
          { eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
              (GZ_RPRES_BLK := CC.gzc_rpres_blkU); [exact CP6d| exact RH5| exact HTP| | exact JCm5].
            intros a Ha. cbn [cells_size csize] in Ha. rewrite Nat.add_0_r, Z2Nat.id in Ha by (clear - W2; lia).
            destruct (Kr a Ha) as (H0 & H1). split.
            - exists kb. split; [apply in_or_app; right; left; reflexivity| rewrite EKAb, EKSb; clear - Ha; lia].
            - unfold GzDeflInitCalleeS.gzdi_win. intros Hw. apply H1. clear - Hw. lia. }
          apply JK6; [| exact JCm6]. intros a Ha. cbn [cells_size csize] in Ha.
          rewrite Nat.add_0_r, Z2Nat.id in Ha by (clear - W2; lia).
          destruct (Kr a Ha) as (H0 & H1). split; [exact H0|]. clear - H1. repeat split; intros Hw; apply H1; lia. }
        assert (JDREPF : GzRepsC.gz_defrepC mF (LibBlkMap.bmap (DState.d_blocks d3) LBL6) (p + 136) (ZIface.zr_strm zr) ds).
        { apply (GzReadFrameHU.gz_defrepC_heap_frame m6 mF _ _ (p + 136) (ZIface.zr_strm zr) ds DREP).
          - intros b _. reflexivity.
          - exact JWM.
          - intros a [HK|(b & k0 & Hb & Hk0 & Hr)].
            + unfold gz_zs_kept in HK. apply JAG; clear - HK PB AH; lia.
            + assert (NE : b <> gz_self g).
              { intros E. pose proof (JDK b Hb) as Lb. rewrite E in Lb. clear - Lb JSo. lia. }
              pose proof (JAP b k0 Hk0 NE) as Ap. destruct (JRG k0 (LibBlkMap.bmap_In _ _ _ _ Hk0)) as (Rg0 & Rg1).
              apply JAG; clear - Hr Ap Rg0 Rg1 PB AH; lia. }
        idtac "DOK9g".
         
        unfold GW.gz_whandle.
        split; [exact WMD|]. split; [| split; [exact HHV| split]].
        *  
          exists pa, ma, aa, ob, nx, st0, jk, hw, ef, rs, fn, 0, no, ao, pad1, pad2, zr1', zr2'.
          split; [exists kh; split; [exact JL6s| split; [exact Akh| clear - Skh; lia]]|].
          split; [exact JHc|]. split; [exact L1|]. split; [exact L2|]. split; [exact JL3|]. split; [exact JL4|].
          split.
          { destruct HRG as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17
                             & R18 & R19 & R20 & R21 & (Rb1 & Rb2 & Rb3 & Rb4) & RPB).
            pose proof (conj Rb1 (conj Rb2 (conj (GzWriteRunPf.byte_list_fresh fi (2 * W))
                                                  (GzWriteRunPf.byte_list_fresh fo W)))) as JBY.
            exact (conj R1 (conj R2 (conj R3 (conj R4 (conj RWT (conj R6 (conj R7 (conj R8 (conj R9 (conj R10
                     (conj R11 (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj R19 (conj R20
                     (conj RWT (conj JBY RPB)))))))))) )))))))))) )). }
          split.
          { idtac "DOK9h".
            destruct Hrest as (PB0 & PC & MO & _ & _).
            pose proof PB0 as (kp & Lkp & Akp & Skp).
            assert (Ipath : In (gz_path_blk g) (gz_owned g))
              by (unfold gz_owned; rewrite JBG; cbn [tl app]; left; reflexivity).
            split.
            { exists kp. split; [exact (proj1 (JK0 _ kp Lkp ltac:(clear - Skp; lia)))|]. split; [exact Akp| exact Skp]. }
            split.
            { change (rw_cells psegsUS mF pa [CB (length (gz_path g) + 1) (zbytes (gz_path g ++ [0]))]).
              apply JK0F; [| exact PC]. intros a Ha. cbn [cells_size csize] in Ha.
              destruct (JIB _ _ _ Ipath PB0 a ltac:(clear - Ha; lia)) as (H1 & H2). split; [exact H1| left; exact H2]. }
            split.
            { change (msg_ok psegsUS mF (LibBlkMap.bmap (DState.d_blocks d3) LBL6) g ma).
              unfold msg_ok in MO |- *. destruct (gz_msg g) as [|bm sm] eqn:EMS; [exact MO|].
              destruct MO as (E & BI & C).
              assert (Im : In bm (gz_owned g))
                by (unfold gz_owned; rewrite JBG; try rewrite EMS; cbn [tl app]; right; left; reflexivity).
              pose proof BI as (km & Lkm & Akm & Skm).
              split; [exact E|]. split.
              - exists km. split; [exact (proj1 (JK0 _ km Lkm ltac:(clear - Skm; lia)))|]. split; [exact Akm| exact Skm].
              - apply JK0F; [| exact C]. intros a Ha. cbn [cells_size csize] in Ha.
                destruct (JIB _ _ _ Im BI a ltac:(clear - Ha; lia)) as (H1 & H2). split; [exact H1| left; exact H2]. }
            split.
            { intros _. idtac "DOK9i".
              replace (fst (gz_in_live g2)) with 0 by reflexivity. replace (snd (gz_in_live g2)) with 0 by reflexivity.
              replace (fst (gz_out_live g2)) with 0
                by (unfold g2, gz_out_live; cbn [gz_set_next gz_set_next_out gz_set_avail_out gz_set_size gz_set_next_in
                      gz_set_strm gz_set_out gz_set_in gz_mode gz_strm gz_next_out gz_next fst snd]; rewrite WMD; reflexivity).
              replace (snd (gz_out_live g2)) with 0
                by (unfold g2, gz_out_live; cbn [gz_set_next gz_set_next_out gz_set_avail_out gz_set_size gz_set_next_in
                      gz_set_strm gz_set_out gz_set_in gz_mode gz_strm gz_next_out gz_next fst snd]; rewrite WMD; reflexivity).
              split.
              - change (buf_ok psegsUS mF (LibBlkMap.bmap (DState.d_blocks d3) LBL6)
                          (Some (bi, GzWrite_m.fresh_bytes fi (2 * W))) aa 0 0).
                unfold buf_ok. split.
                + exists k. split; [exact JL6i|]. split; [exact EKA| rewrite EKS, JLSi; clear - W2; lia].
                + split; [clear; lia|]. split; [clear; lia|]. exists [], junk. rewrite JLSi.
                  replace (Z.to_nat (2 * W) - Z.to_nat 0)%nat with (Z.to_nat (2 * W)) by (clear; lia).
                  exact (gzi_cb00 mF aa _ JCB2F).
              - change (buf_ok psegsUS mF (LibBlkMap.bmap (DState.d_blocks d3) LBL6)
                          (Some (bo, GzWrite_m.fresh_bytes fo W)) ob 0 0).
                unfold buf_ok. split.
                + exists kb. split; [exact JL6o|]. split; [exact EKAb| rewrite EKSb, JLSo; clear - W2; lia].
                + split; [clear; lia|]. split; [clear; lia|]. exists [], junkb. rewrite JLSo.
                  replace (Z.to_nat W - Z.to_nat 0)%nat with (Z.to_nat W) by (clear; lia).
                  exact (gzi_cb00 mF ob _ JCBoF). }
            unfold gz_strm_ok, g2. cbn [gz_set_next gz_set_next_out gz_set_avail_out gz_set_size gz_set_next_in gz_set_strm
                                         gz_strm].
            split; [exact JDREPF| exact DSK]. }
          split; [intros HB'; exfalso; change (negb (W =? 0) = false) in HB'; rewrite JW0 in HB'; discriminate HB'|].
          split; [right; exact WMD|].
          intros b k0 Hown Hk0. apply (JAP b k0 Hk0). intros E.
          pose proof JND2 as N2. rewrite JBL in N2. cbn [app] in N2. apply NoDup_cons_iff in N2. destruct N2 as (NI & _).
          apply NI. unfold gz_owned in Hown. rewrite JBL in Hown. cbn [tl app] in Hown. rewrite <- E. exact Hown.
        *  
          idtac "DOK9j".
          split.
          -- split; [| split].
             ++ unfold GzWrite_m.gz_wok.
                split; [exact WMD|]. split; [exact W2|]. split; [exact W8|]. split; [exact WDR|]. split; [exact WSK|].
                split; [exact WAG|]. split; [exact WRS|]. split; [exact WFN|].
                split; [intros H; exfalso; change (W = 0) in H; clear - H W2; lia|].
                intros _. split; [reflexivity|].
                split; [exists bi, (GzWrite_m.fresh_bytes fi (2 * W)); split; [reflexivity|];
                        split; [change (GzWrite_m.zlen (GzWrite_m.fresh_bytes fi (2 * W)) = 2 * W);
                                apply GzWriteRunPf.zlen_fresh; clear - W2; lia| apply GzWriteRunPf.byte_list_fresh]|].
                split; [left; split; [exact AV0| left; reflexivity]|].
                split; [intros H; exfalso; change (gz_direct g = 1) in H; rewrite DZ in H; discriminate H|].
                intros _. exists bo, (GzWrite_m.fresh_bytes fo W), (ZIface.zr_strm zr), ds, 0.
                split; [reflexivity|].
                split; [change (GzWrite_m.zlen (GzWrite_m.fresh_bytes fo W) = W); apply GzWriteRunPf.zlen_fresh;
                        clear - W2; lia|].
                split; [apply GzWriteRunPf.byte_list_fresh|]. split; [reflexivity|]. split; [exact GH|].
                split; [exact EWi|]. split; [exact ELi|]. split; [exact HD|]. split; [reflexivity|].
                split; [change (0 <= 0); clear; lia|]. split; [change (0 <= 0); clear; lia|].
                split; [change (0 <= W); clear - W2; lia|]. change (W = W - 0). clear; lia.
             ++ exact XA.
             ++ split; [intros z0 ds0 H; change (GzDef (ZIface.zr_strm zr) ds = GzDef z0 ds0) in H; injection H as <- <-;
                        split; [exact CK| exact DV]| exact XC].
          -- intros _. exists bi, (GzWrite_m.fresh_bytes fi (2 * W)), k. split; [reflexivity|].
             split; [exact JL6i| exact JQ9].
        *  
          idtac "DOK9k".
          split; [| split].
          -- apply (proj2 (stdpp.base.NoDup_ListNoDup _)). exact JND2.
          -- intros b Hb. rewrite JBL in Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb].
             ++ destruct Hb as [<-|[<-|[<-|[<-|[]]]]].
                ** exists kh. split; [exact JL6s| exact IKh].
                ** destruct (JOL6 (gz_path_blk g) ltac:(rewrite JBG; right; left; reflexivity)) as (k0 & H1 & H2 & _).
                   exists k0. split; [exact H1| exact H2].
                ** exists k. split; [exact JL6i| exact JIk].
                ** exists kb. split; [exact JL6o| exact JIkb].
             ++ apply in_app_or in Hb. destruct Hb as [Hb|Hb].
                ** destruct (JOL6 b ltac:(rewrite JBG; apply in_or_app; right; exact Hb)) as (k0 & H1 & H2 & _).
                   exists k0. split; [exact H1| exact H2].
                ** destruct (DBL b Hb) as (_ & k0 & H1 & H2). exists k0. split; [exact H1| exact H2].
          -- intros b1 b2 k1 k2 _ _ H1 H2 E. exact (GzInHeapS.bmap_blk_id_inj _ _ _ _ _ _ JNDL H1 H2 E).
    -  
      destruct RES6 as (RCN & ELBL6 & jt & jw & CJ16 & CJ40). subst LBL6.
      cbv beta iota.
      idtac "DFAIL0".
      assert (SWd3 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d3))) by (rewrite ET6; exact SWd2).
      pose proof CPm as ((MI4 & ST4c & _ & RHm & LR4 & _) & _).
      rewrite unsigned_lit in ST4c by (clear - SPR HATL HLOD DI16 AL; lia).
      pose proof CP6d as ((_ & _ & _ & RH6 & LR6 & _) & _ & ND6 & IDS6).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ kb RHm
                    ltac:(apply in_or_app; right; left; reflexivity)) as (KB0 & _ & _ & KB1 & _).
      rewrite EKAb in KB0, KB1.
      assert (BONE : bo <> bi).
      { rewrite EBo, EB, EA1. intros E. apply Z2N.inj in E; [lia| lia| lia]. }
       
      assert (LKB2 : ZHooksD.blk_lookup bo (DState.d_blocks d2) = Some (blk_id kb, W)).
      { rewrite ED2. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks ZHooksD.blk_lookup].
        rewrite N.eqb_refl. reflexivity. }
      assert (LKB3 : ZHooksD.blk_lookup bo (DState.d_blocks d3) = Some (blk_id kb, W)).
      { destruct (BK6 bo _ LKB2) as [H|H]; [exact H| exfalso].
        exact (H kb ltac:(left; reflexivity) eq_refl (blk_addr kb) ltac:(rewrite EKSb; clear - W2; lia)). }
      assert (BMb2 : CC.gzc_bmapU (DState.d_blocks d2) (kb :: k :: LBL) bo = Some kb).
      { rewrite ED2. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks]. apply gzi_bmap_new. }
      assert (NDL6 : List.NoDup (map blk_id (kb :: k :: LBL))).
      { pose proof (GzBmapLawsInstP.rheap_nodup_U _ _ _ RH6) as ND. rewrite map_app in ND.
        assert (NDR : forall (A : Type) (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l2).
        { intros A l1. induction l1 as [|x l1 IH]; intros l2 H; [exact H|]. inversion H; subst. apply IH. assumption. }
        exact (NDR _ _ _ ND). }
      assert (BMb3 : CC.gzc_bmapU (DState.d_blocks d3) (kb :: k :: LBL) bo = Some kb).
      { apply (LibBlkMapKeep.bmap_keep (DState.d_blocks d2) (kb :: k :: LBL) (DState.d_blocks d3) (kb :: k :: LBL)
                 bo kb LR4 LR6 NDL6 BMb2); [rewrite LKB3, LKB2; reflexivity| left; reflexivity]. }
       
      assert (KBNOT : forall a, GC.gz_in_blks (LB ++ LBL) a -> ~ (blk_addr kb <= a < blk_addr kb + blk_size kb)).
      { intros a (k' & Hk' & Hr) Hk.
        pose proof (GzBmapLawsInstP.rheap_nodup_U _ _ _ RHm) as ND. rewrite map_app in ND. cbn [map] in ND.
        apply List.NoDup_remove_2 in ND.
        assert (NE : blk_id k' <> blk_id kb).
        { intros E. apply ND. rewrite <- E. apply in_app_or in Hk'.
          destruct Hk' as [H|H]; apply in_or_app; [left; apply in_map; exact H| right; right; apply in_map; exact H]. }
        assert (Ik' : In k' (LB ++ kb :: k :: LBL)).
        { apply in_app_or in Hk'. destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; right; right; exact H]. }
        destruct (CC.gzc_rheap_disjU _ _ _ k' kb RHm Ik' ltac:(apply in_or_app; right; left; reflexivity) NE) as [D|D];
          clear - D Hr Hk; lia. }
      assert (KBNL : ~ In kb LBL).
      { intros Ik. pose proof (GzBmapLawsInstP.rheap_nodup_U _ _ _ RHm) as ND. rewrite map_app in ND. cbn [map] in ND.
        apply List.NoDup_remove_2 in ND. apply ND. apply in_or_app. right. right. apply in_map. exact Ik. }
      pose proof CP5b as ((_ & _ & _ & RH5 & _) & _).
      assert (C66 : rw_cells psegsUS m6 (p + 56) [C8 (wz ob)]).
      { eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
          (GZ_RPRES_BLK := CC.gzc_rpres_blkU); [exact CP6d| exact RH5| exact HTP| | exact C56].
        intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 8) with 8 in Ha. split.
        - destruct (IBS a ltac:(clear - Ha; lia)) as (k' & Hk' & Hr). exists k'. split; [| exact Hr]. apply in_app_or in Hk'.
          destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; right; right; exact H].
        - unfold GzDeflInitCalleeS.gzdi_win. clear - Ha. lia. }
      idtac "DFAIL1".
       
      refine (GLS.gzl_seq raw_malloc raw_free psegsUS unit (Z * gzst) ZHooksD.G0
                (fun hk => ZHooksS.gh_free hk bo)
                (fun _ hk => ZIface.sbind (ZHooksS.gh_free hk bi)
                               (fun _ => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                                           (fun g1 => ZIface.sret (-1, g1))))
                d3 0 0 0 0 ((gz_blks g ++ [bi]) ++ [bo]) (fun _ kept => Permutation kept (gz_blks g ++ [bi]))
                (fun _ => gz_blks g ++ [bi]) (fun _ => GzWriteRun.wrel g) s3' _ _ _ SWd3 _ _ _ _ _).
      + eapply GzWriteRunPf.free_perm_runL; [apply Permutation_sym, Permutation_cons_append | intros k0 Pk; exact Pk].
      + intros [] kept3 P3.
        eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g));
          [lia | lia | lia | |].
        * eapply GzWriteRunPf.free_perm_runL; [apply Permutation_sym, Permutation_cons_append | intros k0 Pk; exact Pk].
        * intros [] kept2 P2. apply GzWriteRunPf.init_fail_tail; [lia | lia | exact WW | apply Permutation_sym; exact P2].
      + intros ri.
        repeat (cbv beta iota zeta;
                first [ apply GzRunFacts.gz_lfr_bind; [first [apply GzWriteRunPf.lfr_error_h | apply GzWriteRunPf.lfr_dinit14]
                                                      | intros ?]
                      | GzWriteRunPf.lfr1 ]).
      +  
        idtac "DFAIL2".
        pose (Pf1 := fun ms' : machine_state =>
          ms' = MS (mkR (wz GI_d8) (wz (SP + -16)) gp tp t0' t1' t2' (wz p) s1 (wz ob) a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                  F6 (wz AddrUS.f_free) fc6 None m6 (seg_rom psegsUS)).
        apply (implM_evt psegsUS _ s3' _ Pf1).
        { apply (gi_dfail _ p (ZIface.zr_rc zr) ob m6 F6 fc6 (wz GI_cc) (wz (SP + -16)) gp tp t0' t1' t2' s1
                   a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
                   ltac:(clear - PB; lia) ltac:(clear - PB AH; lia) RC32 ltac:(unfold ZIface.Z_OK in RCN; exact RCN)
                   ltac:(clear - KB0 KB1 AH EKSb W1; lia) C66).
          apply evt_done. reflexivity. }
        intros ms' ->.
        assert (HPRE7 : GC.gz_call_pre psegsUS AddrUS.d_fabsent CC.gzc_RHEAPU CC.gzc_lbl_relU CC.gzc_sched_repU
                          CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U RMalloc_iface.RFREE_STACK 0
                          m6 s3' d3 LB (kb :: k :: LBL) (wz GI_d8) (wz (SP + -16)) tp fc6 lo B).
        { replace (SP + -16) with (SP - 16) by lia_c.
          eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := CC.gzc_prelro_frameU) (GZ_PRELRO_RPRES := CC.gzc_prelro_rpresU)
            (GZ_RAUXV_FRAME := CC.gzc_rauxv_frameU) (GZ_RHEAP_FRAME := CC.gzc_rheap_frameU)
            (GZ_RHEAP_TLS0 := gzi_rheap_tls) (GZ_RPRES_CLIENT := CC.gzc_rpres_clientU)
            (GZ_SCHED_BELOW := CC.gzc_sched_belowU) (GZ_SCHED_FRAME := CC.gzc_sched_frameU)
            (GZ_TLS_CLIENT := CC.gzc_tls_clientU) (TLSB0 := gzi_tls_below) (STACK := GzWriteDSU.GZINIT_DEPTH_U)
            (TICKS := GzWriteDS.GZINIT_TICKS_D) (k := 16).
          - lia.
          - reflexivity.
          - unfold RMalloc_iface.RFREE_STACK; lia.
          - apply Z.leb_le; vm_compute; reflexivity.
          - exact PRE.
          - exact CP6.
          - intros a Ha; apply IBS; unfold GzDeflInitCalleeS.gzdi_win in Ha; clear - Ha; lia.
          - rewrite ES6, ED2, ED1. reflexivity.
          - rewrite EC6, ED2, ED1. reflexivity.
          - rewrite EA2, EA1 in TK6. lia.
          - rewrite EA2, EA1 in TK6. clear - TK6 HANT.
            unfold GzWriteDS.GZINIT_TICKS_D, GzDeflInitCalleeS.GZ_DEFLATEINIT2_TICKS in *. lia.
          - replace (SP - 16) with (SP + -16) by lia_c. exact ST6c.
          - unfold GI_d8. vm_compute. reflexivity. }
        assert (IDLb : GzCloseCalleeS.ids_listed CC.gzc_bmapU d3 (kb :: k :: LBL) [bo]).
        { split; [solve [ apply (proj2 (stdpp.base.NoDup_ListNoDup _)); apply List.NoDup_cons;
                          [intros []| apply List.NoDup_nil]
                        | apply List.NoDup_cons; [intros []| apply List.NoDup_nil] ]|].
          intros b [<-|[]]. split; [rewrite LKB3; discriminate| exists kb; split; [exact BMb3| left; reflexivity]]. }
        assert (A0Kb : bv_unsigned (wz ob) = blk_addr kb)
          by (rewrite unsigned_lit by (clear - KB0 KB1 AH EKSb W1; lia); exact (eq_sym EKAb)).
        exact (GzFreeCalleeSU.free_spec_zSU (wz GI_d8) (wz (SP + -16)) gp tp t0' t1' t2' (wz p) s1 (wz ob)
                 a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F6 fc6 m6 s3' d3 LB
                 (kb :: k :: LBL) bo kb lo B IDLb BMb3 A0Kb HPRE7).
      +  
        idtac "DFAIL3".
        intros [] d4 s4' ms4 (w0 & w1 & w2 & wa0 & wa1 & wa2 & wa3 & wa4 & wa5 & wa6 & wa7 & w3 & w4 & w5 & w6 & F7 & fc7
                              & m7 & LBL7 & EM7 & CPf7 & FPf7 & _).
        subst ms4.
        assert (RPd8 : ret_pc (wz GI_d8) = wz GI_d8).
        { apply ret_pc_even; unfold GI_d8; [split|]; vm_compute; first [discriminate | reflexivity]. }
        rewrite RPd8.
        pose proof CPf7 as ((MI7 & ST7c & _ & RH7 & LR7 & _) & _).
        rewrite unsigned_lit in ST7c by (clear - SPR HATL HLOD DI16 AL; lia).
        assert (FR7 : rw_cells psegsUS m7 (SP + -16) [C8 s0; C8 ra]).
        { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := CC.gzc_rclient_aboveU)
            (GZ_RPRES_CLIENT := CC.gzc_rpres_clientU); [exact CPf7| exact USP16| | exact FR6].
          intros a Ha. replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
          split; [| apply NXF; lia].
          intros (b1 & k1 & [<-|[]] & Lk1 & Hk1).
          rewrite BMb3 in Lk1. injection Lk1 as <-. clear - KB1 Hk1 Ha HATL HLOD DI16 EKAb EKSb. lia. }
        pose proof (stk_of_rw_cells psegsUS m7 (SP + -16) _ FR7) as S7.
        replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in S7 by reflexivity.
        replace (SP + -16 + 16) with SP in S7 by (clear; lia).
        destruct FPf7 as (ED4 & LKD4 & LST4 & BM4).
        assert (ES4 : DState.d_sched32 d4 = DState.d_sched32 d3) by (rewrite ED4; reflexivity).
        assert (EC4 : DState.d_cfg d4 = DState.d_cfg d3) by (rewrite ED4; reflexivity).
        assert (EA4 : DState.d_alloc_n d4 = DState.d_alloc_n d3) by (rewrite ED4; reflexivity).
        assert (ET4 : DState.d_t d4 = DState.d_t d3) by (rewrite ED4; reflexivity).
        match type of CPf7 with GC.gz_call_post _ _ _ _ _ _ _ _ _ _ _ _ ?X _ _ _ _ _ _ _ _ =>
          set (XKb := X) in CPf7 end.
        idtac "DFAIL4".
         
        assert (CP7 : GC.gz_call_post psegsUS AddrUS.d_fabsent CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU
                        CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU sp tp LB LBL
                        (fun a => (((((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False)
                                    \/ ((p + 56 <= a < p + 64) \/ (p + 200 <= a < p + 224)))
                                   \/ GzDeflInitCalleeS.gzdi_win (p + 136) a) \/ XKb a)
                        lo m s4' d4 m7 LBL7 fc7 B).
        { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := CC.gzc_prelro_rpresU)
            (GZ_RAUXV_FRAME := CC.gzc_rauxv_frameU) (GZ_RHEAP_BELOW := CC.gzc_rheap_belowU)
            (GZ_RHEAP_FRAME := CC.gzc_rheap_frameU) (GZ_RPRES_CLIENT := CC.gzc_rpres_clientU)
            (GZ_RPRES_LIST := CC.gzc_rpres_listU) (GZ_RPRES_STK := CC.gzc_rpres_stkU)
            (GZ_RPRES_TRANS := CC.gzc_rpres_transU) (GZ_RPRES_WEAKEN := CC.gzc_rpres_weakenU)
            (GZ_SCHED_BELOW := CC.gzc_sched_belowU) (GZ_SCHED_FRAME := CC.gzc_sched_frameU)
            (GZ_TLS_CLIENT := CC.gzc_tls_clientU) (k := 16) (D := GzWriteDSU.GZINIT_DEPTH_U)
            (TICKS := GzWriteDS.GZINIT_TICKS_D).
          - lia.
          - exact PRE.
          - exact CP6.
          - intros a Ha. apply IBS. unfold GzDeflInitCalleeS.gzdi_win in Ha. clear - Ha. lia.
          - intros i Hi Ha.
            apply (gzi_rheap_tls st (LB ++ LBL) m (bv_unsigned tp - 48 + i) HR
                     (IBS (bv_unsigned tp - 48 + i) ltac:(unfold GzDeflInitCalleeS.gzdi_win in Ha; clear - Ha; lia))).
            rewrite HTP. clear - Hi. lia.
          - rewrite ES6, ED2, ED1. reflexivity.
          - rewrite EC6, ED2, ED1. reflexivity.
          - rewrite EA2, EA1 in TK6. clear - TK6. lia.
          - rewrite EA2, EA1 in TK6. clear - TK6 HANT. unfold GzWriteDS.GZINIT_TICKS_D, GzDeflInitCalleeS.GZ_DEFLATEINIT2_TICKS in *.
            lia.
          - replace (SP - 16) with (SP + -16) by (clear; lia). exact CPf7.
          - replace (SP - 16) with (SP + -16) by (clear; lia). exact S7. }
        assert (CP7c : GC.gz_call_post psegsUS AddrUS.d_fabsent CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU
                         CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU sp tp LB LBL
                         (fun a => ((((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False)
                                    \/ ((p + 56 <= a < p + 64) \/ (p + 200 <= a < p + 224)))
                                   \/ GzDeflInitCalleeS.gzdi_win (p + 136) a)
                         lo m s4' d4 m7 LBL7 fc7 B).
        { eapply GKF.gzk_cpost_clip with (GZ_RPRES_RESTRICT := GzRpresFreshU.gz_rpres_restrictU); [exact CP7| |].
          - intros a [Ha|HK] HC; [exact Ha| exfalso].
            subst XKb. destruct HK as (b1 & k1 & [<-|[]] & Lk1 & Hk1).
            rewrite BMb3 in Lk1. injection Lk1 as <-.
            apply (GzRpresFreshU.gz_rclient_freshU _ (LB ++ LBL) (LB ++ kb :: k :: LBL) m4 SP a RHm).
            + exists kb. split; [apply in_or_app; right; left; reflexivity| exact Hk1].
            + intros HI. exact (KBNOT a HI Hk1).
            + pose proof (CC.gzc_rheap_belowU _ _ _ kb RHm ltac:(apply in_or_app; right; left; reflexivity))
                as (_ & _ & KB). clear - KB Hk1 HATL HLOD DI16. lia.
            + exact HC.
          - intros k0 Hk0. left. apply LST4; [right; right; exact Hk0|].
            intros b [<-|[]] E. rewrite BMb3 in E. injection E as E. subst k0. exact (KBNL Hk0). }
        idtac "DFAIL5".
         
        assert (SWd4 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d4))) by (rewrite ET4; exact SWd3).
        assert (LKI2 : ZHooksD.blk_lookup bi (DState.d_blocks d2) = Some (blk_id k, 2 * W)).
        { rewrite ED2, ED1. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks ZHooksD.blk_lookup].
          destruct (N.eqb_spec bo bi) as [E|_]; [exfalso; exact (BONE E)|]. rewrite N.eqb_refl. reflexivity. }
        assert (LKI3 : ZHooksD.blk_lookup bi (DState.d_blocks d3) = Some (blk_id k, 2 * W)).
        { destruct (BK6 bi _ LKI2) as [H|H]; [exact H| exfalso].
          exact (H k ltac:(right; left; reflexivity) eq_refl (blk_addr k) ltac:(rewrite EKS; clear - W2; lia)). }
        assert (BMi2 : CC.gzc_bmapU (DState.d_blocks d2) (kb :: k :: LBL) bi = Some k).
        { rewrite ED2, ED1. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks].
          rewrite gzi_bmap_old by (intros E; exact (BONE (eq_sym E))). apply gzi_bmap_new. }
        assert (BMi3 : CC.gzc_bmapU (DState.d_blocks d3) (kb :: k :: LBL) bi = Some k).
        { apply (LibBlkMapKeep.bmap_keep (DState.d_blocks d2) (kb :: k :: LBL) (DState.d_blocks d3) (kb :: k :: LBL)
                   bi k LR4 LR6 NDL6 BMi2); [rewrite LKI3, LKI2; reflexivity| right; left; reflexivity]. }
        assert (LKI4 : ZHooksD.blk_lookup bi (DState.d_blocks d4) = Some (blk_id k, 2 * W)).
        { rewrite LKD4. replace (existsb (N.eqb bi) [bo]) with false
            by (cbn [existsb]; destruct (N.eqb_spec bi bo) as [E|_]; [exfalso; exact (BONE (eq_sym E))| reflexivity]).
          exact LKI3. }
        assert (BMi4 : CC.gzc_bmapU (DState.d_blocks d4) LBL7 bi = Some k).
        { apply (BM4 bi k); [intros [E|[]]; exact (BONE E)| exact BMi3]. }
        idtac "DFAIL6".
         
        assert (IN48 : forall a, p + 48 <= a < p + 56 -> GC.gz_in_blks (LB ++ kb :: k :: LBL) a).
        { intros a Ha. destruct (IBS a ltac:(clear - Ha; lia)) as (k' & Hk' & Hr). exists k'. split; [| exact Hr].
          apply in_app_or in Hk'. destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; right; right; exact H]. }
        assert (C4i : rw_cells psegsUS m4 (p + 48) [C8 (wz aa)]).
        { eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
            (GZ_RPRES_BLK := CC.gzc_rpres_blkU); [exact CPm| | exact HTP| | exact C3in].
          - pose proof CP3 as ((_ & _ & _ & RH3 & _) & _). exact RH3.
          - intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 8) with 8 in Ha.
            split; [| intros []]. destruct (IBS a ltac:(clear - Ha; lia)) as (k' & Hk' & Hr). exists k'.
            split; [| exact Hr]. apply in_app_or in Hk'.
            destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; right; exact H]. }
        assert (C5i : rw_cells psegsUS m5 (p + 48) [C8 (wz aa)]).
        { apply (rw_cells_agree psegsUS m4 m5 _ _ C4i WM5). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
          change (Z.of_nat 8) with 8 in Ha.
          apply MU5. cbn [outside]. rewrite Mem.wa_unsigned by (clear - Ha PB AH; lia).
          repeat split; try exact I; intros Hw; clear - Ha Hw; lia. }
        assert (C6i : rw_cells psegsUS m6 (p + 48) [C8 (wz aa)]).
        { eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
            (GZ_RPRES_BLK := CC.gzc_rpres_blkU); [exact CP6d| exact RH5| exact HTP| | exact C5i].
          intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 8) with 8 in Ha.
          split; [exact (IN48 a ltac:(clear - Ha; lia))| unfold GzDeflInitCalleeS.gzdi_win; clear - Ha; lia]. }
        assert (C7i : rw_cells psegsUS m7 (p + 48) [C8 (wz aa)]).
        { eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
            (GZ_RPRES_BLK := CC.gzc_rpres_blkU); [exact CPf7| exact RH6| exact HTP| | exact C6i].
          intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 8) with 8 in Ha.
          split; [exact (IN48 a ltac:(clear - Ha; lia))|].
          intros HX. subst XKb. destruct HX as (b1 & k1 & [<-|[]] & Lk1 & Hk1).
          rewrite BMb3 in Lk1. injection Lk1 as <-. exact (KBNOT a (IBS a ltac:(clear - Ha; lia)) Hk1). }
        idtac "DFAIL7".
         
        refine (GLS.gzl_seq raw_malloc raw_free psegsUS unit (Z * gzst) ZHooksD.G0
                  (fun hk => ZHooksS.gh_free hk bi)
                  (fun _ hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                                 (fun g1 => ZIface.sret (-1, g1)))
                  d4 0 0 1 1 (gz_blks g ++ [bi]) (fun _ kept => Permutation kept (gz_blks g))
                  (fun _ => gz_blks g) (fun _ => GzWriteRun.wrel g) s4' _ _ _ SWd4 _ _ _ _ _).
        * eapply GzWriteRunPf.free_perm_runL; [apply Permutation_sym, Permutation_cons_append | intros k0 Pk; exact Pk].
        * intros [] kept5 _. apply GzWriteRunPf.init_fail_tail; [lia | lia | exact WW | apply Permutation_refl].
        * intros ri.
          repeat (cbv beta iota zeta;
                  first [ apply GzRunFacts.gz_lfr_bind; [first [apply GzWriteRunPf.lfr_error_h | apply GzWriteRunPf.lfr_dinit14]
                                                        | intros ?]
                        | GzWriteRunPf.lfr1 ]).
        *  
          pose (Pf2 := fun ms' : machine_state =>
            ms' = MS (mkR (wz GI_e0) (wz (SP + -16)) gp tp w0 w1 w2 (wz p) s1 (wz aa) wa1 wa2 wa3 wa4 wa5 wa6 wa7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6)
                    F7 (wz AddrUS.f_free) fc7 None m7 (seg_rom psegsUS)).
          apply (implM_evt psegsUS _ s4' _ Pf2).
          { apply (gi_fr1 _ p aa m7 F7 fc7 (wz GI_d8) (wz (SP + -16)) gp tp w0 w1 w2 s1 wa0 wa1 wa2 wa3 wa4 wa5 wa6 wa7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6
                     ltac:(clear - PB; lia) ltac:(clear - PB AH; lia) ltac:(clear - KA0 KA1 EKS AH W1; lia) C7i).
            apply evt_done. reflexivity. }
          intros ms' ->.
          assert (HPRE8 : GC.gz_call_pre psegsUS AddrUS.d_fabsent CC.gzc_RHEAPU CC.gzc_lbl_relU CC.gzc_sched_repU
                            CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U RMalloc_iface.RFREE_STACK 0
                            m7 s4' d4 LB LBL7 (wz GI_e0) (wz (SP + -16)) tp fc7 lo B).
          { replace (SP + -16) with (SP - 16) by (clear; lia).
            eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := CC.gzc_prelro_frameU) (GZ_PRELRO_RPRES := CC.gzc_prelro_rpresU)
              (GZ_RAUXV_FRAME := CC.gzc_rauxv_frameU) (GZ_RHEAP_FRAME := CC.gzc_rheap_frameU)
              (GZ_RHEAP_TLS0 := gzi_rheap_tls) (GZ_RPRES_CLIENT := CC.gzc_rpres_clientU)
              (GZ_SCHED_BELOW := CC.gzc_sched_belowU) (GZ_SCHED_FRAME := CC.gzc_sched_frameU)
              (GZ_TLS_CLIENT := CC.gzc_tls_clientU) (TLSB0 := gzi_tls_below) (STACK := GzWriteDSU.GZINIT_DEPTH_U)
              (TICKS := GzWriteDS.GZINIT_TICKS_D) (k := 16).
            - lia.
            - reflexivity.
            - unfold RMalloc_iface.RFREE_STACK; lia.
            - apply Z.leb_le; vm_compute; reflexivity.
            - exact PRE.
            - exact CP7c.
            - intros a Ha; apply IBS; unfold GzDeflInitCalleeS.gzdi_win in Ha; clear - Ha; lia.
            - rewrite ES4, ES6, ED2, ED1. reflexivity.
            - rewrite EC4, EC6, ED2, ED1. reflexivity.
            - rewrite EA4. rewrite EA2, EA1 in TK6. clear - TK6. lia.
            - rewrite EA4. rewrite EA2, EA1 in TK6. clear - TK6 HANT.
              unfold GzWriteDS.GZINIT_TICKS_D, GzDeflInitCalleeS.GZ_DEFLATEINIT2_TICKS in *. lia.
            - replace (SP - 16) with (SP + -16) by (clear; lia). exact ST7c.
            - unfold GI_e0. vm_compute. reflexivity. }
          assert (IDLi : GzCloseCalleeS.ids_listed CC.gzc_bmapU d4 LBL7 [bi]).
          { split; [solve [ apply (proj2 (stdpp.base.NoDup_ListNoDup _)); apply List.NoDup_cons;
                            [intros []| apply List.NoDup_nil]
                          | apply List.NoDup_cons; [intros []| apply List.NoDup_nil] ]|].
            intros b [<-|[]]. split; [rewrite LKI4; discriminate|].
            exists k. split; [exact BMi4| exact (LibBlkMap.bmap_In _ _ _ _ BMi4)]. }
          assert (A0Ki : bv_unsigned (wz aa) = blk_addr k)
            by (rewrite unsigned_lit by (clear - KA0 KA1 EKS AH W1; lia); exact (eq_sym EKA)).
          exact (GzFreeCalleeSU.free_spec_zSU (wz GI_e0) (wz (SP + -16)) gp tp w0 w1 w2 (wz p) s1 (wz aa)
                   wa1 wa2 wa3 wa4 wa5 wa6 wa7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 F7 fc7 m7 s4' d4 LB
                   LBL7 bi k lo B IDLi BMi4 A0Ki HPRE8).
        *  
          idtac "DFAIL8".
          intros [] d5 s5' ms5 (y0 & y1 & y2 & ya0 & ya1 & ya2 & ya3 & ya4 & ya5 & ya6 & ya7 & y3 & y4 & y5 & y6 & F8 & fc8
                                & m8 & LBL8 & EM8 & CPf8 & FPf8 & _).
          subst ms5.
          assert (RPe0 : ret_pc (wz GI_e0) = wz GI_e0).
          { apply ret_pc_even; unfold GI_e0; [split|]; vm_compute; first [discriminate | reflexivity]. }
          rewrite RPe0.
          pose proof CPf8 as ((MI8 & ST8c & _ & RH8 & _) & _).
          rewrite unsigned_lit in ST8c by (clear - SPR HATL HLOD DI16 AL; lia).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k RHk
                        ltac:(apply in_or_app; right; left; reflexivity)) as (_ & _ & _ & KB1k & _).
          assert (FR8 : rw_cells psegsUS m8 (SP + -16) [C8 s0; C8 ra]).
          { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := CC.gzc_rclient_aboveU)
              (GZ_RPRES_CLIENT := CC.gzc_rpres_clientU); [exact CPf8| exact USP16| | exact FR7].
            intros a Ha. replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
            split; [| apply NXF; lia].
            intros (b1 & k1 & [<-|[]] & Lk1 & Hk1).
            rewrite BMi4 in Lk1. injection Lk1 as <-. clear - KB1k Hk1 Ha HATL HLOD DI16. lia. }
          pose proof (stk_of_rw_cells psegsUS m8 (SP + -16) _ FR8) as S8.
          replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in S8 by reflexivity.
          replace (SP + -16 + 16) with SP in S8 by (clear; lia).
          destruct FPf8 as (ED5 & LKD5 & LST5 & BM5).
          assert (ES5 : DState.d_sched32 d5 = DState.d_sched32 d4) by (rewrite ED5; reflexivity).
          assert (EC5 : DState.d_cfg d5 = DState.d_cfg d4) by (rewrite ED5; reflexivity).
          assert (EA5 : DState.d_alloc_n d5 = DState.d_alloc_n d4) by (rewrite ED5; reflexivity).
          assert (ET5 : DState.d_t d5 = DState.d_t d4) by (rewrite ED5; reflexivity).
          match type of CPf8 with GC.gz_call_post _ _ _ _ _ _ _ _ _ _ _ _ ?X _ _ _ _ _ _ _ _ =>
            set (XKi := X) in CPf8 end.
           
          assert (KNOT : forall a, GC.gz_in_blks (LB ++ LBL) a -> ~ (blk_addr k <= a < blk_addr k + blk_size k)).
          { intros a (k' & Hk' & Hr) Hk.
            pose proof (GzBmapLawsInstP.rheap_nodup_U _ _ _ RHk) as ND. rewrite map_app in ND. cbn [map] in ND.
            apply List.NoDup_remove_2 in ND.
            assert (NE : blk_id k' <> blk_id k).
            { intros E. apply ND. rewrite <- map_app. rewrite <- E. apply in_map. exact Hk'. }
            assert (Ik' : In k' (LB ++ k :: LBL)).
            { apply in_app_or in Hk'. destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; right; exact H]. }
            destruct (CC.gzc_rheap_disjU _ _ _ k' k RHk Ik' ltac:(apply in_or_app; right; left; reflexivity) NE)
              as [D|D]; clear - D Hr Hk; lia. }
          assert (KNL : ~ In k LBL).
          { intros Ik. pose proof (GzBmapLawsInstP.rheap_nodup_U _ _ _ RHk) as ND. rewrite map_app in ND.
            cbn [map] in ND. apply List.NoDup_remove_2 in ND. apply ND. apply in_or_app. right. apply in_map. exact Ik. }
           
          assert (LST8 : forall k0, In k0 LBL -> In k0 LBL8).
          { intros k0 Hk0. apply LST5.
            - apply LST4; [right; right; exact Hk0|].
              intros b [<-|[]] E. rewrite BMb3 in E. injection E as E. subst k0. exact (KBNL Hk0).
            - intros b [<-|[]] E. rewrite BMi4 in E. injection E as E. subst k0. exact (KNL Hk0). }
          idtac "DFAIL9".
           
          assert (CP8 : GC.gz_call_post psegsUS AddrUS.d_fabsent CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU
                          CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU sp tp LB LBL
                          (fun a => (((((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False)
                                      \/ ((p + 56 <= a < p + 64) \/ (p + 200 <= a < p + 224)))
                                     \/ GzDeflInitCalleeS.gzdi_win (p + 136) a) \/ XKi a)
                          lo m s5' d5 m8 LBL8 fc8 B).
          { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := CC.gzc_prelro_rpresU)
              (GZ_RAUXV_FRAME := CC.gzc_rauxv_frameU) (GZ_RHEAP_BELOW := CC.gzc_rheap_belowU)
              (GZ_RHEAP_FRAME := CC.gzc_rheap_frameU) (GZ_RPRES_CLIENT := CC.gzc_rpres_clientU)
              (GZ_RPRES_LIST := CC.gzc_rpres_listU) (GZ_RPRES_STK := CC.gzc_rpres_stkU)
              (GZ_RPRES_TRANS := CC.gzc_rpres_transU) (GZ_RPRES_WEAKEN := CC.gzc_rpres_weakenU)
              (GZ_SCHED_BELOW := CC.gzc_sched_belowU) (GZ_SCHED_FRAME := CC.gzc_sched_frameU)
              (GZ_TLS_CLIENT := CC.gzc_tls_clientU) (k := 16) (D := GzWriteDSU.GZINIT_DEPTH_U)
              (TICKS := GzWriteDS.GZINIT_TICKS_D).
            - lia.
            - exact PRE.
            - exact CP7c.
            - intros a Ha. apply IBS. unfold GzDeflInitCalleeS.gzdi_win in Ha. clear - Ha. lia.
            - intros i Hi Ha.
              apply (gzi_rheap_tls st (LB ++ LBL) m (bv_unsigned tp - 48 + i) HR
                       (IBS (bv_unsigned tp - 48 + i) ltac:(unfold GzDeflInitCalleeS.gzdi_win in Ha; clear - Ha; lia))).
              rewrite HTP. clear - Hi. lia.
            - rewrite ES4, ES6, ED2, ED1. reflexivity.
            - rewrite EC4, EC6, ED2, ED1. reflexivity.
            - rewrite EA4. rewrite EA2, EA1 in TK6. clear - TK6. lia.
            - rewrite EA4. rewrite EA2, EA1 in TK6. clear - TK6 HANT.
              unfold GzWriteDS.GZINIT_TICKS_D, GzDeflInitCalleeS.GZ_DEFLATEINIT2_TICKS in *. lia.
            - replace (SP - 16) with (SP + -16) by (clear; lia). exact CPf8.
            - replace (SP - 16) with (SP + -16) by (clear; lia). exact S8. }
          assert (CP8c : GC.gz_call_post psegsUS AddrUS.d_fabsent CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU
                           CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU sp tp LB LBL
                           (fun a => ((((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False)
                                      \/ ((p + 56 <= a < p + 64) \/ (p + 200 <= a < p + 224)))
                                     \/ GzDeflInitCalleeS.gzdi_win (p + 136) a)
                           lo m s5' d5 m8 LBL8 fc8 B).
          { eapply GKF.gzk_cpost_clip with (GZ_RPRES_RESTRICT := GzRpresFreshU.gz_rpres_restrictU); [exact CP8| |].
            - intros a [Ha|HK] HC; [exact Ha| exfalso].
              subst XKi. destruct HK as (b1 & k1 & [<-|[]] & Lk1 & Hk1).
              rewrite BMi4 in Lk1. injection Lk1 as <-.
              apply (GzRpresFreshU.gz_rclient_freshU _ (LB ++ LBL) (LB ++ k :: LBL) m2 SP a RHk).
              + exists k. split; [apply in_or_app; right; left; reflexivity| exact Hk1].
              + intros HI. exact (KNOT a HI Hk1).
              + pose proof (CC.gzc_rheap_belowU _ _ _ k RHk ltac:(apply in_or_app; right; left; reflexivity))
                  as (_ & _ & KB). clear - KB Hk1 HATL HLOD DI16. lia.
              + exact HC.
            - intros k0 Hk0. left. exact (LST8 k0 Hk0). }
          idtac "DFAIL10".
          pose proof gzi_depths2 as (DE0 & DE16).
          assert (HPRE9 : GC.gz_call_pre psegsUS AddrUS.d_fabsent CC.gzc_RHEAPU CC.gzc_lbl_relU CC.gzc_sched_repU
                            CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U GzWriteDSU.GZERROR_DEPTH_U GzOpenS.GZERROR_TICKS
                            m8 s5' d5 LB LBL8 (wz GI_74) (wz (SP + -16)) tp fc8 lo B).
          { replace (SP + -16) with (SP - 16) by (clear; lia).
            eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := CC.gzc_prelro_frameU) (GZ_PRELRO_RPRES := CC.gzc_prelro_rpresU)
              (GZ_RAUXV_FRAME := CC.gzc_rauxv_frameU) (GZ_RHEAP_FRAME := CC.gzc_rheap_frameU)
              (GZ_RHEAP_TLS0 := gzi_rheap_tls) (GZ_RPRES_CLIENT := CC.gzc_rpres_clientU)
              (GZ_SCHED_BELOW := CC.gzc_sched_belowU) (GZ_SCHED_FRAME := CC.gzc_sched_frameU)
              (GZ_TLS_CLIENT := CC.gzc_tls_clientU) (TLSB0 := gzi_tls_below) (STACK := GzWriteDSU.GZINIT_DEPTH_U)
              (TICKS := GzWriteDS.GZINIT_TICKS_D) (k := 16).
            - lia.
            - reflexivity.
            - exact DE0.
            - exact DE16.
            - exact PRE.
            - exact CP8c.
            - intros a Ha; apply IBS; unfold GzDeflInitCalleeS.gzdi_win in Ha; clear - Ha; lia.
            - rewrite ES5, ES4, ES6, ED2, ED1. reflexivity.
            - rewrite EC5, EC4, EC6, ED2, ED1. reflexivity.
            - rewrite EA5, EA4. rewrite EA2, EA1 in TK6. clear - TK6. lia.
            - rewrite EA5, EA4. rewrite EA2, EA1 in TK6. clear - TK6 HANT.
              unfold GzOpenS.GZERROR_TICKS, GzWriteDS.GZINIT_TICKS_D, GzDeflInitCalleeS.GZ_DEFLATEINIT2_TICKS in *. lia.
            - replace (SP - 16) with (SP + -16) by (clear; lia). exact ST8c.
            - unfold GI_74. vm_compute. reflexivity. }
          idtac "DFAIL11".
           
          assert (K08 : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) ->
                                        GC.gz_in_blks (LB ++ LBL) a
                                        /\ ~ ((((((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False)
                                               \/ ((p + 56 <= a < p + 64) \/ (p + 200 <= a < p + 224)))
                                              \/ GzDeflInitCalleeS.gzdi_win (p + 136) a))) ->
                          rw_cells psegsUS m A cs -> rw_cells psegsUS m8 A cs).
          { intros A cs HI C.
            eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
              (GZ_RPRES_BLK := CC.gzc_rpres_blkU); [exact CP8c| exact HR| exact HTP| | exact C].
            intros a Ha. exact (HI a Ha). }
           
          assert (K78 : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) -> p <= a < p + 248) ->
                          rw_cells psegsUS m7 A cs -> rw_cells psegsUS m8 A cs).
          { intros A cs HI C.
            eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
              (GZ_RPRES_BLK := CC.gzc_rpres_blkU); [exact CPf8| exact RH7| exact HTP| | exact C].
            intros a Ha. pose proof (HI a Ha) as Hp. split.
            - destruct (IBS a Hp) as (k' & Hk' & Hr). exists k'. split; [| exact Hr].
              apply in_app_or in Hk'. destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; apply LST4; [right; right; exact H|]].
              intros b [<-|[]] E. rewrite BMb3 in E. injection E as E. subst k'. exact (KBNL H).
            - intros HX. subst XKi. destruct HX as (b1 & k1 & [<-|[]] & Lk1 & Hk1).
              rewrite BMi4 in Lk1. injection Lk1 as <-. exact (KNOT a (IBS a Hp) Hk1). }
          assert (K67 : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) -> p <= a < p + 248) ->
                          rw_cells psegsUS m6 A cs -> rw_cells psegsUS m7 A cs).
          { intros A cs HI C.
            eapply GK.gzk_keep_blk with (GZ_HEAP_APART_XSYS := CC.gzc_heap_apart_xsysU)
              (GZ_RPRES_BLK := CC.gzc_rpres_blkU); [exact CPf7| exact RH6| exact HTP| | exact C].
            intros a Ha. pose proof (HI a Ha) as Hp. split.
            - destruct (IBS a Hp) as (k' & Hk' & Hr). exists k'. split; [| exact Hr].
              apply in_app_or in Hk'. destruct Hk' as [H|H]; apply in_or_app; [left; exact H| right; right; right; exact H].
            - intros HX. subst XKb. destruct HX as (b1 & k1 & [<-|[]] & Lk1 & Hk1).
              rewrite BMb3 in Lk1. injection Lk1 as <-. exact (KBNOT a (IBS a Hp) Hk1). }
          assert (C8i : rw_cells psegsUS m8 (p + 48) [C8 (wz aa)]).
          { apply K78; [intros a Ha; cbn [cells_size csize Nat.add] in Ha; change (Z.of_nat 8) with 8 in Ha; clear - Ha; lia
                       | exact C7i]. }
          assert (C8o : rw_cells psegsUS m8 (p + 56) [C8 (wz ob)]).
          { apply K78; [intros a Ha; cbn [cells_size csize Nat.add] in Ha; change (Z.of_nat 8) with 8 in Ha; clear - Ha; lia|].
            apply K67; [intros a Ha; cbn [cells_size csize Nat.add] in Ha; change (Z.of_nat 8) with 8 in Ha; clear - Ha; lia
                       | exact C66]. }
          assert (C8t : rw_cells psegsUS m8 (p + 152) [CB 8 jt]).
          { replace (p + 152) with (p + 136 + 16) by (clear; lia).
            apply K78; [intros a Ha; cbn [cells_size csize Nat.add] in Ha; change (Z.of_nat 8) with 8 in Ha; clear - Ha; lia|].
            apply K67; [intros a Ha; cbn [cells_size csize Nat.add] in Ha; change (Z.of_nat 8) with 8 in Ha; clear - Ha; lia
                       | exact CJ16]. }
          assert (C8w : rw_cells psegsUS m8 (p + 176) [CB 72 jw]).
          { replace (p + 176) with (p + 136 + 40) by (clear; lia).
            apply K78; [intros a Ha; cbn [cells_size csize Nat.add] in Ha; change (Z.of_nat 72) with 72 in Ha; clear - Ha; lia|].
            apply K67; [intros a Ha; cbn [cells_size csize Nat.add] in Ha; change (Z.of_nat 72) with 72 in Ha; clear - Ha; lia
                       | exact CJ40]. }
          idtac "DFAIL12".
           
          assert (SUB : forall (mm : mem) A cs i n, rw_cells psegsUS mm A cs ->
                          rw_cells psegsUS mm (A + Z.of_nat (cells_size (firstn i cs))) (firstn n (skipn i cs))).
          { intros mm A cs i n H. rewrite <- (firstn_skipn i cs) in H.
            apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsUS mm A _ _)) in H.
            destruct H as (_ & H). rewrite <- (firstn_skipn n (skipn i cs)) in H.
            apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsUS mm _ _ _)) in H.
            exact (proj1 H). }
          set (Lc := gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
          pose proof (SUB m p Lc 0%nat 9%nat Hc) as E1. cbn [firstn skipn cells_size Nat.add] in E1.
          replace (p + Z.of_nat 0) with p in E1 by (clear; lia).
          pose proof (SUB m p Lc 11%nat 17%nat Hc) as E2.
          replace (Z.of_nat (cells_size (firstn 11 Lc))) with 64 in E2 by reflexivity.
          pose proof (SUB m p Lc 28%nat 1%nat Hc) as E3.
          replace (Z.of_nat (cells_size (firstn 28 Lc))) with 148 in E3 by reflexivity.
          pose proof (SUB m p Lc 29%nat 2%nat Hc) as E4.
          replace (Z.of_nat (cells_size (firstn 29 Lc))) with 160 in E4 by reflexivity.
          pose proof (SUB m p Lc 31%nat 1%nat Hc) as E5.
          replace (Z.of_nat (cells_size (firstn 31 Lc))) with 172 in E5 by reflexivity.
          change (firstn 1 (skipn 28 Lc)) with [CB 12 zr1] in E3.
          change (firstn 1 (skipn 31 Lc)) with [CB 76 zr2] in E5.
           
          assert (E3s : rw_cells psegsUS m (p + 148) [CB 4 (firstn 4 zr1); CB 8 (skipn 4 zr1)]).
          { refine (gzi_same_bytes m (p + 148) _ _ _ _ _ E3).
            - cbn [cells_wf cell_wf]. rewrite firstn_length_le by (clear - L3; lia). rewrite length_skipn, L3. cbn.
              repeat split.
            - cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite firstn_skipn. reflexivity.
            - reflexivity. }
          assert (E5s : rw_cells psegsUS m (p + 172) [CB 4 (firstn 4 zr2); CB 72 (skipn 4 zr2)]).
          { refine (gzi_same_bytes m (p + 172) _ _ _ _ _ E5).
            - cbn [cells_wf cell_wf]. rewrite firstn_length_le by (clear - L4; lia). rewrite length_skipn, L4. cbn.
              repeat split.
            - cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite firstn_skipn. reflexivity.
            - reflexivity. }
          change [CB 4 (firstn 4 zr1); CB 8 (skipn 4 zr1)] with ([] ++ CB 4 (firstn 4 zr1) :: [CB 8 (skipn 4 zr1)]) in E3s.
          destruct (GK.gzk_cells_split psegsUS m (p + 148) [] (CB 4 (firstn 4 zr1)) _ E3s) as (_ & E3h & _).
          change [CB 4 (firstn 4 zr2); CB 72 (skipn 4 zr2)] with ([] ++ CB 4 (firstn 4 zr2) :: [CB 72 (skipn 4 zr2)]) in E5s.
          destruct (GK.gzk_cells_split psegsUS m (p + 172) [] (CB 4 (firstn 4 zr2)) _ E5s) as (_ & E5h & _).
          cbn [cells_size Nat.add] in E3h, E5h. replace (p + 148 + Z.of_nat 0) with (p + 148) in E3h by (clear; lia).
          replace (p + 172 + Z.of_nat 0) with (p + 172) in E5h by (clear; lia).
           
          assert (KW : forall A cs lo' hi', (forall a, A <= a < A + Z.of_nat (cells_size cs) -> lo' <= a < hi') ->
                         p <= lo' -> hi' <= p + 248 ->
                         (forall a, lo' <= a < hi' -> ~ ((((((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False)
                                                         \/ ((p + 56 <= a < p + 64) \/ (p + 200 <= a < p + 224)))
                                                        \/ GzDeflInitCalleeS.gzdi_win (p + 136) a))) ->
                         rw_cells psegsUS m A cs -> rw_cells psegsUS m8 A cs).
          { intros A cs lo' hi' HR' L' H' HN C. apply K08; [| exact C]. intros a Ha.
            pose proof (HR' a Ha) as Hr. split; [apply IBS; clear - Hr L' H'; lia| exact (HN a Hr)]. }
          assert (KP1 : rw_cells psegsUS m8 p (firstn 9 Lc)).
          { apply (KW p _ p (p + 48)); [| lia | lia | | exact E1].
            - intros a Ha. replace (Z.of_nat (cells_size (firstn 9 Lc))) with 48 in Ha by reflexivity. clear - Ha; lia.
            - intros a Ha. unfold GzDeflInitCalleeS.gzdi_win. clear - Ha. lia. }
          assert (KP2 : rw_cells psegsUS m8 (p + 64) (firstn 17 (skipn 11 Lc))).
          { apply (KW (p + 64) _ (p + 64) (p + 148)); [| lia | lia | | exact E2].
            - intros a Ha. replace (Z.of_nat (cells_size (firstn 17 (skipn 11 Lc)))) with 84 in Ha by reflexivity.
              clear - Ha; lia.
            - intros a Ha. unfold GzDeflInitCalleeS.gzdi_win. clear - Ha. lia. }
          assert (KP3 : rw_cells psegsUS m8 (p + 148) [CB 4 (firstn 4 zr1)]).
          { apply (KW (p + 148) _ (p + 148) (p + 152)); [| lia | lia | | exact E3h].
            - intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha. clear - Ha; lia.
            - intros a Ha. unfold GzDeflInitCalleeS.gzdi_win. clear - Ha. lia. }
          assert (KP4 : rw_cells psegsUS m8 (p + 160) (firstn 2 (skipn 29 Lc))).
          { apply (KW (p + 160) _ (p + 160) (p + 172)); [| lia | lia | | exact E4].
            - intros a Ha. replace (Z.of_nat (cells_size (firstn 2 (skipn 29 Lc)))) with 12 in Ha by reflexivity.
              clear - Ha; lia.
            - intros a Ha. unfold GzDeflInitCalleeS.gzdi_win. clear - Ha. lia. }
          assert (KP5 : rw_cells psegsUS m8 (p + 172) [CB 4 (firstn 4 zr2)]).
          { apply (KW (p + 172) _ (p + 172) (p + 176)); [| lia | lia | | exact E5h].
            - intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha. clear - Ha; lia.
            - intros a Ha. unfold GzDeflInitCalleeS.gzdi_win. clear - Ha. lia. }
          set (zr1' := firstn 4 zr1 ++ jt). set (zr2' := firstn 4 zr2 ++ jw).
          assert (LJT : length jt = 8%nat).
          { destruct C8t as ((WF & _) & _). pose proof (cells_bytes_length _ WF) as LJ.
            cbn [cells_bytes cbytes cells_size csize Nat.add] in LJ. rewrite app_nil_r in LJ. exact LJ. }
          assert (LJW : length jw = 72%nat).
          { destruct C8w as ((WF & _) & _). pose proof (cells_bytes_length _ WF) as LJ.
            cbn [cells_bytes cbytes cells_size csize Nat.add] in LJ. rewrite app_nil_r in LJ. exact LJ. }
          assert (L3' : length zr1' = 12%nat)
            by (unfold zr1'; rewrite length_app, firstn_length_le by (clear - L3; lia); clear - LJT; lia).
          assert (L4' : length zr2' = 76%nat)
            by (unfold zr2'; rewrite length_app, firstn_length_le by (clear - L4; lia); clear - LJW; lia).
          assert (KZ1 : rw_cells psegsUS m8 (p + 148) [CB 12 zr1']).
          { assert (J : rw_cells psegsUS m8 (p + 148) [CB 4 (firstn 4 zr1); CB 8 jt]).
            { change [CB 4 (firstn 4 zr1); CB 8 jt] with ([CB 4 (firstn 4 zr1)] ++ CB 8 jt :: []).
              destruct (GK.gzk_cells_split psegsUS m8 (p + 152) [] (CB 8 jt) [] C8t) as (_ & _ & J0).
              apply GK.gzk_cells_join; [exact KP3| |].
              - cbn [cells_size csize Nat.add]. replace (p + 148 + Z.of_nat 4) with (p + 152) by (clear; lia). exact C8t.
              - cbn [cells_size csize Nat.add]. cbn [cells_size csize Nat.add] in J0.
                replace (p + 148 + Z.of_nat 4 + Z.of_nat 8) with (p + 152 + Z.of_nat 0 + Z.of_nat 8) by (clear; lia).
                exact J0. }
            refine (gzi_same_bytes m8 (p + 148) _ _ _ _ _ J).
            - cbn [cells_wf cell_wf]. rewrite L3'. repeat split.
            - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
            - cbn [cells_size csize Nat.add]. reflexivity. }
          assert (KZ2 : rw_cells psegsUS m8 (p + 172) [CB 76 zr2']).
          { assert (J : rw_cells psegsUS m8 (p + 172) [CB 4 (firstn 4 zr2); CB 72 jw]).
            { change [CB 4 (firstn 4 zr2); CB 72 jw] with ([CB 4 (firstn 4 zr2)] ++ CB 72 jw :: []).
              destruct (GK.gzk_cells_split psegsUS m8 (p + 176) [] (CB 72 jw) [] C8w) as (_ & _ & J0).
              apply GK.gzk_cells_join; [exact KP5| |].
              - cbn [cells_size csize Nat.add]. replace (p + 172 + Z.of_nat 4) with (p + 176) by (clear; lia). exact C8w.
              - cbn [cells_size csize Nat.add]. cbn [cells_size csize Nat.add] in J0.
                replace (p + 172 + Z.of_nat 4 + Z.of_nat 72) with (p + 176 + Z.of_nat 0 + Z.of_nat 72) by (clear; lia).
                exact J0. }
            refine (gzi_same_bytes m8 (p + 172) _ _ _ _ _ J).
            - cbn [cells_wf cell_wf]. rewrite L4'. repeat split.
            - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
            - cbn [cells_size csize Nat.add]. reflexivity. }
          idtac "DFAIL13".
          assert (RD0 : gz_rd g = false) by (unfold gz_rd; rewrite WMD; reflexivity).
          assert (NL0 : gz_next_live g = false) by (unfold gz_next_live; rewrite RD0, HB0; reflexivity).
          assert (HD0 : gz_has_def g = false) by (unfold gz_has_def; rewrite STR0; reflexivity).
          assert (JN : forall (mm : mem) A B cs ds, rw_cells psegsUS mm A cs -> B = A + Z.of_nat (cells_size cs) ->
                         rw_cells psegsUS mm B ds -> rw_cells psegsUS mm A (cs ++ ds)).
          { intros mm A Bq cs ds H1 E H2.
            apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsUS mm A cs ds)).
            split; [exact H1| rewrite <- E; exact H2]. }
          assert (Hc8 : rw_cells psegsUS m8 p (gz_cells g pa ma aa ob nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1' zr2')).
          { assert (EQC : firstn 9 Lc ++ ([C8 (wz aa)] ++ ([C8 (wz ob)] ++ (firstn 17 (skipn 11 Lc)
                            ++ ([CB 12 zr1'] ++ (firstn 2 (skipn 29 Lc) ++ [CB 76 zr2'])))))
                          = gz_cells g pa ma aa ob nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1' zr2').
            { unfold Lc, gz_cells. rewrite NL0, HD0, AV0. reflexivity. }
            rewrite <- EQC.
            apply (JN m8 p (p + 48)); [exact KP1| reflexivity|].
            apply (JN m8 (p + 48) (p + 56)); [exact C8i| cbn [cells_size csize Nat.add]; change (Z.of_nat 8) with 8; clear; lia|].
            apply (JN m8 (p + 56) (p + 64)); [exact C8o| cbn [cells_size csize Nat.add]; change (Z.of_nat 8) with 8; clear; lia|].
            apply (JN m8 (p + 64) (p + 148)); [exact KP2|
              replace (Z.of_nat (cells_size (firstn 17 (skipn 11 Lc)))) with 84 by reflexivity; clear; lia|].
            apply (JN m8 (p + 148) (p + 160)); [exact KZ1| cbn [cells_size csize Nat.add]; change (Z.of_nat 12) with 12; clear; lia|].
            apply (JN m8 (p + 160) (p + 172)); [exact KP4|
              replace (Z.of_nat (cells_size (firstn 2 (skipn 29 Lc)))) with 12 by reflexivity; clear; lia| exact KZ2]. }
          idtac "DFAIL14".
           
          assert (REP8o : gzrep psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m8 (CC.gzc_bmapU (DState.d_blocks d) LBL) p g).
          { exists pa, ma, aa, ob, nx, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1', zr2'.
            split; [exact HS|]. split; [exact Hc8|]. split; [exact L1|]. split; [exact L2|].
            split; [exact L3'|]. split; [exact L4'|]. split; [exact HRG|].
            split; [| split; [exact HBF| split; [exact HMD2| exact HAP]]].
            apply (gzi_rest_keep m m8 LB LBL (DState.d_blocks d) p g pa ma ia oa aa ob);
              [| exact Hrest| exact HAP| exact HB0| exact STR0| exact IN0| exact OUT0].
            intros A cs HI C. apply K08; [| exact C]. intros a Ha. destruct (HI a Ha) as (H1 & H2).
            split; [exact H1| unfold GzDeflInitCalleeS.gzdi_win; clear - H2; lia]. }
          pose proof HHEAP as (HNDg & HINg & HINJg).
           
          assert (POS : forall b k0, In b (gz_blks g) -> CC.gzc_bmapU (DState.d_blocks d) LBL b = Some k0 -> 0 < blk_size k0).
          { intros b k0 Hb Hk0. destruct Hrest as (PB0 & _ & MO & _).
            unfold gz_blks in Hb. rewrite IN0, OUT0, STR0 in Hb. cbn [app gz_strm_blks] in Hb.
            destruct Hb as [<-|[<-|Hb]].
            - destruct HS as (k1 & Hk1 & _ & S1). rewrite Hk1 in Hk0. injection Hk0 as <-. clear - S1. lia.
            - destruct PB0 as (k1 & Hk1 & _ & S1). rewrite Hk1 in Hk0. injection Hk0 as <-. clear - S1. lia.
            - unfold msg_ok in MO. destruct (gz_msg g) as [|b1 s1m]; cbn [app] in Hb; [destruct Hb|].
              destruct Hb as [<-|[]]. destruct MO as (_ & (k1 & Hk1 & _ & S1) & _).
              rewrite Hk1 in Hk0. injection Hk0 as <-. clear - S1. lia. }
          assert (BNE : forall b k0, CC.gzc_bmapU (DState.d_blocks d) LBL b = Some k0 -> b <> bi /\ b <> bo).
          { intros b k0 Hb. pose proof (gzi_bmap_in _ _ _ _ Hb) as Hin.
            destruct HIDS as (HF & _). rewrite Forall_forall in HF. apply in_map_iff in Hin.
            destruct Hin as (x & Ex & Ix). specialize (HF x Ix).
            split; intros E.
            - rewrite Ex, E, EB in HF. rewrite Z2N.id in HF by (clear - HAN0; lia). clear - HF. lia.
            - rewrite Ex, E, EBo, EA1 in HF. rewrite Z2N.id in HF by (clear - HAN0; lia). clear - HF. lia. }
           
          assert (HLB : forall b k0, CC.gzc_bmapU (DState.d_blocks d) LBL b = Some k0 -> 0 < blk_size k0 ->
                          CC.gzc_bmapU (DState.d_blocks d5) LBL8 b = Some k0).
          { intros b k0 Hb Sk0. destruct (BNE b k0 Hb) as (NBi & NBo).
            assert (B2 : CC.gzc_bmapU (DState.d_blocks d2) (kb :: k :: LBL) b = Some k0).
            { rewrite ED2, ED1. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks].
              rewrite gzi_bmap_old by exact NBo. rewrite gzi_bmap_old by exact NBi. exact Hb. }
            pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ LR4 B2) as LK2.
            assert (IK : In k0 (kb :: k :: LBL)) by exact (LibBlkMap.bmap_In _ _ _ _ B2).
            assert (LK3 : ZHooksD.blk_lookup b (DState.d_blocks d3) = Some (blk_id k0, blk_size k0)).
            { destruct (BK6 b _ LK2) as [H|H]; [exact H| exfalso].
              exact (H k0 IK eq_refl (blk_addr k0) ltac:(clear - Sk0; lia)). }
            assert (B3 : CC.gzc_bmapU (DState.d_blocks d3) (kb :: k :: LBL) b = Some k0).
            { apply (LibBlkMapKeep.bmap_keep _ _ _ _ b k0 LR4 LR6 NDL6 B2); [rewrite LK3, LK2; reflexivity| exact IK]. }
            assert (B4 : CC.gzc_bmapU (DState.d_blocks d4) LBL7 b = Some k0).
            { apply (BM4 b k0); [intros [E|[]]; exact (NBo (eq_sym E))| exact B3]. }
            apply (BM5 b k0); [intros [E|[]]; exact (NBi (eq_sym E))| exact B4]. }
          assert (HL8 : forall b, In b (gz_blks g) ->
                          CC.gzc_bmapU (DState.d_blocks d5) LBL8 b = CC.gzc_bmapU (DState.d_blocks d) LBL b).
          { intros b Hb. destruct (HINg b Hb) as (k0 & Hk0 & _). rewrite Hk0. exact (HLB b k0 Hk0 (POS b k0 Hb Hk0)). }
          assert (REP8 : gzrep psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m8
                           (CC.gzc_bmapU (DState.d_blocks d5) LBL8) p g).
          { apply (gzrep_agree psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m8 m8
                     (CC.gzc_bmapU (DState.d_blocks d) LBL) _ p g GzReadFrameHU.gz_defrepC_heap_frame
                     GzReadFrameHU.gz_infrepC_heap_frame REP8o (Frame.wmono_refl _ _) HL8).
            intros a _. reflexivity. }
          assert (HEAP8 : gz_in_heap (CC.gzc_bmapU (DState.d_blocks d5) LBL8) g LBL8).
          { split; [exact HNDg|]. split.
            - intros b Hb. destruct (HINg b Hb) as (k0 & Hk0 & Ik0). exists k0.
              split; [exact (HLB b k0 Hk0 (POS b k0 Hb Hk0))| exact (LST8 k0 Ik0)].
            - intros b1 b2 k1 k2 H1 H2 Eb1 Eb2 Eid. rewrite (HL8 b1 H1) in Eb1. rewrite (HL8 b2 H2) in Eb2.
              exact (HINJg b1 b2 k1 k2 H1 H2 Eb1 Eb2 Eid). }
          idtac "DFAIL15".
           
          assert (UP : bv_unsigned (wz p) = p) by (rewrite unsigned_lit by (clear - PB AH; lia); reflexivity).
          pose proof gzi_msg_img as (IMG0 & IMG1). pose proof gzi_msg_lo47 as LO47.
          assert (UAM : bv_unsigned (wz AddrUS.a_gz_init_1) = AddrUS.a_gz_init_1)
            by (rewrite unsigned_lit by (clear - IMG0 IMG1 LO47; lia); reflexivity).
          pose proof (ro_bytes_b_sound psegsUS _ _ gzi_msg_ro) as RO1.
          assert (MSGF : GzOpenS.cstr psegsUS str_out m8 (bv_unsigned (wz AddrUS.a_gz_init_1)) GzWrite_m.MSG_OOM
                         /\ 0 < bv_unsigned (wz AddrUS.a_gz_init_1) /\ Z.of_nat (length GzWrite_m.MSG_OOM) <= 40
                         /\ exists slack : list byte,
                              GzErrLocSU.loc_msg_slack m8 (bv_unsigned (wz AddrUS.a_gz_init_1)) GzWrite_m.MSG_OOM slack
                              /\ GzErrLocSU.loc_kept_ro CC.gzc_sched_fpU CC.gzc_rclientU (LB ++ LBL8) (wz (SP + -16)) tp
                                   (bv_unsigned (wz AddrUS.a_gz_init_1))
                                   (Z.of_nat (length GzWrite_m.MSG_OOM) + 1 + Z.of_nat (length slack))
                              /\ GzErrLocSU.loc_msg_avoids_x (CC.gzc_bmapU (DState.d_blocks d5) LBL8) p g
                                   (bv_unsigned (wz AddrUS.a_gz_init_1))
                                   (Z.of_nat (length GzWrite_m.MSG_OOM) + 1 + Z.of_nat (length slack))
                              /\ bv_unsigned (wz AddrUS.a_gz_init_1) + Z.of_nat (length GzWrite_m.MSG_OOM) + 1
                                 + Z.of_nat (length slack) <= 2 ^ 47).
          { rewrite UAM, gzi_msg_len. split; [| split; [clear - IMG0 IMG1 LO47; lia| split; [lia|]]].
            - unfold GzOpenS.cstr, GC.cstr_at. split; [| split; [exact gzi_msg_chars|]].
              + apply (ro_bytes_at psegsUS m8 _ _ MI8); [clear - IMG0 IMG1 LO47; lia| | exact RO1].
                rewrite DrvAgree.zbytes_length, length_app, Nat2Z.inj_add, gzi_msg_len. cbn [length]. lia.
              + rewrite gzi_msg_len. apply GZ_STR_OUT_RO; [lia|]. intros x Hx. apply gzi_msg_roaddr. lia.
            - exists []. split; [| split; [| split]].
              + unfold GzErrLocSU.loc_msg_slack. rewrite gzi_msg_len. split.
                * unfold Mem.bytes_at. cbn [length]. split; [lia| split; [lia| intros i Hi; lia]].
                * pose proof gzi_msg_slack0 as S0. rewrite gzi_msg_len in S0. cbn [length]. lia.
              + intros x Hx. right. apply gzi_msg_roaddr. cbn [length] in Hx. lia.
              + intros x Hx HX. cbn [length] in Hx.
                pose proof (gzi_errx_fp _ m8 p g x REP8 HX) as HF.
                destruct (gzi_fp_in_blks LB LBL8 m8 d5 p g x REP8 HEAP8 HF) as (k1 & Hk1 & Hr).
                pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ (LB ++ LBL8) m8 k1 RH8 Hk1)
                  as (_ & _ & _ & _ & HI).
                change (Z.of_nat 0) with 0 in Hx. clear - HI Hr Hx IMG0 IMG1. lia.
              + cbn [length]. lia. }
          idtac "DFAIL16".
           
          assert (SWd5 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d5))) by (rewrite ET5; exact SWd4).
          assert (REQ : forall s, Some GzWrite_m.MSG_OOM = Some s ->
                          forall b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT
                                      (ZHooksD.ZA b (gz_msg_size g s))).
          { intros s Es b. injection Es as <-. pose proof XC as PC1.
            unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in PC1.
            apply GzWriteRunPf.req_okT_of_bool. unfold gz_msg_size. rewrite gzi_msg_len.
            apply andb_true_intro. split; apply Z.leb_le; clear - PC1; lia. }
          pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) (gz_blks g) XA
                        (Permutation_refl _) REQ) as RL3.
          destruct (RL3 (ZHooksS.gs0 d5) SWd5) as (a3g & gh3 & es3 & ER3 & LG3 & SC3x & CF3x & EV3 & TK3 & NT3 & _ & _
                                                    & SW3 & HR3).
          pose proof HPRE9 as ((_ & _ & ND5 & _) & _).
          cbv beta iota.
          refine (GLS.gzl_seq raw_malloc raw_free psegsUS gzst (Z * gzst) ZHooksD.G0
                    (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                    (fun g2 _ => ZIface.sret (-1, g2)) d5 1 1 0 0 (gz_blks g)
                    (fun g2 kept => Permutation (gz_blks g2) kept
                                    /\ exists alloc, g2 = gz_error_m g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) alloc)
                    (fun g2 => gz_blks g2) (fun _ _ _ => True) s5'
                    (fun (r : gzst * DS) (s3x : PState) (ms7 : machine_state) =>
                       GzErrLocSU.loc_error_postD CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU
                         CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU GzRepsC.gz_defrepC GzRepsC.gz_infrepC
                         (wz GI_74) (wz (SP + -16)) gp tp (wz p) s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F8 fc8 LB LBL8 lo B p g
                         (CC.gzc_bmapU (DState.d_blocks d5) LBL8) m8 d5 r s3x ms7
                       /\ (fst r = a3g /\ DState.d_sched32 (snd r) = DState.d_sched32 d5
                           /\ DState.d_cfg (snd r) = DState.d_cfg d5 /\ DState.d_alloc_n (snd r) = ZHooksS.gs_tick gh3)
                       /\ (forall x e, ZHooksD.blk_lookup x (DState.d_blocks (snd r)) = Some e ->
                             ZHooksD.blk_lookup x (DState.d_blocks d5) = Some e \/ DState.d_alloc_n d5 <= Z.of_N x))
                    _ _ SWd5 RL3 _ _ _ _).
          -- intros g2 kept _. apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
          -- intros g2. apply GzRunFacts.gz_lfr_ret.
          --  
             pose (Pc := fun ms' : machine_state =>
               ms' = MS (mkR (wz GI_74) (wz (SP + -16)) gp tp y0 y1 y2 (wz p) s1 (wz p) (wz (-4))
                            (wz AddrUS.a_gz_init_1) ya3 ya4 ya5 ya6 ya7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y3 y4 y5 y6)
                       F8 (wz AddrUS.f_gz_error) fc8 None m8 (seg_rom psegsUS)).
             apply (implM_evt psegsUS _ s5' _ Pc).
             { apply (gi_fr2 _ p m8 F8 fc8 (wz GI_e0) (wz (SP + -16)) gp tp y0 y1 y2 s1 ya0 ya1 ya2 ya3 ya4 ya5 ya6 ya7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y3 y4 y5 y6).
               apply evt_done. reflexivity. }
             intros ms' ->.
             assert (EV3' : GzRunS.gz_events_ok (DState.d_alloc_n d5) (gz_blks g) [] (rev (ZHooksS.gs_log gh3))).
             { rewrite LG3, app_nil_r, rev_involutive. exact EV3. }
             assert (TB3 : DState.d_alloc_n d5 + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh3))) < 2 ^ 31).
             { rewrite LG3, app_nil_r, rev_involutive, EA5, EA4. rewrite EA2, EA1 in TK6.
               unfold GzWriteDS.GZINIT_TICKS_D, GzDeflInitCalleeS.GZ_DEFLATEINIT2_TICKS in *.
               clear - HANT NT3 TK6. lia. }
             eapply implM_mono.
             { exact (GLS.gzl_implM_leaves psegsUS gzst
                        (GzOpenS.gz_error_z g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM)) d5 s5' _ _ _
                        (GLS.gzl_implM_leaves psegsUS gzst
                           (GzOpenS.gz_error_z g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM)) d5 s5' _ _ _
                           (GZE (wz GI_74) (wz (SP + -16)) gp tp y0 y1 y2 (wz p) s1 (wz p) (wz (-4))
                                (wz AddrUS.a_gz_init_1) ya3 ya4 ya5 ya6 ya7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y3 y4 y5 y6 F8
                                fc8 m8 s5' d5 LB LBL8 p g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) lo B UP Hptr
                                ltac:(vm_compute; reflexivity) ltac:(unfold gz_s32, ZIface.Z_MEM_ERROR; lia)
                                MSGF XC REP8 HEAP8 HPRE9)
                           (GLS.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0
                              (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM)) d5 a3g gh3
                              ER3))
                        (GLS.gzl_fresh raw_malloc raw_free gzst ZHooksD.G0
                           (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM))
                           d5 a3g gh3 (gz_blks g) ER3 EV3'
                           ltac:(rewrite EA5, EA4; rewrite EA2, EA1 in TK6; clear - HAN0 TK6; lia) TB3 ND5)). }
             intros r s' ms'' [[HQe HLV] HFR].
             split; [exact HQe|]. destruct HLV as (LV1 & LV2 & LV3 & LV4 & _). split; [| exact HFR].
             split; [exact LV1|]. split; [exact LV2|]. split; [exact LV3| exact LV4].
          --  
             idtac "DFAIL17".
             intros a3x d6 st6 ms6 ((F9 & fc9 & FREG & (POST6 & LKP6)) & (LA6 & LS6x & LC6x & LAL6) & FRS6).
             cbn [fst snd] in LA6, LS6x, LC6x, LAL6, FRS6, LKP6. subst a3x.
             unfold GzErrLocSU.loc_error_post in POST6.
             destruct POST6 as (z0 & z1 & z2 & za0 & za1 & za2 & za3 & za4 & za5 & za6 & za7 & z3 & z4 & z5 & z6 & m9 & LBL9
                                & -> & CP9 & BK9 & LK9 & REP9 & HEAP9).
             apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (-1, a3g) d6 st6 _ _)).
             apply implM_ret.
             assert (RP74 : ret_pc (wz GI_74) = wz GI_74).
             { apply ret_pc_even; unfold GI_74; [split|]; vm_compute; first [discriminate | reflexivity]. }
             rewrite RP74.
             pose proof CP9 as ((MI9 & ST9c & _) & _).
             rewrite unsigned_lit in ST9c by (clear - SPR HATL HLOD DI16 AL; lia).
             assert (FR9 : rw_cells psegsUS m9 (SP + -16) [C8 s0; C8 ra]).
             { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := CC.gzc_rclient_aboveU)
                 (GZ_RPRES_CLIENT := CC.gzc_rpres_clientU) (m1 := m8) (m2 := m9) (S := SP + -16) (cs := [C8 s0; C8 ra]);
                 [exact CP9| exact USP16| | exact FR8].
               intros a Ha. replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in Ha by reflexivity.
               split; [| apply NXF; lia].
               intros HX. pose proof (gzi_errx_fp _ m8 p g a REP8 HX) as HF.
               pose proof (gzi_fp_below _ LB LBL8 m8 d5 p g a RH8 REP8 HEAP8 HF) as HB.
               clear - HB Ha HATL HLOD DI16. lia. }
             apply (gi_err _ SP lo ra s0 m9 F9 fc9 (wz GI_74) gp tp z0 z1 z2 (wz p) s1 za0 za1 za2 za3 za4 za5 za6 za7
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z3 z4 z5 z6 MI9 ST9c ltac:(clear - HLOD DI16; lia) FR9).
             intros ST9. apply evt_done.
             replace (wz SP) with sp by (unfold SP; symmetry; apply Z_to_bv_bv_unsigned).
             pose proof (stk_of_rw_cells psegsUS m9 (SP + -16) _ FR9) as S9.
             replace (Z.of_nat (cells_size [C8 s0; C8 ra])) with 16 in S9 by reflexivity.
             replace (SP + -16 + 16) with SP in S9 by (clear; lia).
             idtac "DFAIL18".
              
             assert (CP10 : GC.gz_call_post psegsUS AddrUS.d_fabsent CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU
                              CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU sp tp LB LBL
                              (fun a => (((((False \/ False) \/ (p + 48 <= a < p + 56)) \/ False)
                                          \/ ((p + 56 <= a < p + 64) \/ (p + 200 <= a < p + 224)))
                                         \/ GzDeflInitCalleeS.gzdi_win (p + 136) a)
                                        \/ GzOpenS.gz_error_x (CC.gzc_bmapU (DState.d_blocks d5) LBL8) p g a)
                              lo m st6 d6 m9 LBL9 fc9 B).
             { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := CC.gzc_prelro_rpresU)
                 (GZ_RAUXV_FRAME := CC.gzc_rauxv_frameU) (GZ_RHEAP_BELOW := CC.gzc_rheap_belowU)
                 (GZ_RHEAP_FRAME := CC.gzc_rheap_frameU) (GZ_RPRES_CLIENT := CC.gzc_rpres_clientU)
                 (GZ_RPRES_LIST := CC.gzc_rpres_listU) (GZ_RPRES_STK := CC.gzc_rpres_stkU)
                 (GZ_RPRES_TRANS := CC.gzc_rpres_transU) (GZ_RPRES_WEAKEN := CC.gzc_rpres_weakenU)
                 (GZ_SCHED_BELOW := CC.gzc_sched_belowU) (GZ_SCHED_FRAME := CC.gzc_sched_frameU)
                 (GZ_TLS_CLIENT := CC.gzc_tls_clientU) (k := 16) (D := GzWriteDSU.GZINIT_DEPTH_U)
                 (TICKS := GzWriteDS.GZINIT_TICKS_D).
               - lia.
               - exact PRE.
               - exact CP8c.
               - intros a Ha. apply IBS. unfold GzDeflInitCalleeS.gzdi_win in Ha. clear - Ha. lia.
               - intros i Hi Ha.
                 apply (gzi_rheap_tls st (LB ++ LBL) m (bv_unsigned tp - 48 + i) HR
                          (IBS (bv_unsigned tp - 48 + i) ltac:(unfold GzDeflInitCalleeS.gzdi_win in Ha; clear - Ha; lia))).
                 rewrite HTP. clear - Hi. lia.
               - rewrite ES5, ES4, ES6, ED2, ED1. reflexivity.
               - rewrite EC5, EC4, EC6, ED2, ED1. reflexivity.
               - rewrite EA5, EA4. rewrite EA2, EA1 in TK6. clear - TK6. lia.
               - rewrite EA5, EA4. rewrite EA2, EA1 in TK6. clear - TK6 HANT.
                 unfold GzWriteDS.GZINIT_TICKS_D, GzDeflInitCalleeS.GZ_DEFLATEINIT2_TICKS in *. lia.
               - replace (SP - 16) with (SP + -16) by (clear; lia). exact CP9.
               - replace (SP - 16) with (SP + -16) by (clear; lia). exact S9. }
              
             assert (LIN : forall (bl : list (N * (bptr * Z))) x e, ZHooksD.blk_lookup x bl = Some e -> In x (map fst bl)).
             { induction bl as [|[b' pq] bl IH]; intros x e H; cbn [ZHooksD.blk_lookup] in H; [discriminate H|].
               revert H. destruct (N.eqb_spec b' x) as [->|_]; intros H; [left; reflexivity| right; exact (IH _ _ H)]. }
             assert (OLD : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                             Z.of_N x < DState.d_alloc_n d /\ x <> bi /\ x <> bo).
             { intros x e Hx. pose proof (LIN _ _ _ Hx) as Hin.
               destruct HIDS as (HF & _). rewrite Forall_forall in HF. apply in_map_iff in Hin.
               destruct Hin as (y & Ey & Iy). specialize (HF y Iy). rewrite Ey in HF.
               assert (LT : Z.of_N x < DState.d_alloc_n d) by (clear - HF; lia).
               split; [exact LT|]. split; intros E.
               - rewrite E, EB in LT. rewrite Z2N.id in LT by (clear - HAN0; lia). clear - LT. lia.
               - rewrite E, EBo, EA1 in LT. rewrite Z2N.id in LT by (clear - HAN0; lia). clear - LT. lia. }
             assert (L2X : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                             ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e).
             { intros x e Hx. destruct (OLD x e Hx) as (_ & NBi & NBo).
               rewrite ED2, ED1. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks ZHooksD.blk_lookup].
               destruct (N.eqb_spec bo x) as [E|_]; [exfalso; exact (NBo (eq_sym E))|].
               destruct (N.eqb_spec bi x) as [E|_]; [exfalso; exact (NBi (eq_sym E))| exact Hx]. }
             assert (FPX : forall a, GzOpenS.gz_error_x (CC.gzc_bmapU (DState.d_blocks d5) LBL8) p g a ->
                             gzfp (CC.gzc_bmapU (DState.d_blocks d) LBL) p g a).
             { intros a HX. pose proof (gzi_errx_fp _ m8 p g a REP8 HX) as HF.
               destruct HF as [HF|(b & k1 & Hb & Hne & Hk1 & Hr)]; [left; exact HF|].
               right. exists b, k1. split; [exact Hb|]. split; [exact Hne|].
               split; [rewrite <- (HL8 b Hb); exact Hk1| exact Hr]. }
             idtac "DFAIL19".
             eapply GKF.gzk_wpost with (GZ_RPRES_WEAKEN := CC.gzc_rpres_weakenU); [exact CP10| | | | ].
             ++ intros a [Hw|HX]; [left; unfold GzDeflInitCalleeS.gzdi_win in Hw; clear - Hw; lia| exact (FPX a HX)].
             ++ intros x e Hx. pose proof (L2X x e Hx) as Lk2. destruct (OLD x e Hx) as (_ & NBi & NBo).
                destruct (BK6 x e Lk2) as [Lk3|VAC].
                ** assert (Lk4 : ZHooksD.blk_lookup x (DState.d_blocks d4) = Some e).
                   { rewrite LKD4. replace (existsb (N.eqb x) [bo]) with false
                       by (cbn [existsb]; destruct (N.eqb_spec x bo) as [E|_]; [exfalso; exact (NBo E)| reflexivity]).
                     exact Lk3. }
                   assert (Lk5 : ZHooksD.blk_lookup x (DState.d_blocks d5) = Some e).
                   { rewrite LKD5. replace (existsb (N.eqb x) [bi]) with false
                       by (cbn [existsb]; destruct (N.eqb_spec x bi) as [E|_]; [exfalso; exact (NBi E)| reflexivity]).
                     exact Lk4. }
                   destruct (BK9 x e Lk5) as [Lk6|H]; [left; exact Lk6| right].
                   intros k0 Hk0 Hid a Ha. exact (FPX a (H k0 (LST8 k0 Hk0) Hid a Ha)).
                ** right. intros k0 Hk0 Hid a Ha. exfalso. exact (VAC k0 ltac:(right; right; exact Hk0) Hid a Ha).
             ++ intros x e k0 H1 H2 H3. pose proof (L2X x e H1) as Lk2. destruct (OLD x e H1) as (LTx & NBi & NBo).
                assert (Lk5 : ZHooksD.blk_lookup x (DState.d_blocks d5) = Some e).
                { destruct (FRS6 x e H2) as [Lk5|FR]; [exact Lk5| exfalso].
                  rewrite EA5, EA4 in FR. rewrite EA2, EA1 in TK6. clear - FR LTx TK6. lia. }
                assert (Lk4 : ZHooksD.blk_lookup x (DState.d_blocks d4) = Some e).
                { rewrite LKD5 in Lk5. replace (existsb (N.eqb x) [bi]) with false in Lk5
                    by (cbn [existsb]; destruct (N.eqb_spec x bi) as [E|_]; [exfalso; exact (NBi E)| reflexivity]).
                  exact Lk5. }
                assert (Lk3 : ZHooksD.blk_lookup x (DState.d_blocks d3) = Some e).
                { rewrite LKD4 in Lk4. replace (existsb (N.eqb x) [bo]) with false in Lk4
                    by (cbn [existsb]; destruct (N.eqb_spec x bo) as [E|_]; [exfalso; exact (NBo E)| reflexivity]).
                  exact Lk4. }
                assert (B2 : CC.gzc_bmapU (DState.d_blocks d2) (kb :: k :: LBL) x = Some k0).
                { rewrite ED2, ED1. cbn [DState.d_blocks DState.sd_alloc_n DState.sd_t DState.sd_blocks].
                  rewrite gzi_bmap_old by exact NBo. rewrite gzi_bmap_old by exact NBi. exact H3. }
                assert (B3 : CC.gzc_bmapU (DState.d_blocks d3) (kb :: k :: LBL) x = Some k0).
                { apply (LibBlkMapKeep.bmap_keep _ _ _ _ x k0 LR4 LR6 NDL6 B2); [rewrite Lk3, Lk2; reflexivity|].
                  exact (LibBlkMap.bmap_In _ _ _ _ B2). }
                assert (B4 : CC.gzc_bmapU (DState.d_blocks d4) LBL7 x = Some k0).
                { apply (BM4 x k0); [intros [E|[]]; exact (NBo (eq_sym E))| exact B3]. }
                assert (B5 : CC.gzc_bmapU (DState.d_blocks d5) LBL8 x = Some k0).
                { apply (BM5 x k0); [intros [E|[]]; exact (NBi (eq_sym E))| exact B4]. }
                exact (LK9 x e k0 Lk5 H2 B5).
             ++ destruct HR3 as (_ & alloc & EAg).
                pose proof (GzErrorRun.gz_error_m_wokw g ZIface.Z_MEM_ERROR (Some GzWrite_m.MSG_OOM) alloc WW) as W3.
                rewrite <- EAg in W3. pose proof W3 as ((MD3 & _) & _).
                split; [exact MD3|]. split; [exact REP9|]. split; [rewrite EAg; exact HHV|].
                split; [| exact HEAP9]. split; [exact W3|].
                intros HS3. exfalso. apply HS3. rewrite EAg. exact HSZ.
  Qed.
End GzInitDcontU.
