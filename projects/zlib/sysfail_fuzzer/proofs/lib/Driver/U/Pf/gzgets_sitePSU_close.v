(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc EquivShared.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP SchedRepSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzInHeapS GzLocaleP GzCallP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadFuel GzGetsM GzReadM GzReadRun GzRdSFuel SysState LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import gzgets_sitePSU.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation drC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation irC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Abbreviation rhC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
#[local] Abbreviation whC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC.

Section Close.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Definition QNL (F : actxSU) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block) (p : Z) (g : gzst)
      (len : Z) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      : (option (list Z) * gzst) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in let '(out, g') := res in
      exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32)
             (m' : mem) (io' : list byte) (LBL' : list block),
        ms' = MS (mkR x1 (wz (ac_sp F - SU_DS_FRAME)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsUS)
        /\ frm0 fc'
        /\ a0 = (match out with None => wz 0 | Some _ => wz SU_SC_IO end)
         
        /\ GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
             GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
             (wz (ac_sp F - SU_DS_FRAME)) (wz RATP) (ac_lb F ++ LA) LBL
             (fun a => GzStateP.gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a \/ (SU_SC_IO <= a < SU_SC_IO + 32769))
             (ac_lo F) m st' d' m' LBL' fc' (ac_ab F)
        /\ GzCallP.gz_lkeep LibBlkMap.bmap d d' LBL LBL'
        /\ (forall b0, In b0 (gz_blks g) -> In b0 (gz_blks g') ->
              LibBlkMap.bmap (d_blocks d') LBL' b0 = LibBlkMap.bmap (d_blocks d) LBL b0)
        /\ (forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d') LBL') p g' a ->
              GzStateP.gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a \/ ~ GzCallP.gz_in_blks ((ac_lb F ++ LA) ++ LBL) a)
        /\ GzStateP.gzrep psegsUS drC irC m' (LibBlkMap.bmap (d_blocks d') LBL') p g'
        /\ GzStateP.gz_in_heap (LibBlkMap.bmap (d_blocks d') LBL') g' ((ac_lb F ++ LA) ++ LBL')
        /\ (gz_mode g' = GZ_READ -> GzReadM.gz_rhinv g' /\ OIdef.WQ g' /\ OIdef.GzUI g' /\ OIdef.GzWB g'
                                    /\ (gz_how g' = COPY -> gz_avail_in g' = 0))
        /\ (gz_mode g' = GZ_WRITE -> gz_have g' = 0 /\ whC m' (LibBlkMap.bmap (d_blocks d') LBL') p g')
        /\ gz_mode g' = gz_mode g /\ gz_self g' = gz_self g
        /\ rw_cells psegsUS m' SU_SC_IO [CB 32769 io']
        /\ (match out with
            | None => forall a, SU_SC_IO <= a < SU_SC_IO + Z.max len 1 -> m' (wz a) = m (wz a)
            | Some l => bytes_at psegsUS m' SU_SC_IO (to_bytes l)
            end)
        /\ GzArmCallSU.zlift_exitU d d' /\ ps_so st' = ps_so st
        /\ d_alloc_n d <= d_alloc_n d' < 2^31.

   
  Definition gzs_close_stmt : Prop :=
    LR_FRAME_lawSU librep -> LR_KINDS_lawSU drC irC rhC whC librep hp -> LR_REFILE_GZ_lawSU drC irC rhC whC librep ->
    LR_ZTINV_lawSU librep -> LR_BLKS_lawSU librep -> LR_HP_NZ_lawSU hp -> LR_HP_SOME_lawSU hp ->
    forall (F : actxSU) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (hnv : Z) (g : gzst)
           (len : Z) (io : list byte)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      let SPD := ac_sp F - SU_DS_FRAME in
      suactx_ok F -> MemInvSUc librep hp F d st m c -> dinv d -> arm_room d ->
      (slot < 16)%N ->
      nthN slot (d_h d) h_empty = {| h_kind := DslZlibS.K_GZ; h_p := Some (DslZlibS.ZO_gz g); h_n := hnv |} ->
      (GzStateS.gz_mode g = GzStateS.GZ_READ ->
         GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
         /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
         /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 ->
             GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)) ->
      rw_cells psegsUS m SU_SC_IO [CB 32769 io] ->
      0 <= len <= 32769 ->
      ac_lo F + GZGETS_STACK_SU <= SPD -> frm0 fc ->
      GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
      (SysState.desc_of (DslZlibS.zt_sys (DState.d_t d)) (gz_fd g) <> None ->
         SysState.s_size (DslZlibS.zt_sys (DState.d_t d)) <= GzReadM.GZ_RD_FILE_MAX) ->
      SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
      GzBoundS.gz_bndU g -> GzBoundS.gz_runU (DState.d_steps d - 1) g ->
      forall f sf : nat, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      forall LA LBL,
      MemInvSUcNL hp F d st m c LA LBL (wz (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
      implM psegsUS
        (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
           (fun hk => GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h)
                        (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f)
                        hk sf f len g) d) st
        (QNL F d st m c LA LBL (nthN slot (pws c) 0) g len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz SPD) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) (wz SU_SC_IO)
                 (wz len) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz AddrUS.f_gzgets) fc None m (seg_rom psegsUS)) ->
      implM psegsUS
        (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
           (fun hk => GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h)
                        (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f)
                        hk sf f len g) d) st
        (fun r st' ms' => let '(res, d') := r in let '(out, g') := res in
           exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (io' : list byte),
             ms' = MS (mkR x1 (wz SPD) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc'
             /\ a0 = (match out with None => wz 0 | Some _ => wz SU_SC_IO end)
             /\ MemInvSUc librep hp F
                  (sd_h d' (set_nthN slot (d_h d') {| h_kind := DslZlibS.K_GZ; h_p := Some (DslZlibS.ZO_gz g');
                                                     h_n := hnv |})) st' m' c
             /\ presSU F (winArmSU F) m m'
             /\ rw_cells psegsUS m' SU_SC_IO [CB 32769 io']
             /\ (match out with
                 | None => forall a, SU_SC_IO <= a < SU_SC_IO + Z.max len 1 -> m' (wz a) = m (wz a)
                 | Some l => bytes_at psegsUS m' SU_SC_IO (to_bytes l)
                 end))
        (MS (mkR x1 (wz SPD) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) (wz SU_SC_IO)
                 (wz len) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz AddrUS.f_gzgets) fc None m (seg_rom psegsUS)).
End Close.
