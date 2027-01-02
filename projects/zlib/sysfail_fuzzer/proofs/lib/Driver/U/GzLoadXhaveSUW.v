(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg GzHandleSU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsUS := DUSImg.psegsUS.

Section GzLoadXhaveSUW.
  Context {rc : runConstT}.
   
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable GZLOAD_DEPTH_SU : Z.

  Local Notation rdoBKU := (@GzReadPW2.rdo_contractBK rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                              rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep _).
  Local Notation repU := (GzReadP.rep psegsUS gz_defrep gz_infrep).
  Local Notation strerr := StrError.strerror_m.
  Local Notation gzerr := (@GzErrorS.gz_error_h).

  Definition gz_load_xhave_K_stmtSU : Prop :=
    forall p g (a1 a2 a3 : word) bo oo, gz_out g = Some (bo, oo) ->
      bv_unsigned a2 = 2 * gz_size g -> bv_unsigned a3 = p ->
      rdoBKU GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_load
        (fun hk => GzReadM.gz_load_m strerr gzerr hk (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g)
                     (2 * gz_size g))
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ gz_how g = COPY /\ gz_have g = 0
                  /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ gz_avail_in g = 0
                  /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP)
        (fun m L tp => (exists k, L bo = Some k /\ bv_unsigned a1 = blk_addr k
                          /\ rw_cells psegsUS m (p + 8) [C8 (GzReadP.wz (blk_addr k))]
                          /\ (forall a, blk_addr k <= a < blk_addr k + 2 * gz_size g ->
                                ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)))
           /\ errno_addr tp mod 4 = 0
           /\ (forall a, p <= a < p + 4 -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)))
        GzReadP.no_buf
        (fun r _ L m' L' => let '(_, bytes, g1) := r in
           let g2 := gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1) in
           repU m' L' p g2 /\ GzReadM.gz_rhinv g2
           /\ GzReadRun.gz_wq g2 /\ GzReadRun.gz_ui g2 /\ gz_avail_in g2 = 0
           /\ GzReadPW2.blk_mkeep g g2 L L').

  

  Local Notation rdoBKDHU := (@GzReadPW2.rdo_contractBKDH rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                                sched_fp rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep _).
  Definition gz_load_xhave_KH_stmtSU : Prop :=
    forall p g (a1 a2 a3 : word) bo oo, gz_out g = Some (bo, oo) ->
      bv_unsigned a2 = 2 * gz_size g -> bv_unsigned a3 = p ->
      rdoBKDHU GZLOAD_DEPTH_SU GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_load
        (fun hk => GzReadM.gz_load_m strerr gzerr hk (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g)
                     (2 * gz_size g))
        (fun r => fst (fst r)) p g
        (fun a0 a1' a2' a3' => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2 /\ a3' = a3)
        (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ gz_how g = COPY /\ gz_have g = 0
                  /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ gz_avail_in g = 0
                  /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
                  /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP)
        (GzReadPW2.rd_f2s g)
        (fun m L tp => (exists k, L bo = Some k /\ bv_unsigned a1 = blk_addr k
                          /\ rw_cells psegsUS m (p + 8) [C8 (GzReadP.wz (blk_addr k))]
                          /\ (forall a, blk_addr k <= a < blk_addr k + 2 * gz_size g ->
                                ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)))
           /\ errno_addr tp mod 4 = 0
           /\ (forall a, p <= a < p + 4 -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)))
        GzReadP.no_buf
        (fun r => let '(_, bytes, g1) := r in
           gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1))
        (fun r d' => let '(_, bytes, g1) := r in
           GzReadPW2.rd_f2s (gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1)) d')
        (fun r _ L m' L' => let '(_, bytes, g1) := r in
           let g2 := gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) g1) in
           repU m' L' p g2 /\ GzReadM.gz_rhinv g2
           /\ GzReadRun.gz_wq g2 /\ GzReadRun.gz_ui g2 /\ gz_avail_in g2 = 0
           /\ GzReadPW2.blk_mkeep g g2 L L'
           /\ GzReadRun.gz_msgok g2 /\ GzReadRun.gz_rdWB g2).
End GzLoadXhaveSUW.
