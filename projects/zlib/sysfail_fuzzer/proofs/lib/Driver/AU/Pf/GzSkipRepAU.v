(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzReadSAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section SkipRepA.
  Context {rc : runConstT}.
   
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis FDH : GzStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GzStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.

  #[local] Abbreviation repA := (GzReadSAU.repA gz_defrep gz_infrep).

   
  Definition rep_skip_haveA_stmt : Prop :=
    forall (m m' : mem) (L : N -> option ablk3) (p : Z) (g : gzst) (nx : Z) (LBs : list ablk3),
      repA m L p g -> GzStateBlkA.gz_in_heapA L g LBs ->
      (forall k, In k LBs ->
         0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
      gz_mode g = GZ_READ -> 0 < gz_have g -> 0 < gz_skip g ->
      rw_cells psegsAUS m (p + 8) [C8 (wz nx)] ->
      rw_cells psegsAUS m' p [C4 (wz (gz_have g - Z.min (gz_have g) (gz_skip g)))] ->
      rw_cells psegsAUS m' (p + 8) [C8 (wz (nx + Z.min (gz_have g) (gz_skip g)))] ->
      rw_cells psegsAUS m' (p + 16) [C8 (wz (gz_pos g + Z.min (gz_have g) (gz_skip g)))] ->
      rw_cells psegsAUS m' (p + 112) [C8 (wz (gz_skip g - Z.min (gz_have g) (gz_skip g)))] ->
      Frame.munch [(p, p + 4); (p + 8, p + 16); (p + 16, p + 24); (p + 112, p + 120)] m m' ->
      Frame.wmono psegsAUS m m' ->
      repA m' L p (GzReadM.gz_skip_have_m g).

   
  Definition rep_eof_tailA_stmt : Prop :=
    forall (m m' : mem) (L : N -> option ablk3) (p : Z) (g : gzst) (LBs : list ablk3),
      repA m L p g -> GzStateBlkA.gz_in_heapA L g LBs ->
      (forall k, In k LBs ->
         0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
      rw_cells psegsAUS m' (p + 112) [C8 (wz 0)] -> rw_cells psegsAUS m' (p + 92) [C4 (wz 1)] ->
      Frame.munch [(p + 112, p + 120); (p + 92, p + 96)] m m' ->
      Frame.wmono psegsAUS m m' ->
      repA m' L p (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g)).
End SkipRepA.
