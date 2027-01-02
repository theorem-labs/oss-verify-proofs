(* SPDX-License-Identifier: MIT *)
(** * ck/UbsanWalk: the UBSan walk statement

    [ubsan_walk] proves [PlainModel.ubsan_walk_stmt] at the UBSan image by
    [DrvCompose.ubsan_walk_of_drv], from the driver statements at the UBSan
    image (Link/Ubsan_driver_se: start-up and exit; Link/Ubsan_driver_mhAndUbsan_driver.Ubsan_driver:
    stdio exit), main under the harness statement (Link/Ubsan_driver_mhAndUbsan_driver.Ubsan_driver_mh),
    and the UBSan harness (asan_agrees_alloc_forced_only/PlainUT/Fuzz_bridge)
    with the inflate contract I7U/T_TopI.zlib_contract_U7.

    This file declares no axiom or parameter and has no unfinished proof. *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require PlainModel DrvCompose.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require Ubsan_driver_mhAndUbsan_driver
  Ubsan_driver_se
  W_Ubsan_1a.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainUT Require Fuzz_bridge
  UbsanAllocSlotAndMeta.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.I7U Require T_TopI.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaFast.lia_fast).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Theorem ubsan_walk : OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck.PlainModel.ubsan_walk_stmt.
Proof.
  apply OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck.DrvCompose.ubsan_walk_of_drv.
  - exact Ubsan_driver_se.L_ubsan_se.pstartup_spec_stmt_ubsan.
  - intros rc rl.
    exact (Ubsan_driver_mhAndUbsan_driver.Ubsan_driver_mh.L_ubsan_mh.pmain_stmt_ubsan_of_harness rc rl
      (@Fuzz_bridge.fuzz_one_bridge rc
             (fun fx => @T_TopI.zlib_contract_U7 fx) (@UbsanAllocSlotAndMeta.RF_malloc_spec.rmalloc_spec rc)
             (@W_Ubsan_1a.RF_free_spec.rfree_spec_proof rc))).
  - exact Ubsan_driver_mhAndUbsan_driver.Ubsan_driver.L_stdio_exit_spec_stmt.stdio_exit_spec_stmt_ubsan.
  - exact Ubsan_driver_se.L_ubsan_se.exit_spec_stmt_ubsan.
Qed.
