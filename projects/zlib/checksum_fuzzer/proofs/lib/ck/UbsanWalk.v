(* SPDX-License-Identifier: MIT *)
(** * ck/UbsanWalk: the UBSan walk statement W1u

    [ubsan_walk] proves [PlainModel.ubsan_walk_stmt] at the UBSan image by
    [DrvCompose.ubsan_walk_of_drv], from the driver statements at the UBSan
    image (Link/Ubsan_driver_se: start-up and exit; Link/Ubsan_driver:
    stdio exit), main under the harness statement (Link/Ubsan_driver_mh),
    and the UBSan harness in S0 form through the bridge
    asan_agrees_alloc_forced_only/PlainUT/Fuzz_bridge.

    This file declares no axiom or parameter and has no unfinished proof. *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PlainModel DrvCompose.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Ubsan_driver Ubsan_driver_se Ubsan_driver_mh.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainUT Require Fuzz_bridge.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaFast.lia_fast).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Theorem ubsan_walk : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.PlainModel.ubsan_walk_stmt.
Proof.
  apply OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.DrvCompose.ubsan_walk_of_drv.
  - exact Ubsan_driver_se.L_ubsan_se.pstartup_spec_stmt_ubsan.
  - intros rc rl.
    exact (Ubsan_driver_mh.L_ubsan_mh.pmain_stmt_ubsan_of_harness rc rl (@Fuzz_bridge.fuzz_one_bridge rc)).
  - exact Ubsan_driver.L_stdio_exit_spec_stmt.stdio_exit_spec_stmt_ubsan.
  - exact Ubsan_driver_se.L_ubsan_se.exit_spec_stmt_ubsan.
Qed.
