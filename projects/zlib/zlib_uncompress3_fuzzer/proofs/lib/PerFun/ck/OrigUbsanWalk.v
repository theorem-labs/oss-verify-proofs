(* SPDX-License-Identifier: MIT *)
(* The text of ck/UbsanWalk.v
   for the UBSan program without the zlib patch: that program's image, names and addresses. *)
(** * ck/OrigUbsanWalk: the walk of the UBSan program without the zlib patch

    [orig_ubsan_walk]: the program implements the model's choice tree ([PlainModel.tree_walk_stmt]), from
    [DrvCompose.drv_tree_walk] and the four driver statements of [Prog/driver_c.v] at this program's image and
    record, as in ck/UbsanWalk.v for the patched program.
    Its inflate contract is UnpW/I7U/T_TopI.zlib_contract_U7.

    No axiom, no parameter, no unfinished proof. *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require PlainModel DrvCompose.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require OrigUbsan_driver_mhAndOrigUbsan_driver
  OrigUbsan_driver_se W_OrigUbsan_1a.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require Rec_OrigUbsan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan Require UImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan Require
  Fuzz_bridge
  UbsanAllocSlotAndMeta.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7U Require T_TopI.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaFast.lia_fast).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Theorem orig_ubsan_walk : PlainModel.tree_walk_stmt OrigUbsan.UImg.usegs OrigUbsan.UImg.u_init_pc OrigUbsan.UImg.u_phdrs
  OrigUbsan.UImg.UREAD_STAGE.
Proof.
  eapply (DrvCompose.drv_tree_walk OrigUbsan.UImg.usegs Rec_OrigUbsan.rec
           Symbols.OrigUbsan.Seg.rw Symbols.OrigUbsan.Seg.top Symbols.OrigUbsan.Sec.e_bss _
           OrigUbsan.UImg.u_init_pc OrigUbsan.UImg.u_phdrs).
  - exact OrigUbsan_driver_se.L_ubsan_se.pstartup_spec_stmt_ubsan.
  - intros rc rl.
    exact (OrigUbsan_driver_mhAndOrigUbsan_driver.OrigUbsan_driver_mh.L_ubsan_mh.pmain_stmt_ubsan_of_harness rc rl
      (@Fuzz_bridge.fuzz_one_bridge rc
             (fun fx => @T_TopI.zlib_contract_U7 fx) (@UbsanAllocSlotAndMeta.RF_malloc_spec.rmalloc_spec rc)
             (@W_OrigUbsan_1a.RF_free_spec.rfree_spec_proof rc))).
  - exact OrigUbsan_driver_mhAndOrigUbsan_driver.OrigUbsan_driver.L_stdio_exit_spec_stmt.stdio_exit_spec_stmt_ubsan.
  - exact OrigUbsan_driver_se.L_ubsan_se.exit_spec_stmt_ubsan.
Qed.
