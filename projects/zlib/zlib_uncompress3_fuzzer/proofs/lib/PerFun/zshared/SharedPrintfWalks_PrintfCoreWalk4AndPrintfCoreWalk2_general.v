(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: symbolic walks of printf_core's blocks, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_head.v (release lines
   37-44, 48-50, 57-89, 91-92, 95-97, 102-109, 113-118, 120-121, 123, 125-134, 139-141, 159, 161-163, 166-183,
   185-202, 206-215, 217, 222, 224-243, 263-269, 271-295, 297-300, 302-395, with new proofs at 302-395),
   F_printf_core_common.v (release lines 55-59, 69-70, 570, 632-633, 648-652, 661-666, 672-676, 771-772),
   F_printf_core_dir.v (release lines 297-300, 302-407, with new proofs at 302-407), F_printf_core_intc2.v (release
   lines 297, 299-335, with new proofs at 299-335), F_printf_core_t1.v (release lines 297, 299-350, with new proofs at
   299-350); the declarations at these lines keep their statements (names with the suffix _g, notations with the
   prefix p2_) and, except at the lines of new proofs, their proofs (but for zbl, below); the new proofs work over
   symbolic addresses (a walk for each block of code); the facts on addresses and code, the callee hypotheses and the
   step tactics are new; in the walks of the blocks above (sections P_head, P_dir, P_intc2 and P_t1) and in the step
   tactics mseq and p2_mk_tinv, a goal of numerals alone is closed by a boolean computation (zbl, new; a goal that
   keeps a variable or an evar goes to lia), not lia. *)
(* Modified by Theorem Labs, 2026-12: 15 Local redefinitions of tactics from Stdlib's Zify and Lia
   and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc2.v, sha256
   154ab8ce7243de3de144140502644536fb7d633e259f66ca9ab1f7f1ffea8314,
   under a new name; its walks are over the class p2env of zshared/PrintfCoreKit.v in the place of the ASan contracts'
   monadic goal, facts on shadow memory, lowest stack bound and address between the constant strings and the writable
   data, and with the memset hypothesis at one footprint; mseq is that of zshared/PrintfCoreKit.v in the place of its
   own copies, and p2_ienter and p2_ord call p2_ienter_of and p2_ord_of of that file; the local tactic p2_ileave no
   longer turns an implF goal back into the monadic goal; the instruction list comes from zshared/PrintfCoreCode.v. *)
(* Modified by Theorem Labs, 2026-12: symbolic walks of printf_core's blocks, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_pro.v (release lines
   37-44, 48-50, 57-89, 91-92, 95-97, 102-109, 113-118, 120, 127, 131, 133-136, 138-139, 142-146, 149-150, 155-157,
   159, 161-163, 166-172, 174-175, 183, 185-202, 206-215, 217, 222, 224-243, 263-269, 271-295, 298-337, with new
   proofs at 298-337), F_printf_core_common.v (release lines 55-59, 69-70, 570, 632-633, 648-652, 661-666, 672-681,
   771-772), F_printf_core_dloop.v (release lines 298-359, with new proofs at 298-359), F_printf_core_fmtu.v (release
   lines 297-298, 300-329, with new proofs at 300-329), F_printf_core_fmtu2.v (release lines 297, 299-339, with new
   proofs at 299-339), F_printf_core_t2.v (release lines 297, 299-317, with new proofs at 299-317), F_printf_core_t5.v
   (release lines 297, 299-317, with new proofs at 299-317), F_printf_core_xloop.v (release lines 298-359, with new
   proofs at 298-359), F_printf_core_p1.v (release lines 297-299, 301-362, with new proofs at 301-362),
   F_printf_core_scan.v (release lines 298-335, 337-358, with new proofs at 298-335, 337-358); the declarations at
   these lines keep their statements (names with the suffix _g, notations with the prefix p2_) and, except at the
   lines of new proofs, their proofs (but for zbl, below); the new proofs work over symbolic addresses (a walk for
   each block of code); the facts on addresses and code, the callee hypotheses and the step tactics are new; in the
   walks of the blocks above (sections P_pro, P_dloop, P_fmtu, P_fmtu2, P_t2, P_t5, P_xloop, P_p1 and P_scan) and in
   the step tactics mseq and p2_mk_tinv, a goal of numerals alone is closed by a boolean computation (zbl, new; a goal
   that keeps a variable or an evar goes to lia), not lia. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc4.v, sha256
   ed009445b40f78b71bb3762f6e90bc199f03e090609e0f394848e2c85b585cfc,
   under a new name; its walks are over the class p2env of zshared/PrintfCoreKit.v in the place of the ASan contracts'
   monadic goal, facts on shadow memory, lowest stack bound and address between the constant strings and the writable
   data, and with the memset hypothesis at one footprint; mseq is that of zshared/PrintfCoreKit.v in the place of its
   own copies, and p2_ienter and p2_ord call p2_ienter_of and p2_ord_of of that file; the local tactic p2_ileave no
   longer turns an implF goal back into the monadic goal; the instruction list comes from zshared/PrintfCoreCode.v. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; lines that got too
   long are broken; a new comment says what the modules hold; the proofs are the sources' own; the sources, in the order
   of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/PrintfCoreWalk2.v,
   sha256 a23c43fbb062bae850fa65eee2c79dc0f6e74a671836b13efb24ee761a7a5b23;
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/PrintfCoreWalk4.v,
   sha256 7dfe3d113e7ea08d9ad6d021b91b61a79235e1fe56e6786a541bc13df8eccc52. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.v, SHA-256
   deb5cf6a39de5911bd3cced70066cb8889ad1368d2a544137249a1a0846fc4c0; items without data of
   zshared/SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2_general.v,
   SHA-256 561431ca6e8b68f3e96d4951143e1f439a46a644495a5c966501cbc33ecf6592; with the module paths of this target. *)
(* 2 modules: definitions, lemmas and tactics that hold no data of the program, from
   SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2 (PCore2, PCore4). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreKit_general.

Module PCore2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StepFAndExecF.ExecF STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Set Suggest Proof Using.
Import MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem
  asan_agrees_alloc_forced_only.Lib.Tac PrintfCoreKit_general.PCore_3.
Ltac p2_ienter_with segs St implAM_from_evt := p2_ienter_of implAM_from_evt.
Ltac p2_ssp_split_with segs g___stack_chk_guard s___stack_chk_guard ssp_cells ssp_cells_eq :=
    repeat match goal with H : ssp_cells _ _ |- _ => rewrite ssp_cells_eq in H; destruct H as [? ?] end.
Ltac p2_out_ret_with segs St g___stack_chk_guard s___stack_chk_guard ssp_cells ssp_cells_eq implAM_from_evt m :=
    let st' := fresh "st" in intros [] st'; (post_call segs m; p2_ssp_split_with segs g___stack_chk_guard
      s___stack_chk_guard ssp_cells ssp_cells_eq);
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    p2_ienter_with segs St implAM_from_evt;
    try (lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
End PCore2.

Module PCore4.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StepFAndExecF.ExecF STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Set Suggest Proof Using.
Import MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem
  asan_agrees_alloc_forced_only.Lib.Tac PrintfCoreKit_general.PCore_3.
Ltac p2_ienter_with segs St implAM_from_evt := p2_ienter_of implAM_from_evt.
Ltac p2_ssp_split_with segs g___stack_chk_guard s___stack_chk_guard ssp_cells ssp_cells_eq :=
    repeat match goal with H : ssp_cells _ _ |- _ => rewrite ssp_cells_eq in H; destruct H as [? ?] end.
Ltac p2_out_ret_with segs St g___stack_chk_guard s___stack_chk_guard ssp_cells ssp_cells_eq implAM_from_evt m :=
    let st' := fresh "st" in intros [] st'; (post_call segs m; p2_ssp_split_with segs g___stack_chk_guard
      s___stack_chk_guard ssp_cells ssp_cells_eq);
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    p2_ienter_with segs St implAM_from_evt;
    try (lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
End PCore4.
