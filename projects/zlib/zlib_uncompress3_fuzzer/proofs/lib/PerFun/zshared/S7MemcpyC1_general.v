(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/S7MemcpyC1.v, SHA-256
   0cc848504dc3479e65770a76336338510b355cfa317d03cde9ecc54ac215b9fc and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/S7MemcpyC2.v, SHA-256
   4365e46a61205574f9f41d2589e0880fa93e043bf3a424cb60cea1bbf7828d36 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/S7MemcpyC3.v, SHA-256
   74d8a02458a4c572a21f04a703eac4580e09b52f20b71536c59c7b6d85730535 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/S7MemcpyMIS.v, SHA-256
   7d2f352f6bcf61a13f5c55ef62da1184bf37ac92c6b1dcd9eebafb72cdef2a08 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/U7MemcpyC1.v, SHA-256
   2fff46dbe0be391860b62496c4b17b6991bb2f90817ecb7f10ee356e8ce42e2f and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/U7MemcpyC2.v, SHA-256
   271d4582e475cdc03a57eb0d9dd06b6ccaa8625ca0beb76ba9724fa253aa0db3 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/U7MemcpyC3.v, SHA-256
   797f20a62b078e66a3fdc4f16a635d7663d1b4c649bb7b492fa601b0882abd78 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/U7MemcpyMIS.v, SHA-256
   1ae6102f07af8eb7c644e89dd5843e4c4224ade443cef58393991ea24eb55eb1; items without data of
   ubsan_agrees_alloc_forced_only/UnpW/S7MemcpyC1.v, ubsan_agrees_alloc_forced_only/UnpW/S7MemcpyC2.v,
   ubsan_agrees_alloc_forced_only/UnpW/S7MemcpyC3.v, ubsan_agrees_alloc_forced_only/UnpW/S7MemcpyMIS.v,
   ubsan_agrees_alloc_forced_only/UnpW/U7MemcpyC1.v, ubsan_agrees_alloc_forced_only/UnpW/U7MemcpyC2.v,
   ubsan_agrees_alloc_forced_only/UnpW/U7MemcpyC3.v, ubsan_agrees_alloc_forced_only/UnpW/U7MemcpyMIS.v; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/S7MemcpyC1_general.v, SHA-256
   49e3e94a07cb658dfd80181bed8f7cee68ffa627c273ae0f26fb0cf8e504d30a; with the module paths of this target. *)
(* 8 modules: definitions, lemmas and tactics that hold no data of the program, from UnpW.S7MemcpyMISAnd4More.S7MemcpyC1
   (S7MemcpyC1); UnpW.S7MemcpyMISAnd4More.S7MemcpyC2 (S7MemcpyC2); UnpW.S7MemcpyMISAnd4More.S7MemcpyC3 (S7MemcpyC3);
   UnpW.S7MemcpyMISAnd4More.S7MemcpyMIS (S7MemcpyAL); UnpW.U7MemcpyMISAnd4More.U7MemcpyC1 (U7MemcpyC1);
   UnpW.U7MemcpyMISAnd4More.U7MemcpyC2 (U7MemcpyC2); UnpW.U7MemcpyMISAnd4More.U7MemcpyC3 (U7MemcpyC3);
   UnpW.U7MemcpyMISAnd4More.U7MemcpyMIS (U7MemcpyAL). *)
From LinuxProcessSemantics Require LinuxProcessSem.State LinuxProcessSem.Run LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC.
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require
  WalkBasicsAndTraceLemmas_StepTac StoreOkAnd2More WalkBasicsAndChecksumLemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require S7MemcpyBase_general.

Module S7MemcpyC1.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import WalkBasicsAndTraceLemmas_StepTac.StepTac StoreOkAnd2More.Hoare
  WalkBasicsAndChecksumLemmas.WalkTac S7MemcpyBase_general.S7MemcpyBase Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
  Ltac mlw_with mem0 dst src n bs HOK mc_lw F D jj :=
    chain_step; [reflexivity
      | eapply ((mc_lw _) _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
Ltac msw_with mem0 dst src n bs HOK mc_sw F D kk valtac :=
    S7MemcpyBase_general.S7MemcpyAL.mk_at_with mem0 dst bs kk;
    chain_step; [reflexivity
      | eapply ((mc_sw _) _ _ _ _ _ HOK) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia
        | gres; rwH; reflexivity | valtac | lia | lia]
      | step_simpl].
Ltac msb_with mem0 dst src n bs HOK mc_sb F D kk valtac :=
    S7MemcpyBase_general.S7MemcpyAL.mk_at_with mem0 dst bs kk;
    chain_step; [reflexivity
      | eapply ((mc_sb _) _ _ _ _ _ HOK) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia
        | gres; rwH; reflexivity | valtac | lia | lia]
      | step_simpl].
Ltac m24_with mem0 dst src n bs HOK merge_s24 := eapply (merge_s24 _ _ _ _ _ HOK); [reflexivity | lia | lia | lia |
  lia].
End S7MemcpyC1.

Module S7MemcpyC2.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac m16_with mem0 dst src n bs HOK merge_s16 := eapply (merge_s16 _ _ _ _ _ HOK); [reflexivity | lia | lia | lia |
  lia].
End S7MemcpyC2.

Module S7MemcpyC3.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac m8_with mem0 dst src n bs HOK merge_s8 := eapply (merge_s8 _ _ _ _ _ HOK); [reflexivity | lia | lia | lia | lia].
End S7MemcpyC3.

Module S7MemcpyAL.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC
  WalkBasicsAndTraceLemmas_StepTac.StepTac StoreOkAnd2More.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  S7MemcpyBase_general.S7MemcpyBase Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac mlbu_with mem0 dst src n bs HOK mc_lbu F D jj :=
    chain_step; [reflexivity
      | eapply ((mc_lbu _) _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
End S7MemcpyAL.

Module U7MemcpyC1.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import WalkBasicsAndTraceLemmas_StepTac.StepTac StoreOkAnd2More.Hoare
  WalkBasicsAndChecksumLemmas.WalkTac S7MemcpyBase_general.S7MemcpyBase Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
  Ltac mlw_with mem0 dst src n bs HOK mc_lw F D jj :=
    chain_step; [reflexivity
      | eapply ((mc_lw _) _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
Ltac msw_with mem0 dst src n bs HOK mc_sw F D kk valtac :=
    S7MemcpyBase_general.S7MemcpyAL.mk_at_with mem0 dst bs kk;
    chain_step; [reflexivity
      | eapply ((mc_sw _) _ _ _ _ _ HOK) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia
        | gres; rwH; reflexivity | valtac | lia | lia]
      | step_simpl].
Ltac msb_with mem0 dst src n bs HOK mc_sb F D kk valtac :=
    S7MemcpyBase_general.S7MemcpyAL.mk_at_with mem0 dst bs kk;
    chain_step; [reflexivity
      | eapply ((mc_sb _) _ _ _ _ _ HOK) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia
        | gres; rwH; reflexivity | valtac | lia | lia]
      | step_simpl].
Ltac m24_with mem0 dst src n bs HOK merge_s24 := eapply (merge_s24 _ _ _ _ _ HOK); [reflexivity | lia | lia | lia |
  lia].
End U7MemcpyC1.

Module U7MemcpyC2.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac m16_with mem0 dst src n bs HOK merge_s16 := eapply (merge_s16 _ _ _ _ _ HOK); [reflexivity | lia | lia | lia |
  lia].
End U7MemcpyC2.

Module U7MemcpyC3.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac m8_with mem0 dst src n bs HOK merge_s8 := eapply (merge_s8 _ _ _ _ _ HOK); [reflexivity | lia | lia | lia | lia].
End U7MemcpyC3.

Module U7MemcpyAL.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC
  WalkBasicsAndTraceLemmas_StepTac.StepTac StoreOkAnd2More.Hoare WalkBasicsAndChecksumLemmas.WalkTac
  S7MemcpyBase_general.S7MemcpyBase Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac mlbu_with mem0 dst src n bs HOK mc_lbu F D jj :=
    chain_step; [reflexivity
      | eapply ((mc_lbu _) _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
End U7MemcpyAL.
