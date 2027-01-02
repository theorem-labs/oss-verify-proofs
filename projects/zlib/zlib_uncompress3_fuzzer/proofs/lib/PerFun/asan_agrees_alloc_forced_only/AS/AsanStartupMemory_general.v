(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 2 section lemmas. Addresses of this
   build written as names of its symbol module, Symbols.Asan. *)
(* Modified by Theorem Labs, 2026-12: its 2 redefinitions of
   zify_convert_to_euclidean_division_equations_flag made Local. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 12 section lemmas. Addresses of this
   build written as names of its symbol module, Symbols.Asan. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 8 section lemmas. Addresses of this build written as names of its symbol module, Symbols.Asan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 4 section lemmas. Addresses of this build written as names of its symbol module, Symbols.Asan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 5 section lemmas. Addresses of this build written as names of its symbol module, Symbols.Asan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 14 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 1 section lemma. *)
(* Modified by Theorem Labs, 2026-12: 10 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; 8 comments are removed in the modules AsanIMemcpy (1),
   AsanMemIsZero (1), AsanMemcpyAL (1), AsanMemcpyMIS (1), AsanMemcpyC1 (1), AsanMemcpyC2 (1), AsanMemcpyC3 (1),
   AsanMemcpy (1); a new comment says what the modules hold; the proofs are the sources' own; the sources, in the order
   of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanIMemcpy.v,
   sha256 095d798a6783c4b4f2b29ae33f9be23ca640bc83b81242862865723c3a1deedc;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanMemIsZero.v,
   sha256 b45752a89ca926fb602bf83cb05939b5aa7281fbaa476888c4f2791ea49ca0c6;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanMemcpyAL.v,
   sha256 6198ecb84083e4d54b977af7293e56589d0c9d389235f003d190810df7df41f6;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanMemcpyMIS.v,
   sha256 5d099e7104fae41fa8a16011013108f271a0ae50b4aa5343d87aee40cb5f8353;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanMemcpyC1.v,
   sha256 fa5c6447263e32b22d3ffc846f864d6f5e2c226ec1ecb0a3f37805e091eae00c;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanMemcpyC2.v,
   sha256 6b5fa893c49a2e6d14cb3a3dd4b18cab6dc816e24b3f0fafffbcd9f3d345a6ce;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanMemcpyC3.v,
   sha256 167dc3532ab04128f91cb3eec8c79e921883a956b75fea83bdba79a4c3fcfa33;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanMemcpy.v,
   sha256 c30c3fe1d57d22c6b3dbb6a768e1ae1a7d763325016e6f0ea0edd513215306d6;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanMemset1.v,
   sha256 c02269d5fc993677778149b503fd71f5bdcf822a14f4ea389e2db1b14d520fe8;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanMemset.v,
   sha256 da85ca92d2710abc24cc8c85fe7690adc4969fc902446b81af5c71d22ce4d213. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartupMemory.v, SHA-256
   f7c71f6b683f7bc16f874034ed4cedd3dbc994458aa2da3135a8e6e992e205c5; items without data of
   asan_agrees_alloc_forced_only/AS/AsanStartupMemory.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartupMemory_general.v,
   SHA-256 2eb0ba3370ceae148bddb32d3a91a96074514c2abca9627e3604139166f1eef9; with the module paths of this target. *)
(* 5 modules: definitions, lemmas and tactics that hold no data of the program, from AsanStartupMemory (AsanMemIsZero,
   AsanMemcpyAL, AsanMemcpyC1, AsanMemcpyC2, AsanMemcpyC3). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool micromega.Zify.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanTraceLemmasAndSymbolicSteps_DrainSim RefMemcpyLibAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require
  BothStartupMemoryAndFunctionSummaries_general
  S7MemcpyBase_general.

Module AsanMemIsZero.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC
  Common.PropExec.
Unset Lia Cache.
Unset Nia Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Section MEMISZERO.
Variables beg sp : word.
Local Abbreviation dAB := (BothStartupMemoryAndFunctionSummaries_general.BothMemIsZero.dAB beg).
Variable N : Z.
Local Abbreviation dAE := (BothStartupMemoryAndFunctionSummaries_general.BothMemIsZero.dAE beg N).
Hypothesis HN : (0 <= N <= 2 ^ 40)%Z.
Hypothesis Hsp : (16 <= bv_unsigned sp)%Z.
#[local] Abbreviation B := (bv_unsigned beg).
Lemma dAB_range : (0 <= dAB <= 7)%Z.
  Proof using beg. ltac2:(PinC.pin_clear [@beg; @HCODE]). unfold dAB. pose proof (Z.mod_pos_bound (B + 7) 8 ltac:(lia)).
    lia. Qed.
Lemma dAE_range : (N - 7 <= dAE <= N)%Z /\ (0 <= B + dAE)%Z.
  Proof using beg sp N HN Hsp. ltac2:(PinC.pin_clear [@beg; @sp; @N; @HN; @Hsp; @HCODE]).
    unfold dAE. pose proof (u64_range beg). pose proof (Z.mod_pos_bound (B + N) 8 ltac:(lia)).
    pose proof (Z.div_mod (B + N) 8 ltac:(lia)). nia.
  Qed.
End MEMISZERO.
End AsanMemIsZero.

Module AsanMemcpyAL.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC
  AsanTraceLemmasAndSymbolicSteps_DrainSim.StepTac RefMemcpyLibAnd4More.Hoare RefMemcpyLibAnd4More.WalkTac
    S7MemcpyBase_general.S7MemcpyBase
  Stdlib.micromega.Zify.
Unset Lia Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac mlw_with mem0 dst src n bs HOK mc_lw F D jj :=
    chain_step; [reflexivity
      | eapply (mc_lw _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
Ltac mlbu_with_general mem0 dst src n bs HOK mc_lbu F D jj :=
    chain_step; [reflexivity
      | eapply (mc_lbu _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
Ltac msw_with_general mem0 dst src n bs HOK mc_sw F D kk valtac :=
    S7MemcpyBase_general.S7MemcpyAL.mk_at_with mem0 dst bs kk;
    chain_step; [reflexivity
      | eapply (mc_sw _ _ _ _ _ HOK) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia
        | gres; rwH; reflexivity | valtac | lia | lia]
      | step_simpl].
Ltac msb_with_general mem0 dst src n bs HOK mc_sb F D kk valtac :=
    S7MemcpyBase_general.S7MemcpyAL.mk_at_with mem0 dst bs kk;
    chain_step; [reflexivity
      | eapply (mc_sb _ _ _ _ _ HOK) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia
        | gres; rwH; reflexivity | valtac | lia | lia]
      | step_simpl].
End AsanMemcpyAL.

Module AsanMemcpyC1.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac m24_with_general mem0 dst src n bs HOK merge_s24 := eapply (merge_s24 _ _ _ _ _ HOK); [reflexivity | lia | lia |
  lia | lia].
End AsanMemcpyC1.

Module AsanMemcpyC2.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac m16_with_general mem0 dst src n bs HOK merge_s16 := eapply (merge_s16 _ _ _ _ _ HOK); [reflexivity | lia | lia |
  lia | lia].
End AsanMemcpyC2.

Module AsanMemcpyC3.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac m8_with_general mem0 dst src n bs HOK merge_s8 := eapply (merge_s8 _ _ _ _ _ HOK); [reflexivity | lia | lia | lia |
  lia].
End AsanMemcpyC3.
