(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S7MemcpyBase.v, SHA-256
   b7741188096ab5ea024367305b7201445a8d8f370f5a83439185ba0983b26c32 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/S7MemcpyMIS.v, SHA-256
   f283ebe55d69c3460bdc6011c1d4f8b38393183db5d69e75031e9f7493c4c12d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U7MemcpyC1.v, SHA-256
   3ad09b701700c4e44449ade1cb914dfce441e9c6b3fd33f03936f6407285667f and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U7MemcpyMachine.v, SHA-256
   fbc489b14df32fdb5502123381e4e624bf4879908da58d083570bde236f84c88; items without data of
   asan_agrees_alloc_forced_only/S7MemcpyBase.v, asan_agrees_alloc_forced_only/S7MemcpyMIS.v,
   ubsan_agrees_alloc_forced_only/U7MemcpyC1.v, ubsan_agrees_alloc_forced_only/U7MemcpyMachine.v; names of files that
   are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/S7MemcpyMIS_general.v, SHA-256
   21417a329c086d1d5df86b15a2682681f0b7684d9e3ca284d2b01a04e429dd44; with the module paths of this target. *)
(* 5 modules: definitions, lemmas and tactics that hold no data of the program, from
   asan_agrees_alloc_forced_only.S7MemcpyBase (S7MemcpyBase);
   asan_agrees_alloc_forced_only.S7MemcpyMISAnd4More.S7MemcpyMIS (S7MemcpyAL, S7MemcpyMIS);
   ubsan_agrees_alloc_forced_only.U7MemcpyMISAnd4More.U7MemcpyC1 (U7MemcpyC1);
   ubsan_agrees_alloc_forced_only.U7MemcpyMISAnd4More.U7MemcpyMachine (U7MemcpyMachine). *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC LinuxProcessSem.State LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require
  WalkBasicsAndTraceLemmas_StepTac StoreOkAnd2More WalkBasicsAndChecksumLemmas WalkBasics LiaFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require S7MemcpyBase_general.

Module S7MemcpyBase.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC
  WalkBasicsAndTraceLemmas_StepTac.StepTac WalkBasics.RefMemcpyLib LiaFast.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac unorm_mc :=
  repeat match goal with
         | |- context [bv_unsigned (Z_to_bv 64 ?z)] =>
             lazymatch z with context [Z_to_bv 64 _] => fail | _ => rewrite (u_Z2bv z) by lia end
         end.
Section MC.
Variable bs : list byte.
Local Abbreviation b_ := (S7MemcpyBase_general.S7MemcpyBase.b_ bs).
Lemma sb_val_plain : forall k, Z_to_bv 8 (bv_unsigned (LBv (b_ k))) = b_ k.
  Proof. intros k. apply sb_byte_LBv. Qed.
End MC.
End S7MemcpyBase.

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
Ltac mlw_with mem0 dst src n bs HOK mc_lw F D jj :=
    chain_step; [reflexivity
      | eapply ((mc_lw _) _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
Ltac mlbu_with mem0 dst src n bs HOK mc_lbu F D jj :=
    chain_step; [reflexivity
      | eapply ((mc_lbu _) _ _ _ _ _ HOK) with (j := jj);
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
End S7MemcpyAL.

Module S7MemcpyMIS.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC
  StoreOkAnd2More.Hoare WalkBasicsAndChecksumLemmas.WalkTac WalkBasics.RefMemcpyLib S7MemcpyBase
  S7MemcpyBase_general.S7MemcpyBase Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac post := repeat split; gres; rwH; rewrite ?at_addi; try (f_equal; lia); try reflexivity; try solve_keeps.
Ltac sbp := apply sb_val_plain.
End S7MemcpyMIS.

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

Module U7MemcpyMachine.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.Riscv.Prelude
  LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Common.PropExec WalkBasicsAndTraceLemmas_StepTac.StepTac StoreOkAnd2More.Hoare
  WalkBasicsAndChecksumLemmas.WalkTac S7MemcpyBase S7MemcpyBase_general.S7MemcpyBase Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac mlbu_with mem0 dst src n bs HOK mc_lbu F D jj :=
    chain_step; [reflexivity
      | eapply ((mc_lbu _) _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
Ltac cond_general :=
    rwH; unfold c_eq, c_ltu, bv_eqb, bv_ltu; rewrite ?u_andi by lia; imm_norm; unorm_mc;
    first [apply Z.eqb_eq | apply Z.eqb_neq | apply Z.ltb_lt | apply Z.ltb_ge];
    rewrite ?land_3 by lia; lia.
Ltac conda := rwH; unfold at_; cond_general.
End U7MemcpyMachine.
