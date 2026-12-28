(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/CkAIface.v (lines 15, 32-36, 38-40, 121-128: amem, ck_leaf_postA, ck_entry, crc32_combine_op_stmtA); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/CkAImg.v (line 115: ACK_OP), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
(** * Contracts of crc32_combine_op, ASan family

    One module per case.  Each module's [<case>_c] is the contract over the image's segments [segs] and the
    function's address [k1] (it uses no field of the family's symbol record [SY]); the sentences about the image
    that the contract uses are stated over the same.
    Framework: OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
Import ListNotations.
Local Coercion zw : Z >-> bv.
(* a parameter that stands for a nat numeral (a byte count) *)
Local Coercion Z.to_nat : Z >-> nat.

Module crc32_combine_op.
Section Img.
Context (segs : list Segment) (SY : AsanS.t) (k1 : Z).
Local Open Scope Z_scope.
Notation amem := (word -> option byte).
Local Open Scope Z_scope.
Notation ck_entry pc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m :=
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      FR (Z_to_bv 64 pc) fc None m (seg_rom segs)).
Section B1.
  Local Open Scope Z_scope.
  Definition ACK_OP : Z := k1.
End B1.
Section B2.
  Local Open Scope Z_scope.
  Definition ck_leaf_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (FR : bvmap 5 word) (fc : bv 32) (res : Z) (m : amem) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR (ret_pc ra) fc None m (seg_rom segs).
  Definition crc32_combine_op_c : Prop :=
    forall (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : amem) (crc1 crc2 op : Z),
    a0 = Z_to_bv 64 crc1 -> a1 = Z_to_bv 64 crc2 -> a2 = Z_to_bv 64 op ->
    0 <= crc1 < 2^32 -> 0 <= crc2 < 2^64 -> 0 <= op < 2^64 -> op mod 2^32 <> 0 ->
    evtF segs RNG (ck_leaf_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (crc32_combine_op crc1 crc2 op) m)
         (ck_entry ACK_OP ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m).
End B2.
End Img.
End crc32_combine_op.
