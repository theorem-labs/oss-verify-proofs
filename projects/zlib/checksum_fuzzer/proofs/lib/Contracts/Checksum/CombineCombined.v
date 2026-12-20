(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import MState Mem Cells Step Frame Arr Bytes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require Import CkBImg CkBShadow CkBIface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB Require AdlB_closed CrcB_comb CrcB_gen CrcB_cop.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Framework Require Import Spatial Scalar.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Contracts.Checksum Require Import Shadow ScalarShadow CombineABI CombineShadow.
Open Scope Z_scope.

Definition leaf op pc valid :=
  let L := Build_layout asegs pc 0 (fun m => rt_got m) (fun m => rt_shbase m) (fun r => rng_aimg r) in
  Scalar.abi ram (fun _ _ => False) valid
    (fun s r n => n = ram s /\ evtF asegs (access s)
      (ck_leaf_postA (ra s) (sp s) (gp s) (tp s) (s0 s) (s1 s) (s2 s) (s3 s)
        (s4 s) (s5 s) (s6 s) (s7 s) (s8 s) (s9 s) (s10 s) (s11 s) (fr s) (fc s) r (ram s))
      (start L s)) (args op).
Definition stacked op pc k :=
  let L := Build_layout asegs pc k (fun m => rt_got m) (fun m => rt_shbase m) (fun r => rng_aimg r) in
  A.image L (fun s q => rt_got (ram s) /\ rt_shbase (ram s) /\ ck_sh (ram s) /\
    args op s q /\ rng_aimg (access s) /\ rng_aimg_sh (access s)).

Definition image op := match op with
  | Adler => leaf op ACK_ADLCOMB (fun s => mem_inv asegs (ram s) /\ rng_aimg (access s))
  | ApplyOp => leaf op ACK_OP (fun _ => True)
  | Crc => stacked op ACK_COMBINE CK_COMBINE_STACK
  | Generate => stacked op ACK_GEN CK_GEN_STACK
  end.

Theorem verified op : contract op (image op).
Proof.
  destruct op.
  - connect_leaf AdlB_closed.adler32_combine_A.
  - connect_stack CrcB_comb.crc32_combine_proofA.
  - connect_stack CrcB_gen.crc32_combine_gen_proofA.
  - connect_leaf CrcB_cop.crc32_combine_op_proofA.
Qed.

Theorem adler32_combine_A : adler32_combine_stmtA.
Proof. unpack_adler verified. Qed.
Theorem crc32_combine_proofA : crc32_combine_stmtA.
Proof. unpack_crc verified. Qed.
Theorem crc32_combine_gen_proofA : crc32_combine_gen_stmtA.
Proof. unpack_generate verified. Qed.
Theorem crc32_combine_op_proofA : crc32_combine_op_stmtA.
Proof. unpack_apply_op verified. Qed.
