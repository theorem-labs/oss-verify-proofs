(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Arr Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Framework Require Import Spatial Scalar.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.Contracts.Checksum Require Shadow.
Open Scope Z_scope.


Module A.
Import Shadow.
Section Call.
Variable L : layout.
Definition valid s :=
  mem_inv (segments L) (ram s) /\ stk (segments L) (ram s) (lo s) (bv_unsigned (sp s)) /\
  lo s <= bv_unsigned (sp s) - depth L /\ KHIGH <= lo s /\
  rng (access s) (lo s) (bv_unsigned (sp s) - lo s).
Definition image {Q} (args : call -> Q -> Prop) :=
  Scalar.abi ram (writes L) valid (returned L) args.

Lemma frame s r n : valid s -> returned L s r n -> modifies (writes L s) (ram s) n.
Proof.
  intros _ (ms & Run & Post & <-).
  destruct Post as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & n & -> & W & _).
  intros x X. apply W. split; [exact X|exact I].
Qed.
End Call.
End A.
