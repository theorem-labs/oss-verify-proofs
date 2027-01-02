(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_frameB.v, from W5A md5                                  *)
(*             ,                  , option (A) of the RT frame (            ;                    no lock involved).
   The bridges that the 5 edited node records use in place of the old (fds, fs) equality pair: each lps memory step
   of NodesA_mm keeps the RT frame (RT_iface.rt_frame: the non-VM parts and the VmMaps scalars). Same section shape and
   argument order as NodesA_mm's mdl_*_fds / mdl_*_fs, so a record's replacement term reuses that call's arguments. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA_mm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.

Section Frame.
Variables (mo : Model) (a n : word).

Lemma mdl_mmap_rw_frame : rt_frame mo (mdl_mmap_rw mo a n).
Proof. unfold rt_frame. repeat split. Qed.

Lemma mdl_fixed_frame : forall flags, rt_frame mo (mdl_fixed flags mo a n).
Proof.
  intros flags. unfold rt_frame, mdl_fixed, with_mmap_replacement, with_mmap_backing.
  destruct (mmap_noreserve_b flags); repeat split.
Qed.

Lemma mdl_munmap_frame : rt_frame mo (mdl_munmap mo a n).
Proof. unfold rt_frame. repeat split. Qed.

End Frame.
