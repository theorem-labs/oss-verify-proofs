(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* fcsr0: the fcsr value with its rounding-mode field 0 (libiec61850 submission 10's Lib/Fcsr0.v, over this
   tree's Lib/FP.frm0); P1's            retypes the A text lineage's fcsr binders to it (plan (B)) *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.FP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Record fcsr0 : Type := mkFc { fcv :> bv 32; fc_ok : FP.frm0 fcv }.

Lemma fcsr0_zero_ok : FP.frm0 (Z_to_bv 32 0).
Proof. reflexivity. Qed.
Definition fcsr0_zero : fcsr0 := mkFc (Z_to_bv 32 0) fcsr0_zero_ok.
