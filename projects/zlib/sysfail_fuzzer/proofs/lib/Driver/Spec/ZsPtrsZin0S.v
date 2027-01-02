(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import ZSLayout.
Local Open Scope Z_scope.

 
Definition zin0 (zp : zs_ptrs) : zs_ptrs :=
  ZSP 0 (zp_out zp) (zp_zalloc zp) (zp_zfree zp) (zp_opaque zp) (zp_reserved zp) (zp_msg zp).

Lemma zin0_in : forall zp, zp_in (zin0 zp) = 0.
Proof. reflexivity. Qed.
Lemma zin0_out : forall zp, zp_out (zin0 zp) = zp_out zp.
Proof. reflexivity. Qed.
Lemma zin0_zalloc : forall zp, zp_zalloc (zin0 zp) = zp_zalloc zp.
Proof. reflexivity. Qed.
Lemma zin0_zfree : forall zp, zp_zfree (zin0 zp) = zp_zfree zp.
Proof. reflexivity. Qed.
Lemma zin0_msg : forall zp, zp_msg (zin0 zp) = zp_msg zp.
Proof. reflexivity. Qed.
