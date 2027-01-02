(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeqApi.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Open Scope Z_scope.

 
Definition dt_of (junk2 : list byte) : Z := bv_swrap 32 (bytes_le_to_Z (firstn 4 junk2)).

Lemma dt_of_range : forall junk2, -2^31 <= dt_of junk2 < 2^31.
Proof.
  intros junk2. unfold dt_of, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  pose proof (Z.mod_pos_bound (bytes_le_to_Z (firstn 4 junk2) + 2147483648) 4294967296 ltac:(lia)). lia.
Qed.

 
Definition zr_dt (r : ZRet) (dt : Z) : ZRet :=
  mkZRet (zr_consumed r) (zr_output r) (InflateIeqApi.zs_with_dt (zr_strm r) dt) (zr_rc r).

Lemma zr_dt_strm : forall r dt, zr_strm (zr_dt r dt) = InflateIeqApi.zs_with_dt (zr_strm r) dt.
Proof. reflexivity. Qed.
Lemma zr_dt_rc : forall r dt, zr_rc (zr_dt r dt) = zr_rc r.
Proof. reflexivity. Qed.
Lemma zr_dt_consumed : forall r dt, zr_consumed (zr_dt r dt) = zr_consumed r.
Proof. reflexivity. Qed.
Lemma zr_dt_output : forall r dt, zr_output (zr_dt r dt) = zr_output r.
Proof. reflexivity. Qed.
