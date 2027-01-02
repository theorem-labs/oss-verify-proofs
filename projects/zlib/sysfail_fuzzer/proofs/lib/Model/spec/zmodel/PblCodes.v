(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import PblShare PblPrices PblCheck.
Local Open Scope Z_scope.

Theorem P6_codes_128 : P6_codes 128 (pbl_cap 128) 9 pbl_P128.
Proof. apply chk_all_ok. vm_compute. reflexivity. Qed.

Theorem P6_codes_256 : P6_codes 256 (pbl_cap 256) 11 pbl_P256.
Proof. apply chk_all_ok. vm_compute. reflexivity. Qed.
