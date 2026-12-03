(*         (lane B of PBL_SMALL, P6's per-code half): PblShare.P6_codes holds for both certificates, by the checker
   PblCheck.chk_all evaluated with vm_compute. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import PblShare PblPrices PblCheck.
Local Open Scope Z_scope.

Theorem P6_codes_128 : P6_codes 128 (pbl_cap 128) 9 pbl_P128.
Proof. apply chk_all_ok. vm_compute. reflexivity. Qed.

Theorem P6_codes_256 : P6_codes 256 (pbl_cap 256) 11 pbl_P256.
Proof. apply chk_all_ok. vm_compute. reflexivity. Qed.
