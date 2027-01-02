(*         (lane B of PBL_SMALL, P6's per-code half): PblShare.P6_codes holds for both certificates, by the checker
   PblCheck.chk_all evaluated with vm_compute. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import PblShare PblPrices PblCheck.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_PblCodes () := KReplay.lz_vm "##/1C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel8PblCheck:chk_all_okK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI3!u;u7pbl_cap!tMG1!tMl9PblPrices8pbl_P128!tO,4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0!vmv!y&&!vH|256".
Local Open Scope Z_scope.

Theorem P6_codes_128 : P6_codes 128 (pbl_cap 128) 9 pbl_P128.
Proof. ltac2:(KReplay.run1z (kr_t_PblCodes ()) [] "##$vp%1g0000g001MS1!s-$kS11Q!s%4g002PO1O1S12O1!s$,S13g0035Q13O1S14Q!sk$4OQ!sM%S15g0054S16g006Pg006jS17g007JS18O2g007jQ!s8$8DQ13Q14Q15Q16O4Q18O3dO5o").
Qed.

Theorem P6_codes_256 : P6_codes 256 (pbl_cap 256) 11 pbl_P256.
Proof. ltac2:(KReplay.run1z (kr_t_PblCodes ()) [] "##%0p%1g0000g001MS1!s-$kS11Q!s%7g002PS12O1!s$3S13g0035Q13O1S14Q!sp$4OS15Q15!sd$!s\+S16g009^S17g006Pg006jS18g007JS19O2g007jQ!s8$8DQ13Q14Q16Q17O4Q19O3dO5o").
Qed.
