(*         (lane B of PBL_SMALL, P6's per-code half): PblShare.P6_codes holds for both certificates, by the checker
   PblCheck.chk_all evaluated with vm_compute. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import PblShare PblPrices PblCheck.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_PblCodes () := KReplay.lz_vm "##-kC:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel8PblCheck:chk_all_okK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI3!u5o7pbl_cap!tGG1!tGf9PblPrices8pbl_P128!tI,4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0!vap!xp&!v<v256".
Local Open Scope Z_scope.

Theorem P6_codes_128 : P6_codes 128 (pbl_cap 128) 9 pbl_P128.
Proof. ltac2:(KReplay.run1z (kr_t_PblCodes ()) [] "##$vp%1g0000g001GS1!s-$eS11Q!s%4g002JO1O1S12O1!s$,S13g002oQ13O1S14Q!sk$4CQ!sM%S15g004hS16g006>g006XS17g0078S18O2g007XQ!s8$82Q13Q14Q15Q16O4Q18O3dO5o").
Qed.

Theorem P6_codes_256 : P6_codes 256 (pbl_cap 256) 11 pbl_P256.
Proof. ltac2:(KReplay.run1z (kr_t_PblCodes ()) [] "##%0p%1g0000g001GS1!s-$eS11Q!s%7g002JS12O1!s$3S13g002oQ13O1S14Q!sp$4CS15Q15!sd$!s\+S16g009FS17g006>g006XS18g0078S19O2g007XQ!s8$82Q13Q14Q16Q17O4Q19O3dO5o").
Qed.
