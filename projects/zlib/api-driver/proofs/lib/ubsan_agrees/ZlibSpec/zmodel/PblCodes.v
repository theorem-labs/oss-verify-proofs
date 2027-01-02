(*         (lane B of PBL_SMALL, P6's per-code half): PblShare.P6_codes holds for both certificates, by the checker
   PblCheck.chk_all evaluated with vm_compute. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import PblShare PblPrices PblCheck.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_PblCodes () := KReplay.lz_vm "##-pC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel8PblCheck:chk_all_okK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI3!u6p7pbl_cap!tHG1!tHg9PblPrices8pbl_P128!tJ,4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0!vcq!xs&!v>w256".
Local Open Scope Z_scope.

Theorem P6_codes_128 : P6_codes 128 (pbl_cap 128) 9 pbl_P128.
Proof. ltac2:(KReplay.run1z (kr_t_PblCodes ()) [] "##$vp%1g0000g001HS1!s-$fS11Q!s%4g002KO1O1S12O1!s$,S13g0030Q13O1S14Q!sk$4EQ!sM%S15g004jS16g006Ag006[S17g007;S18O2g007[Q!s8$85Q13Q14Q15Q16O4Q18O3dO5o").
Qed.

Theorem P6_codes_256 : P6_codes 256 (pbl_cap 256) 11 pbl_P256.
Proof. ltac2:(KReplay.run1z (kr_t_PblCodes ()) [] "##%0p%1g0000g001HS1!s-$fS11Q!s%7g002KS12O1!s$3S13g0030Q13O1S14Q!sp$4ES15Q15!sd$!s\+S16g009JS17g006Ag006[S18g007;S19O2g007[Q!s8$85Q13Q14Q16Q17O4Q19O3dO5o").
Qed.
