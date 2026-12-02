(*                      (                      ; api r2          ASAN+UBSAN, pin                     , lps         ):
   D17b/DUAU/Tr2/Sp/HookCiInstA.v, the AU port of the 11-15 text D17b/Both/DUA/Sp/HookCiInstA.v (      unreplayed copy, md5
                                   ) by            (                , TOOLS         ,            ): module paths only.
   RETARGET (         ): the one literal row, the 11-15 drv_img_ranges bss row, is written as the AU ADslRanges row BY NAME,
   (addr! (AddrAU.d__ZN7__ubsan11ubsan_flagsE + 8), addr! (AddrAU.d__ZZ8logDWARFE3log + 2)) = ubsan_flags' last 16 bytes,
   read_stage .. libunwind's log flags (the same objects as 11-15; the hook cells renamed     * -> tramp_*: DAUImg's
   PAEF_BLOCK = AddrAU.d_tramp_armed, PAEF_EXT = AddrAU.d_tramp_ext). Statement unchanged (HCI = A_hookStmt.hook_ciA at the
   instance's client ranges). *)
(* g-residue (               ),           ;                         the both twin of                      (md5         ):
   rule 2; body whole paths to twinned texts given `Both.`: AsanW.ADslRanges 3, DUA.Zi.A_hookStmt 2; three literals moved
   ([a1115] values). *)
(*        (ASan arms 14 / 24, r0 PROOF           ): the instance of A_hookStmt.hook_ciA, the Section hypothesis HCI of
   arm 14 (DUA/Sp/A_new14TA) and arm 24 (DUA/Sp/A24A), at the allocator instance's client ranges
   aci AI = ADslRanges.drv_img_ranges (EkitPresA's instance): the zalloc hook's two counters (fa_n,       inside
   PAEF_BLOCK .. + 24) and         (PAEF_EXT .. + 4096) all lie in dsl.o's read_stage .. libunwind's log flags range.
                           (ACI_STAGE option (b)): that row now starts 16 bytes lower; only the literal changes. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
Import ListNotations.
Open Scope Z_scope.

Lemma hook_ciA_drv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges.
Proof.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA, PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX.
  assert (IN : In (addr! (AddrAU.d__ZN7__ubsan11ubsan_flagsE + 8), addr! (AddrAU.d__ZZ8logDWARFE3log + 2))
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges)
    by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [In];
        repeat (first [left; reflexivity | right])).
  split; [| split]; exists (addr! (AddrAU.d__ZN7__ubsan11ubsan_flagsE + 8), addr! (AddrAU.d__ZZ8logDWARFE3log + 2));
    (split; [exact IN| cbn [fst snd]; lia]).
Qed.
