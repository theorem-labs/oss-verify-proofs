(*                          (api r2          ASAN, pin         , lps         ;                         ,           
         ): D17b/DUA/Tr2/Sp/HookCiInstA.v, the r2 port of the 11-15 C2 D17b/DUA/Sp/HookCiInstA.v (        copy md5
   ac4bf1b2fd0243be9b37f4221eb7402b, replay 0): hook_ciA_drv discharges HCI = A_hookStmt.hook_ciA at aci = ADslRanges.drv_img_ranges.
   Paths by port_r4 +            (         ); the hook cells' range = r2 drv_img_ranges' stage row by AddrA names
   (                       ); no statement changed. The comment below keeps the 11-15 history. Symbol plus offset only. *)
(* reloc14 09d5367d1774d4069bea226ad23710a8 *)
(*        (ASan arms 14 / 24, r0 PROOF           ): the instance of A_hookStmt.hook_ciA, the Section hypothesis HCI of
   arm 14 (DUA/Sp/A_new14TA) and arm 24 (DUA/Sp/A24A), at the allocator instance's client ranges
   aci AI = ADslRanges.drv_img_ranges (EkitPresA's instance): the zalloc hook's two counters (fa_n,       inside
   PAEF_BLOCK .. + 24) and         (PAEF_EXT .. + 4096) all lie in dsl.o's read_stage .. libunwind's log flags range
   (11-15 image literals;                here the r2 stage row by AddrA names, see the proof).
                           (ACI_STAGE option (b),          ): that row's start moved down; only the literal
   changes. *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.   (*                addr! *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.
Import ListNotations.
Open Scope Z_scope.

Lemma hook_ciA_drv : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges.
Proof.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA, PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX.
  assert (IN : In (addr! (AddrA.d__ZN7__ubsan11ubsan_flagsE + 8), addr! (AddrA.d__ZZ8logDWARFE3log + 2)) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges)
    by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [In];
        repeat (first [left; reflexivity | right])).
  split; [| split]; exists (addr! (AddrA.d__ZN7__ubsan11ubsan_flagsE + 8), addr! (AddrA.d__ZZ8logDWARFE3log + 2)); (split; [exact IN| cbn [fst snd]; lia]).
Qed.
