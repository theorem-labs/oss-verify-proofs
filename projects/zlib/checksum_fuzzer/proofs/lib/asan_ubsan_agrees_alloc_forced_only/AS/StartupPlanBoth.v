(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two. Addresses of this build written as names of its symbol
   module, Symbols.AsanUbsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanPlan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition startup_plan_both_brkfail1 : plan :=
  PRun []
  (PMmap
  (PSpin )
  (PGhost (eaddz (escale 4096 (EVar 395)) 4096) (ELit 4096)
  (PRun []
  (PMprotect
  (PSpin )
  (PRun []
  (PMmap
  (PSpin )
  (PGhost (escale 4096 (EVar 396)) (ELit 4096)
  (PIntro 1 1
  (PGhost (escale 4096 (EVar 397)) (ELit 4096)
  (PRun []
  (PX XIMemset []
  (PRun []
  (PX XIMemset []
  (PRun [Symbols.AsanUbsan.s_asan_module_ctor_pc]
  (PBump 437
  (PHavoc [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat
  (PFog 0 8192
  (PFog 1 8192
  (PShDisj (escale 4096 (EVar 396)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PShDisj (escale 4096 (EVar 396)) (ELit 4096) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 395)) (ELit 8192) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PShDisj (escale 4096 (EVar 395)) (ELit 8192) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 397)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PShDisj (escale 4096 (EVar 397)) (ELit 4096) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 394)) (ELit 8192) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PShDisj (escale 4096 (EVar 394)) (ELit 8192) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 377)) (ELit 11571200) (escale 4096 (EVar 396)) (ELit 4096)
  (PShDisj (escale 4096 (EVar 377)) (ELit 11571200) (escale 4096 (EVar 395)) (ELit 8192)
  (PShDisj (escale 4096 (EVar 310)) (ELit 4096) (escale 4096 (EVar 396)) (ELit 4096)
  (PShDisj (escale 4096 (EVar 310)) (ELit 4096) (escale 4096 (EVar 395)) (ELit 8192)
  (PShDisj (escale 4096 (EVar 245)) (ELit 4096) (escale 4096 (EVar 396)) (ELit 4096)
  (PShDisj (escale 4096 (EVar 245)) (ELit 4096) (escale 4096 (EVar 395)) (ELit 8192)
  (PShDisj (escale 4096 (EVar 228)) (ELit 65536) (escale 4096 (EVar 396)) (ELit 4096)
  (PShDisj (escale 4096 (EVar 228)) (ELit 65536) (escale 4096 (EVar 395)) (ELit 8192)
  (PShDisj (escale 4096 (EVar 227)) (ELit 4096) (escale 4096 (EVar 396)) (ELit 4096)
  (PShDisj (escale 4096 (EVar 227)) (ELit 4096) (escale 4096 (EVar 395)) (ELit 8192)
  (PShDisj (eaddz (eadd (escale 4096 (EVar 208)) (escale (-4096) (EVar 209))) 137439019008) (ELit 4096) (escale 4096 (EVar 396)) (ELit 4096)
  (PShDisj (eaddz (eadd (escale 4096 (EVar 208)) (escale (-4096) (EVar 209))) 137439019008) (ELit 4096) (escale 4096 (EVar 395)) (ELit 8192)
  (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (escale 4096 (EVar 396)) (ELit 4096)
  (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (escale 4096 (EVar 395)) (ELit 8192)
  (PShDisj (escale 4096 (EVar 78)) (ELit 65536) (escale 4096 (EVar 396)) (ELit 4096)
  (PShDisj (escale 4096 (EVar 78)) (ELit 65536) (escale 4096 (EVar 395)) (ELit 8192)
  (PShDisj (escale 4096 (EVar 395)) (ELit 8192) (escale 4096 (EVar 396)) (ELit 4096)
  (PGhost (escale 4096 (EVar 394)) (ELit 8192)
  (PGhost (escale 4096 (EVar 397)) (ELit 4096)
  (PUnvis (eaddz (escale 4096 (EVar 395)) 4096) (ELit 4096)
  (PUnvis (escale 4096 (EVar 396)) (ELit 4096)
  (PFact (KDisj (SA (escale 4096 (EVar 394)) 0) (ELit 8192) (SA (ELit 2147446784) 0) (ELit 17592186048512))
  (PFact (KDisj (SA (escale 4096 (EVar 395)) 0) (ELit 8192) (SA (ELit 2147446784) 0) (ELit 17592186048512))
  (PFact (KDisj (SA (escale 4096 (EVar 396)) 0) (ELit 4096) (SA (ELit 2147446784) 0) (ELit 17592186048512))
  (PFact (KDisj (SA (escale 4096 (EVar 397)) 0) (ELit 4096) (SA (ELit 2147446784) 0) (ELit 17592186048512))
  (PFact (KRange (EVar 394) 1527 524277)
  (PFact (KRange (EVar 395) 1 34359736319)
  (PFact (KRange (EVar 396) 1 34359736319)
  (PFact (KRange (EVar 397) 1 34359736319)
  (PHavocBrk 0x5f7000 0x805f9000
  (PFact (KRange (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 344))) 3935) 0 4095)
  (PFact (KRange (EVar 344) 0 1)
  (PHandoff 0 ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_both_qc2 : plan :=
  PRun []
  (PX XMemcpy []
  (PFact (KRange (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 344))) 3935) 0 4095)
  (PFact (KRange (EVar 344) 0 1)
  (PHandoff 12 )))).

Definition startup_plan_both_tail3 : plan :=
  PRun [Symbols.AsanUbsan.s__ZN11__sanitizer26GetThreadStackTopAndBottomEbPmS0__p90]
  (PFresh 10 12 (Some (e_pd))
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 377)) (ELit 11571200) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 377)) (ELit 11571200) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun [Symbols.AsanUbsan.s____interceptor_memcpy_p94]
  (PSplit e_atr8 17592186044384
  (startup_plan_both_qc2)
  (PSplit e_atr8 17592186044385
   (PRespell 13 (ELit 17594333495289)
    (PRespell 14 (ELit 17594333495289)
    (startup_plan_both_qc2)))
   (PSplit e_atr8 17592186044386
    (PRespell 13 (ELit 17594333495290)
     (PRespell 14 (ELit 17594333495290)
     (startup_plan_both_qc2)))
    (PSplit e_atr8 17592186044387
     (PRespell 13 (ELit 17594333495291)
      (PRespell 14 (ELit 17594333495291)
      (startup_plan_both_qc2)))
     (PSplit e_atr8 17592186044388
      (PRespell 13 (ELit 17594333495292)
       (PRespell 14 (ELit 17594333495292)
       (startup_plan_both_qc2)))
      (PSplit e_atr8 17592186044389
       (PRespell 13 (ELit 17594333495293)
        (PRespell 14 (ELit 17594333495293)
        (startup_plan_both_qc2)))
       (PSplit e_atr8 17592186044390
        (PRespell 13 (ELit 17594333495294)
         (PRespell 14 (ELit 17594333495294)
         (startup_plan_both_qc2)))
        (PRespell 13 (ELit 17594333495295)
         (PRespell 14 (ELit 17594333495295)
         (startup_plan_both_qc2)))))))))))))))))))).

Definition startup_plan_both_s2A4 : plan :=
  PBump 344
  (startup_plan_both_tail3).

Definition startup_plan_both_place5 : plan :=
  PShDisj (escale 4096 (EVar 228)) (ELit 65536) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 228)) (ELit 65536) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 245)) (ELit 4096) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 245)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XMemIsZero []
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 310)) (ELit 4096) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 310)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 311)) (ELit 4096) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 311)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PShDisj (escale 4096 (EVar 310)) (ELit 4096) (escale 4096 (EVar 311)) (ELit 4096)
  (PShDisj (escale 4096 (EVar 245)) (ELit 4096) (escale 4096 (EVar 311)) (ELit 4096)
  (PShDisj (escale 4096 (EVar 228)) (ELit 65536) (escale 4096 (EVar 311)) (ELit 4096)
  (PShDisj (escale 4096 (EVar 227)) (ELit 4096) (escale 4096 (EVar 311)) (ELit 4096)
  (PShDisj (eaddz (eadd (escale 4096 (EVar 208)) (escale (-4096) (EVar 209))) 137439019008) (ELit 4096) (escale 4096 (EVar 311)) (ELit 4096)
  (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (escale 4096 (EVar 311)) (ELit 4096)
  (PShDisj (escale 4096 (EVar 78)) (ELit 65536) (escale 4096 (EVar 311)) (ELit 4096)
  (PSys YMunmap
  (PHandoff 11 ))))))))))))))))))))))))))))))))))))).

Definition startup_plan_both_segA : plan :=
  PRun [Symbols.AsanUbsan.s__ZN11__sanitizer24GetMaxUserVirtualAddressEv_p34]
  (PX XMaxVA []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun [Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv_p15c]
  (PDropRange (ELit Symbols.AsanUbsan.s__ZL11ioctl_table) (ELit 0x12b0)
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 208)) (ELit 137439023104) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 208)) (ELit 137439023104) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun [Symbols.AsanUbsan.s__ZN11__sanitizer20ReservedAddressRange11InitAlignedEmmPKc_p58]
  (PFresh 9 12 None
  (PRun []
  (PMmapIn
  (PSpin )
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 226)) (ELit 8388608) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 226)) (ELit 8388608) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 227)) (ELit 4096) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 227)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun []
  (PMmap
  (PSpin )
  (PCase2 (EVar 228) 524263
  (startup_plan_both_place5)
  (PExt 2 [EVar 228]
   (startup_plan_both_place5)))))))))))))))
  (PSpin )))))))))))))))).

Definition startup_plan_both_segB : plan :=
  PSplit (EVar 6) 10
  (startup_plan_both_s2A4)
  (startup_plan_both_s2A4).

Definition startup_plan_both_segC : plan :=
  PSplit (EVar 5) 524277
  (PExt 4 []
   (PGhost (escale 4096 (EVar 394)) (ELit 8192)
   (PRun []
   (PSys YBrk
   (PRun []
   (PBrk2
   (startup_plan_both_brkfail1)
   (PRun []
    (PMmapIn
    (PSpin )
    (PIntro 1 1
    (PGhost (eaddz (escale 4096 (EVar 395)) 4096) (ELit 4096)
    (PIntro 1 1
    (PGhost (escale 4096 (EVar 396)) (ELit 4096)
    (PRun []
    (PMmap
    (PSpin )
    (PGhost (escale 4096 (EVar 397)) (ELit 4096)
    (PRun []
    (PX XIMemset []
    (PRun []
    (PX XIMemset []
    (PRun [Symbols.AsanUbsan.s_asan_module_ctor_pc]
    (PBump 437
    (PHavoc [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat
    (PFog 0 8192
    (PFog 1 8192
    (PShDisj (escale 4096 (EVar 396)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
    (PShDisj (escale 4096 (EVar 396)) (ELit 4096) (ELit 65536) (ELit 6189056)
    (PShDisj (escale 4096 (EVar 395)) (ELit 8192) (eaddz e_pd (-8388608)) (e_stkwlen)
    (PShDisj (escale 4096 (EVar 395)) (ELit 8192) (ELit 65536) (ELit 6189056)
    (PShDisj (escale 4096 (EVar 397)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
    (PShDisj (escale 4096 (EVar 397)) (ELit 4096) (ELit 65536) (ELit 6189056)
    (PShDisj (escale 4096 (EVar 394)) (ELit 8192) (eaddz e_pd (-8388608)) (e_stkwlen)
    (PShDisj (escale 4096 (EVar 394)) (ELit 8192) (ELit 65536) (ELit 6189056)
    (PShDisj (escale 4096 (EVar 377)) (ELit 11571200) (escale 4096 (EVar 397)) (ELit 4096)
    (PShDisj (escale 4096 (EVar 377)) (ELit 11571200) (escale 4096 (EVar 394)) (ELit 8192)
    (PShDisj (escale 4096 (EVar 310)) (ELit 4096) (escale 4096 (EVar 397)) (ELit 4096)
    (PShDisj (escale 4096 (EVar 310)) (ELit 4096) (escale 4096 (EVar 394)) (ELit 8192)
    (PShDisj (escale 4096 (EVar 245)) (ELit 4096) (escale 4096 (EVar 397)) (ELit 4096)
    (PShDisj (escale 4096 (EVar 245)) (ELit 4096) (escale 4096 (EVar 394)) (ELit 8192)
    (PShDisj (escale 4096 (EVar 228)) (ELit 65536) (escale 4096 (EVar 397)) (ELit 4096)
    (PShDisj (escale 4096 (EVar 228)) (ELit 65536) (escale 4096 (EVar 394)) (ELit 8192)
    (PShDisj (escale 4096 (EVar 227)) (ELit 4096) (escale 4096 (EVar 397)) (ELit 4096)
    (PShDisj (escale 4096 (EVar 227)) (ELit 4096) (escale 4096 (EVar 394)) (ELit 8192)
    (PShDisj (eaddz (eadd (escale 4096 (EVar 208)) (escale (-4096) (EVar 209))) 137439019008) (ELit 4096) (escale 4096 (EVar 397)) (ELit 4096)
    (PShDisj (eaddz (eadd (escale 4096 (EVar 208)) (escale (-4096) (EVar 209))) 137439019008) (ELit 4096) (escale 4096 (EVar 394)) (ELit 8192)
    (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (escale 4096 (EVar 397)) (ELit 4096)
    (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (escale 4096 (EVar 394)) (ELit 8192)
    (PShDisj (escale 4096 (EVar 78)) (ELit 65536) (escale 4096 (EVar 397)) (ELit 4096)
    (PShDisj (escale 4096 (EVar 78)) (ELit 65536) (escale 4096 (EVar 394)) (ELit 8192)
    (PShDisj (escale 4096 (EVar 394)) (ELit 8192) (escale 4096 (EVar 397)) (ELit 4096)
    (PUnvis (escale 4096 (EVar 394)) (ELit 8192)
    (PUnvis (escale 4096 (EVar 397)) (ELit 4096)
    (PGhost (eaddz (escale 4096 (EVar 395)) 4096) (ELit 4096)
    (PGhost (escale 4096 (EVar 396)) (ELit 4096)
    (PFact (KDisj (SA (escale 4096 (EVar 394)) 0) (ELit 8192) (SA (ELit 2147446784) 0) (ELit 17592186048512))
    (PFact (KDisj (SA (escale 4096 (EVar 395)) 0) (ELit 8192) (SA (ELit 2147446784) 0) (ELit 17592186048512))
    (PFact (KDisj (SA (escale 4096 (EVar 396)) 0) (ELit 4096) (SA (ELit 2147446784) 0) (ELit 17592186048512))
    (PFact (KDisj (SA (escale 4096 (EVar 397)) 0) (ELit 4096) (SA (ELit 2147446784) 0) (ELit 17592186048512))
    (PFact (KRange (EVar 394) 1527 524277)
    (PFact (KRange (EVar 395) 1 34359736319)
    (PFact (KRange (EVar 396) 1 34359736319)
    (PFact (KRange (EVar 397) 1 34359736319)
    (PHavocBrk 0x5f7000 0x805f9000
    (PFact (KRange (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 344))) 3935) 0 4095)
    (PFact (KRange (EVar 344) 0 1)
    (PHandoff 0 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (PSpin )))))))))
  (PIntro 1527 524277
   (PGhost (escale 4096 (EVar 394)) (ELit 8192)
   (PRun []
   (PSys YBrk
   (PRun []
   (PSys YBrk
   (startup_plan_both_brkfail1))))))).

Definition startup_plan_both : plan :=
  PRun []
  (PX XIMemset []
  (PRun []
  (PX XEnvScan []
  (PRun []
  (PX XPnScan []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PSys YSetTid
  (PRun []
  (PRun [Symbols.AsanUbsan.s___init_ssp_p48]
  (PExt 1 [ELit Symbols.AsanUbsan.s___stack_chk_guard; ELit 8]
  (PRun [Symbols.AsanUbsan.s__ZN11__sanitizer24GetMaxUserVirtualAddressEv_p34]
  (PX XMaxVA []
  (PRun []
  (PMmap
  (PSpin )
  (PRun []
  (PMmap
  (PSpin )
  (PRun []
  (PMmap
  (PSpin )
  (PRun [Symbols.AsanUbsan.s__ZN11__sanitizer16internal_strncpyEPcPKcm]
  (PX XIStrncpy []
  (PRun [Symbols.AsanUbsan.s__ZN11__sanitizer16internal_strncpyEPcPKcm]
  (PX XIStrncpy []
  (PRun [Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv_p94]
  (PDropRange (ELit Symbols.AsanUbsan.s__ZN11__sanitizerL22process_name_cache_strE) (ELit 0xfff) (PDropRange (ELit
    Symbols.AsanUbsan.s__ZN11__sanitizerL21binary_name_cache_strE) (ELit 0xfff)
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 78)) (ELit 65536) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 78)) (ELit 65536) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun []
  (PX XIMemset []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun [Symbols.AsanUbsan.s__ZN6__asan15InitializeFlagsEv_p750]
  (PRun [Symbols.AsanUbsan.s__ZN6__asan15InitializeFlagsEv_pbdc]
  (PRun [Symbols.AsanUbsan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_p4f0]
  (PRun [Symbols.AsanUbsan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_p970]
  (PRun [Symbols.AsanUbsan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_pde8]
  (PRun [Symbols.AsanUbsan.s__ZN6__asan15InitializeFlagsEv_pc3c]
  (PRun [Symbols.AsanUbsan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_p4f0]
  (PRun [Symbols.AsanUbsan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_p970]
  (PRun [Symbols.AsanUbsan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_pde8]
  (PRun [Symbols.AsanUbsan.s__ZN6__asan15InitializeFlagsEv_pc8c]
  (PRun [Symbols.AsanUbsan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_p4f0]
  (PRun [Symbols.AsanUbsan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_p970]
  (PRun [Symbols.AsanUbsan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_pde8]
  (PRun [Symbols.AsanUbsan.s__ZN6__asan15InitializeFlagsEv_pc9c]
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemset []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun [Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv_p98]
  (PDropRange (escale 4096 (EVar 78)) (ELit 0x10000)
  (PHandoff 10 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_both_ranges : list (Z * nat) := [(Symbols.AsanUbsan.Sec.s_text, 20%nat);
  (Symbols.AsanUbsan.s___do_fini_p84, 20%nat);
  (Symbols.AsanUbsan.s__ZNK6__asan13AsanChunkView14GetFreeStackIdEv_p1c, 84%nat);
  (Symbols.AsanUbsan.s__ZN6__lsan12ForEachChunkEPFvmPvES0__p118, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__asan9Allocator18GetAsanChunkByAddrEm_p4c, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan9Allocator18GetAsanChunkByAddrEm_p11c, 8%nat);
  (Symbols.AsanUbsan.s___sanitizer_get_allocated_size_pe8, 8%nat);
  (Symbols.AsanUbsan.s___sanitizer_get_allocated_begin_p3c, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE4InitEim,
    24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE4InitEim_p100,
    48%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20MapWithCallbackOrDieEmmPKc,
    8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20MapWithCallbackOrDieEmmPKc_p50,
    20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20MapWithCallbackOrDieEmmPKc_pf0,
    20%nat);
  (Symbols.AsanUbsan.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE_p280, 24%nat);
  (Symbols.AsanUbsan.s__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv_pec,
    12%nat);
  (Symbols.AsanUbsan.s__ZN6__asan14AsanDeactivateEv_pe4, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__asan12AsanActivateEv_pac, 8%nat);
  (Symbols.AsanUbsan.s_f_38910_p34, 32%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer11FlagHandlerIbE5ParseEPKc_pc4, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__asan9FakeStack17AddrIsInFakeStackEmPmS1__pd4, 48%nat);
  (Symbols.AsanUbsan.s__ZN6__asan15SetTLSFakeStackEPNS_9FakeStackE, 888%nat);
  (Symbols.AsanUbsan.s__ZN6__asan15InitializeFlagsEv_pe00, 4%nat);
  (Symbols.AsanUbsan.s__ZN6__asan15InitializeFlagsEv_pe20, 4%nat);
  (Symbols.AsanUbsan.s__ZN6__asan15InitializeFlagsEv_pe80, 48%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer19RoundUpToPowerOfTwoEm, 12%nat);
  (Symbols.AsanUbsan.s___interceptor_trampoline_strerror, 4%nat);
  (Symbols.AsanUbsan.s____interceptor___tls_get_addr, 32%nat);
  (Symbols.AsanUbsan.s__ZN6__asan26InitializeAsanInterceptorsEv, 40%nat);
  (Symbols.AsanUbsan.s__ZN6__asan26InitializeAsanInterceptorsEv_pc0, 36%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer11AddrHashMapI25CommonInterceptorMetadataLm31051EE7releaseEPNS2_6HandleE_p388,
    6624%nat);
  (Symbols.AsanUbsan.s__ZL16ioctl_table_fillv_p8ccc, 116%nat);
  (Symbols.AsanUbsan.s____interceptor_memset_p90, 36%nat);
  (Symbols.AsanUbsan.s____interceptor_memset_p1a0, 4%nat);
  (Symbols.AsanUbsan.s____interceptor_memset_p1e0, 12%nat);
  (Symbols.AsanUbsan.s____interceptor_memcpy, 100%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer34InitializeMemintrinsicInterceptorsEv, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer34InitializeMemintrinsicInterceptorsEv_p30, 12%nat);
  (Symbols.AsanUbsan.Sec.s_text_p20fd0, 24%nat);
  (Symbols.AsanUbsan.s__ZN6__asan23AsanCheckIncompatibleRTEv_p134, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14DlSymAllocatorI10DlsymAllocE8AllocateEmm_pc8, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer4SortIN6__asan14AllocationSiteEZNS1_11HeapProfile5PrintEmmEUlRKS2_S5_E_EEvPT_mT0__p1cc,
    52%nat);
  (Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh_p158, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh_p228, 40%nat);
  (Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh_p368, 16%nat);
  (Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh_p4f8, 28%nat);
  (Symbols.AsanUbsan.s___asan_region_is_poisoned, 76%nat);
  (Symbols.AsanUbsan.s___asan_region_is_poisoned_p160, 20%nat);
  (Symbols.AsanUbsan.s__ZN6__asan22PlatformUnpoisonStacksEv_pec, 16%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanTSDGetEv, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanTSDSetEPv, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan15PlatformTSDDtorEPv_p80, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan23InstallAtExitCheckLeaksEv, 4%nat);
  (Symbols.AsanUbsan.s__ZN6__asan23InstallAtExitCheckLeaksEv_p30, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer24InternalMmapVectorNoCtorIcLb1EE7ReallocEm_pf8, 8%nat);
  (Symbols.AsanUbsan.s___asan_report_exp_store_n_p44, 28%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv, 44%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv_pc0, 104%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv_p2b0, 16%nat);
  (Symbols.AsanUbsan.s___asan_init, 56%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL18OnLowLevelAllocateEmm, 4%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL11asan_atexitEv_p78, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL23force_interface_symbolsEv_p2d4, 4%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL23force_interface_symbolsEv_p324, 108%nat);
  (Symbols.AsanUbsan.s__ZN6__asan19SealedReserveShadowEv_p1dc, 36%nat);
  (Symbols.AsanUbsan.s__ZN6__asan22InitializeShadowMemoryEv_p27c, 16%nat);
  (Symbols.AsanUbsan.s__ZN6__asan22InitializeShadowMemoryEv_p2fc, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan21GetCurrentThreadStatsEv, 4%nat);
  (Symbols.AsanUbsan.s__ZN6__asan21GetCurrentThreadStatsEv_p20, 8%nat);
  (Symbols.AsanUbsan.s___asan_default_suppressions, 32%nat);
  (Symbols.AsanUbsan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE_p1a8, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan27GetThreadContextByTidLockedEj_pd8, 36%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread6CreateEPKvmjPN11__sanitizer10StackTraceEb_pac, 4%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread6CreateEPKvmjPN11__sanitizer10StackTraceEb_pdc, 44%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread7DestroyEv_p214, 28%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread31ClearShadowForThreadStackAndTLSEv_p5c, 20%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread31ClearShadowForThreadStackAndTLSEv_p16c, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread12stack_bottomEv_p50, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread32AsyncSignalSafeLazyInitFakeStackEv_p48, 20%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread32AsyncSignalSafeLazyInitFakeStackEv_p168, 32%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread32AsyncSignalSafeLazyInitFakeStackEv_p228, 16%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p58, 16%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_pc8, 32%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p1f8, 24%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p308, 32%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p3e8, 36%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread20SetThreadStackAndTlsEPKNS0_11InitOptionsE_pa4, 20%nat);
  (Symbols.AsanUbsan.s__ZN6__asan22GetCurrentTidOrInvalidEv_p28, 52%nat);
  (Symbols.AsanUbsan.s__ZN6__asan16CreateMainThreadEv_p104, 28%nat);
  (Symbols.AsanUbsan.s_f_5d9d4, 44%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL20GetAsanThreadContextEj_p104, 40%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL20GetAsanThreadContextEj_p1c4, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL20GetAsanThreadContextEj_p204, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE_pc4,
    72%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer17LowLevelAllocator8AllocateEm_p140, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer31SetLowLevelAllocateMinAlignmentEm_p44, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer22AllocatorMayReturnNullEv_pc, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18SealedSetInitFrameEm, 4%nat);
  (Symbols.AsanUbsan.s__ZNK11__sanitizer12LoadedModule15containsAddressEm_p28, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer17IncreaseTotalMmapEm_p3c, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15CacheBinaryNameEv, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15CacheBinaryNameEv_p30, 24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14SleepForMillisEj_p10, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15WaitForDebuggerEjPKc_p3c, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10ReportFile17ReopenIfNecessaryEv_p214, 44%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10ReportFile13SetReportPathEPKc_p1dc, 12%nat);
  (Symbols.AsanUbsan.s___sanitizer_set_report_path, 92%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20RegisterIncludeFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_pa4, 1208%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser21PrintFlagDescriptionsEv_p118, 28%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p98, 24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p188, 44%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p258, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p308, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser18ParseStringFromEnvEPKc_pe8, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser18ParseStringFromEnvEPKc_p138, 64%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser9ParseFileEPKcb_p190, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser15RegisterHandlerEPKcPNS_15FlagHandlerBaseES2__p5c, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15internal_memcmpEPKvS1_m_p34, 12%nat);
  (Symbols.AsanUbsan.s___sanitizer_internal_memset, 24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer16internal_strcspnEPKcS1__p50, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15internal_strchrEPKci_p2c, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15internal_strdupEPKc_p68, 28%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer16internal_strlcatEPcPKcm_p128, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer16internal_strncatEPcPKcm_p38, 24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer16internal_strncpyEPcPKcm_p64, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer11mem_is_zeroEPKcm, 40%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer16internal_iserrorEmPi, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer6GetTidEv_p4, 24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer12ThreadLister10LoadStatusEy_p168, 64%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer24GetMaxUserVirtualAddressEv_p10c, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14internal_cloneEPFiPvES0_iS0_PiS0_S3__p78, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer19GetHandleSignalModeEi_p58, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer13SignalContext10InitPcSpBpEv_p14, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18GetMmapGranularityEv, 60%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10UnmapOrDieEPvmb, 28%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18MmapNoReserveOrDieEmPKc_pf8, 72%nat);
  (Symbols.AsanUbsan.s__ZNK11__sanitizer13SignalContext8DescribeEv_p30, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi_p144, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer26SetPrintfAndReportCallbackEPFvPKcE, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer24InternalMmapVectorNoCtorIZNS_9IntersectENS_8ArrayRefINS_5RangeEEES3_RNS0_IS2_Lb0EEEE5EventLb0EE7ReallocEm_pf8,
    20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18SuppressionContextC1EPPKci_p54, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18SuppressionContext13ParseFromFileEPKc_p1d8, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18SuppressionContext13ParseFromFileEPKc_p238, 32%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18SuppressionContext5ParseEPKc_pac, 24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18SuppressionContext5ParseEPKc_p24c, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer12DTLS_DestroyEv_p11c, 12%nat);
  (Symbols.AsanUbsan.s___sanitizer_get_dtls_size_p48, 8%nat);
  (Symbols.AsanUbsan.s___sanitizer_get_dtls_size_pc8, 56%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_pf8, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p1c8, 36%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p2e8, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p348, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer24InternalMmapVectorNoCtorImLb0EE7ReallocEm_p100, 88%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p118, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p168, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p1b8, 44%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p278, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p2c8, 44%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p418, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry11StartThreadEjyNS_10ThreadTypeEPv, 40%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry11StartThreadEjyNS_10ThreadTypeEPv_p120, 52%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry11StartThreadEjyNS_10ThreadTypeEPv_p200, 32%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry11StartThreadEjyNS_10ThreadTypeEPv_p320, 52%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14AddDieCallbackEPFvvE, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14AddDieCallbackEPFvvE_p30, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer3DieEv_pb4, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer13WriteToSyslogEPKc_pf4, 36%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18internal_sigactionEiPKvPv_p10, 44%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer26GetThreadStackTopAndBottomEbPmS0__p10c, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer26GetThreadStackTopAndBottomEbPmS0__p2dc, 36%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizerL6GetTlsEPmS0__p270, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizerL6GetTlsEPmS0__p2a0, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizerL6GetTlsEPmS0__p2e0, 36%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0_, 36%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0__pb0, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer6GetRSSEv_p18c, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer16MapDynamicShadowEmmmRmm_p240, 120%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20DontDumpShadowMemoryEmm_p1c, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer28DisableCoreDumperIfNecessaryEv_p4c, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer6AtexitEPFvvE, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer25UnsetAlternateSignalStackEv_p7c, 44%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizerL21MaybeInstallSigactionEiPFviPvS0_E_p8c, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20ReservedAddressRange4InitEmPKcm, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20ReservedAddressRange4InitEmPKcm_p50, 24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizerL23SealedRepairReservationEmm_pcc, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizerL25TracerThreadSignalHandlerEiPNS_19__sanitizer_siginfoEPv_p1e8, 20%nat);
  (Symbols.AsanUbsan.s__ZN6__lsan23DisableCounterUnderflowEv_p20, 264%nat);
  (Symbols.AsanUbsan.s__ZN6__lsan14InitCommonLsanEv, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__lsan14InitCommonLsanEv_p80, 8%nat);
  (Symbols.AsanUbsan.s___lsan_unregister_root_region_p484, 4%nat);
  (Symbols.AsanUbsan.s__ZN6__lsanL32LockStuffAndStopTheWorldCallbackEP12dl_phdr_infomPv_p3c, 28%nat);
  (Symbols.AsanUbsan.s__ZN7__ubsan12InitAsPluginEv, 24%nat);
  (Symbols.AsanUbsan.s__ZN7__ubsan12InitAsPluginEv_p80, 108%nat);
  (Symbols.AsanUbsan.s_LLVMFuzzerTestOneInput_p388, 8%nat);
  (Symbols.AsanUbsan.Sec.s_text_p56fac, 28%nat);
  (Symbols.AsanUbsan.s_sysconf_pa4, 24%nat);
  (Symbols.AsanUbsan.s_sysconf_p204, 4%nat);
  (Symbols.AsanUbsan.s_sysconf_p224, 80%nat);
  (Symbols.AsanUbsan.s___init_libc_p208, 24%nat);
  (Symbols.AsanUbsan.s___libc_start_main, 40%nat);
  (Symbols.AsanUbsan.s___init_tls, 48%nat);
  (Symbols.AsanUbsan.s___init_tls_pd0, 40%nat);
  (Symbols.AsanUbsan.s___init_tls_p1a0, 77%nat);
  (Symbols.AsanUbsan.s___init_ssp_p34, 12%nat);
  (Symbols.AsanUbsan.s___funcs_on_exit_pc4, 24%nat);
  (Symbols.AsanUbsan.s_atexit_p78, 20%nat);
  (Symbols.AsanUbsan.s_open_pdc, 8%nat);
  (Symbols.AsanUbsan.s___syscall_ret_p28, 84%nat);
  (Symbols.AsanUbsan.s_dl_iterate_phdr_p160, 20%nat);
  (Symbols.AsanUbsan.s___libc_calloc_p134, 4%nat);
  (Symbols.AsanUbsan.s_nontrivial_free_p3cc, 52%nat);
  (Symbols.AsanUbsan.s___malloc_alloc_meta_pe4, 16%nat);
  (Symbols.AsanUbsan.s___malloc_alloc_meta_p134, 100%nat);
  (Symbols.AsanUbsan.s___malloc_alloc_meta_p2d4, 12%nat);
  (Symbols.AsanUbsan.s___libc_malloc_impl_p5c, 8%nat);
  (Symbols.AsanUbsan.s___libc_malloc_impl_pdc, 8%nat);
  (Symbols.AsanUbsan.s___libc_malloc_impl_p1ec, 20%nat);
  (Symbols.AsanUbsan.s___libc_malloc_impl_p2ac, 12%nat);
  (Symbols.AsanUbsan.s___libc_malloc_impl_p2fc, 56%nat);
  (Symbols.AsanUbsan.s_alloc_slot_p1dc, 72%nat);
  (Symbols.AsanUbsan.s_alloc_slot_p30c, 84%nat);
  (Symbols.AsanUbsan.s_alloc_slot_p57c, 4%nat);
  (Symbols.AsanUbsan.s_alloc_slot_p59c, 132%nat);
  (Symbols.AsanUbsan.s_alloc_slot_p7bc, 8%nat);
  (Symbols.AsanUbsan.s_alloc_slot_p85c, 68%nat);
  (Symbols.AsanUbsan.s_enframe_pd8, 32%nat);
  (Symbols.AsanUbsan.s___mmap, 16%nat);
  (Symbols.AsanUbsan.s___mmap_p50, 60%nat);
  (Symbols.AsanUbsan.s_memcmp_p2c, 4%nat);
  (Symbols.AsanUbsan.s_memcpy_p10c, 8%nat);
  (Symbols.AsanUbsan.s_memcpy_p15c, 12%nat);
  (Symbols.AsanUbsan.s_memcpy_p3bc, 8%nat);
  (Symbols.AsanUbsan.s_memcpy_p3fc, 64%nat);
  (Symbols.AsanUbsan.s_strnlen_p40, 4%nat);
  (Symbols.AsanUbsan.s___lock_p1ec, 4%nat);
  (Symbols.AsanUbsan.s___lock_p27c, 8%nat);
  (Symbols.AsanUbsan.s___syscall_cp_c_p20, 12%nat);
  (Symbols.AsanUbsan.s___release_ptc_p8, 44%nat);
  (Symbols.AsanUbsan.s_pthread_getattr_np_p16c, 12%nat);
  (Symbols.AsanUbsan.s___timedwait_pb0, 56%nat);
  (Symbols.AsanUbsan.s___pthread_rwlock_tryrdlock_p48, 28%nat);
  (Symbols.AsanUbsan.s___pthread_rwlock_wrlock, 16%nat);
  (Symbols.AsanUbsan.s___pthread_rwlock_timedwrlock_pe8, 24%nat);
  (Symbols.AsanUbsan.s_pthread_setspecific, 20%nat);
  (Symbols.AsanUbsan.s_handler_p90, 12%nat);
  (Symbols.AsanUbsan.s___vm_wait_p38, 8%nat)]%Z.
Definition startup_plan_both_ranges_0 : list (Z * nat) := [(Symbols.AsanUbsan.Sec.s_text, 20%nat);
  (Symbols.AsanUbsan.s__ZN6__asan14AsanDeactivateEv_pe4, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__asan12AsanActivateEv_pac, 8%nat);
  (Symbols.AsanUbsan.s_f_38910_p34, 32%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer11FlagHandlerIbE5ParseEPKc_pc4, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__asan15InitializeFlagsEv, 876%nat);
  (Symbols.AsanUbsan.s__ZN6__asan15InitializeFlagsEv_pe00, 4%nat);
  (Symbols.AsanUbsan.s__ZN6__asan15InitializeFlagsEv_pe20, 4%nat);
  (Symbols.AsanUbsan.s__ZN6__asan15InitializeFlagsEv_pe80, 48%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer4SortI10ioctl_desc18ioctl_desc_compareEEvPT_mT0__p154, 20%nat);
  (Symbols.AsanUbsan.s____interceptor_memset_pc0, 24%nat);
  (Symbols.AsanUbsan.s____interceptor_memcpy, 20%nat);
  (Symbols.AsanUbsan.s____interceptor_memcpy_p130, 24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer34InitializeMemintrinsicInterceptorsEv_p30, 4%nat);
  (Symbols.AsanUbsan.Sec.s_text_p20fd0, 24%nat);
  (Symbols.AsanUbsan.s__ZN6__asan23AsanCheckIncompatibleRTEv_p134, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer4SortIN6__asan14AllocationSiteEZNS1_11HeapProfile5PrintEmmEUlRKS2_S5_E_EEvPT_mT0__p1cc,
    8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer24InternalMmapVectorNoCtorIcLb1EE7ReallocEm_pf8, 8%nat);
  (Symbols.AsanUbsan.s___asan_report_exp_store_n_p44, 28%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv_p40, 28%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv_pc0, 16%nat);
  (Symbols.AsanUbsan.s___asan_init, 32%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL23force_interface_symbolsEv_p324, 108%nat);
  (Symbols.AsanUbsan.s__ZN6__asan22InitializeShadowMemoryEv_p2fc, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE_pc4,
    28%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer17LowLevelAllocator8AllocateEm_p70, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer17LowLevelAllocator8AllocateEm_pc0, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18SealedSetInitFrameEm, 4%nat);
  (Symbols.AsanUbsan.s__ZNK11__sanitizer12LoadedModule15containsAddressEm_p28, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer17IncreaseTotalMmapEm_p3c, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15CacheBinaryNameEv, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15CacheBinaryNameEv_p30, 24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14SleepForMillisEj_p10, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15WaitForDebuggerEjPKc_p3c, 4%nat);
  (Symbols.AsanUbsan.s___sanitizer_set_report_path_p10, 88%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20RegisterIncludeFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_pa4, 1208%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser21PrintFlagDescriptionsEv_p118, 28%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p98, 24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p188, 44%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p258, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p308, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser18ParseStringFromEnvEPKc_pe8, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser18ParseStringFromEnvEPKc_p138, 64%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser9ParseFileEPKcb_p190, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10FlagParser15RegisterHandlerEPKcPNS_15FlagHandlerBaseES2__p5c, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15internal_memcmpEPKvS1_m_p34, 12%nat);
  (Symbols.AsanUbsan.s___sanitizer_internal_memset, 24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15internal_strcmpEPKcS1_, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer16internal_strlcatEPcPKcm_p128, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer16internal_strncatEPcPKcm_p38, 24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer16internal_strncpyEPcPKcm_p64, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer16internal_iserrorEmPi, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer6GetTidEv_p4, 24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer12ThreadLister10LoadStatusEy_p168, 64%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer24GetMaxUserVirtualAddressEv_p10c, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18GetMmapGranularityEv, 60%nat);
  (Symbols.AsanUbsan.s__ZNK11__sanitizer13SignalContext8DescribeEv_p30, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi_p144, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer16MapDynamicShadowEmmmRmm_p240, 4%nat);
  (Symbols.AsanUbsan.s__ZN6__lsan23DisableCounterUnderflowEv_p20, 264%nat);
  (Symbols.AsanUbsan.s___lsan_unregister_root_region_p484, 4%nat);
  (Symbols.AsanUbsan.s__ZN7__ubsan5Flags11SetDefaultsEv, 96%nat);
  (Symbols.AsanUbsan.s_LLVMFuzzerTestOneInput_p388, 4%nat);
  (Symbols.AsanUbsan.Sec.s_text_p56fac, 28%nat);
  (Symbols.AsanUbsan.s_sysconf_pa4, 24%nat);
  (Symbols.AsanUbsan.s_sysconf_p204, 4%nat);
  (Symbols.AsanUbsan.s_sysconf_p224, 80%nat);
  (Symbols.AsanUbsan.s___init_libc_p208, 24%nat);
  (Symbols.AsanUbsan.s___libc_start_main, 40%nat);
  (Symbols.AsanUbsan.s___init_tls, 48%nat);
  (Symbols.AsanUbsan.s___init_tls_pd0, 40%nat);
  (Symbols.AsanUbsan.s___init_tls_p1a0, 77%nat);
  (Symbols.AsanUbsan.s___init_ssp_p34, 12%nat);
  (Symbols.AsanUbsan.s_pthread_setspecific_p30, 8%nat)]%Z.
Definition startup_plan_both_ranges_A : list (Z * nat) := [(Symbols.AsanUbsan.s___do_fini_p84, 20%nat);
  (Symbols.AsanUbsan.s__ZNK6__asan13AsanChunkView14GetFreeStackIdEv_p1c, 84%nat);
  (Symbols.AsanUbsan.s__ZN6__lsan12ForEachChunkEPFvmPvES0__p118, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__asan9Allocator18GetAsanChunkByAddrEm_p4c, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan9Allocator18GetAsanChunkByAddrEm_p11c, 8%nat);
  (Symbols.AsanUbsan.s___sanitizer_get_allocated_size_pe8, 8%nat);
  (Symbols.AsanUbsan.s___sanitizer_get_allocated_begin_p3c, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE4InitEim,
    24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE4InitEim_p100,
    48%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20MapWithCallbackOrDieEmmPKc,
    8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20MapWithCallbackOrDieEmmPKc_p50,
    20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20MapWithCallbackOrDieEmmPKc_pf0,
    20%nat);
  (Symbols.AsanUbsan.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE_p280, 24%nat);
  (Symbols.AsanUbsan.s__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv_pec,
    12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer19RoundUpToPowerOfTwoEm, 12%nat);
  (Symbols.AsanUbsan.s___interceptor_trampoline_strerror, 4%nat);
  (Symbols.AsanUbsan.s____interceptor___tls_get_addr, 32%nat);
  (Symbols.AsanUbsan.s__ZN6__asan26InitializeAsanInterceptorsEv, 40%nat);
  (Symbols.AsanUbsan.s__ZN6__asan26InitializeAsanInterceptorsEv_pc0, 36%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer11AddrHashMapI25CommonInterceptorMetadataLm31051EE7releaseEPNS2_6HandleE_p388,
    6624%nat);
  (Symbols.AsanUbsan.s__ZL16ioctl_table_fillv_p8ccc, 116%nat);
  (Symbols.AsanUbsan.s____interceptor_memset_p90, 16%nat);
  (Symbols.AsanUbsan.s____interceptor_memset_p1a0, 4%nat);
  (Symbols.AsanUbsan.s____interceptor_memset_p1e0, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer34InitializeMemintrinsicInterceptorsEv, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer34InitializeMemintrinsicInterceptorsEv_p30, 12%nat);
  (Symbols.AsanUbsan.Sec.s_text_p20fd0, 24%nat);
  (Symbols.AsanUbsan.s__ZN6__asan23AsanCheckIncompatibleRTEv_p134, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14DlSymAllocatorI10DlsymAllocE8AllocateEmm_pc8, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer4SortIN6__asan14AllocationSiteEZNS1_11HeapProfile5PrintEmmEUlRKS2_S5_E_EEvPT_mT0__p1cc,
    52%nat);
  (Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh_p158, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh_p228, 36%nat);
  (Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh_p368, 16%nat);
  (Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh_p4f8, 28%nat);
  (Symbols.AsanUbsan.s___asan_region_is_poisoned, 76%nat);
  (Symbols.AsanUbsan.s___asan_region_is_poisoned_p160, 20%nat);
  (Symbols.AsanUbsan.s__ZN6__asan22PlatformUnpoisonStacksEv_pec, 16%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanTSDGetEv, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanTSDSetEPv, 8%nat);
  (Symbols.AsanUbsan.s___asan_report_exp_store_n_p44, 28%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv_p90, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv_pc0, 80%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv_p2b0, 16%nat);
  (Symbols.AsanUbsan.s___asan_init_p90, 20%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL18OnLowLevelAllocateEmm, 4%nat);
  (Symbols.AsanUbsan.s__ZN6__asan19SealedReserveShadowEv_p1dc, 36%nat);
  (Symbols.AsanUbsan.s__ZN6__asan22InitializeShadowMemoryEv_p27c, 16%nat);
  (Symbols.AsanUbsan.s__ZN6__asan22InitializeShadowMemoryEv_p2fc, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan21GetCurrentThreadStatsEv, 4%nat);
  (Symbols.AsanUbsan.s__ZN6__asan21GetCurrentThreadStatsEv_p20, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE_p1a8, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asan27GetThreadContextByTidLockedEj_pd8, 36%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread6CreateEPKvmjPN11__sanitizer10StackTraceEb_pac, 4%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread6CreateEPKvmjPN11__sanitizer10StackTraceEb_pdc, 44%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread7DestroyEv_p214, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread32AsyncSignalSafeLazyInitFakeStackEv_p228, 16%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p58, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p3e8, 20%nat);
  (Symbols.AsanUbsan.s__ZN6__asan22GetCurrentTidOrInvalidEv_p28, 28%nat);
  (Symbols.AsanUbsan.s__ZN6__asan16CreateMainThreadEv_p104, 28%nat);
  (Symbols.AsanUbsan.s_f_5d9d4, 44%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL20GetAsanThreadContextEj_p104, 40%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL20GetAsanThreadContextEj_p1c4, 12%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL20GetAsanThreadContextEj_p204, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer17LowLevelAllocator8AllocateEm, 68%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer17LowLevelAllocator8AllocateEm_p140, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer31SetLowLevelAllocateMinAlignmentEm_p44, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer22AllocatorMayReturnNullEv_pc, 4%nat);
  (Symbols.AsanUbsan.s__ZNK11__sanitizer12LoadedModule15containsAddressEm_p28, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer17IncreaseTotalMmapEm_p3c, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14SleepForMillisEj_p10, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15WaitForDebuggerEjPKc_p3c, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10ReportFile17ReopenIfNecessaryEv_p214, 44%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10ReportFile13SetReportPathEPKc_p1dc, 12%nat);
  (Symbols.AsanUbsan.s___sanitizer_set_report_path, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15internal_memcmpEPKvS1_m_p34, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer11mem_is_zeroEPKcm, 40%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer16internal_iserrorEmPi, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer12ThreadLister10LoadStatusEy_p168, 64%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer24GetMaxUserVirtualAddressEv_p10c, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14internal_cloneEPFiPvES0_iS0_PiS0_S3__p78, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer19GetHandleSignalModeEi_p58, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer13SignalContext10InitPcSpBpEv_p14, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18GetMmapGranularityEv, 60%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer10UnmapOrDieEPvmb, 28%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18MmapNoReserveOrDieEmPKc_pf8, 72%nat);
  (Symbols.AsanUbsan.s__ZNK11__sanitizer13SignalContext8DescribeEv_p30, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi_p144, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer26SetPrintfAndReportCallbackEPFvPKcE, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer12DTLS_DestroyEv_p11c, 12%nat);
  (Symbols.AsanUbsan.s___sanitizer_get_dtls_size_p48, 8%nat);
  (Symbols.AsanUbsan.s___sanitizer_get_dtls_size_pc8, 56%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_pf8, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p1c8, 36%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p2e8, 20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer24InternalMmapVectorNoCtorImLb0EE7ReallocEm_p100, 88%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p118, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p168, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p1b8, 44%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p278, 16%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p2c8, 44%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p418, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry11StartThreadEjyNS_10ThreadTypeEPv_p320, 52%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14AddDieCallbackEPFvvE, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14AddDieCallbackEPFvvE_p30, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer3DieEv_pb4, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer13WriteToSyslogEPKc_pf4, 36%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18internal_sigactionEiPKvPv_p10, 40%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer26GetThreadStackTopAndBottomEbPmS0__p2dc, 36%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizerL6GetTlsEPmS0__p270, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizerL6GetTlsEPmS0__p2a0, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizerL6GetTlsEPmS0__p2e0, 36%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0_, 32%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer6GetRSSEv_p18c, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizerL22CollectStaticTlsBlocksEP12dl_phdr_infomPv, 116%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20DontDumpShadowMemoryEmm_p1c, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer28DisableCoreDumperIfNecessaryEv_p4c, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer6AtexitEPFvvE, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer25UnsetAlternateSignalStackEv_p7c, 44%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizerL21MaybeInstallSigactionEiPFviPvS0_E_p8c, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20ReservedAddressRange4InitEmPKcm, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer20ReservedAddressRange4InitEmPKcm_p50, 24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizerL23SealedRepairReservationEmm_pcc, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizerL25TracerThreadSignalHandlerEiPNS_19__sanitizer_siginfoEPv_p1e8, 20%nat);
  (Symbols.AsanUbsan.Sec.s_text_p56fac, 28%nat);
  (Symbols.AsanUbsan.s_sysconf_pa4, 24%nat);
  (Symbols.AsanUbsan.s_sysconf_p204, 4%nat);
  (Symbols.AsanUbsan.s___funcs_on_exit_pc4, 24%nat);
  (Symbols.AsanUbsan.s_atexit_p78, 20%nat);
  (Symbols.AsanUbsan.s_dl_iterate_phdr, 80%nat);
  (Symbols.AsanUbsan.s_dl_iterate_phdr_p160, 20%nat);
  (Symbols.AsanUbsan.s_memcpy_p3fc, 64%nat);
  (Symbols.AsanUbsan.s_strnlen_p40, 4%nat);
  (Symbols.AsanUbsan.s___lock_p1ec, 4%nat);
  (Symbols.AsanUbsan.s___lock_p27c, 8%nat);
  (Symbols.AsanUbsan.s___syscall_cp_c_p20, 12%nat);
  (Symbols.AsanUbsan.s_pthread_getattr_np_p16c, 12%nat);
  (Symbols.AsanUbsan.s___timedwait_pb0, 56%nat);
  (Symbols.AsanUbsan.s___pthread_rwlock_tryrdlock_p48, 28%nat);
  (Symbols.AsanUbsan.s___pthread_rwlock_wrlock, 16%nat);
  (Symbols.AsanUbsan.s___pthread_rwlock_timedwrlock_pe8, 24%nat);
  (Symbols.AsanUbsan.s_pthread_setspecific, 16%nat)]%Z.
Definition startup_plan_both_ranges_B : list (Z * nat) :=
  [(Symbols.AsanUbsan.s__ZN6__asan9FakeStack17AddrIsInFakeStackEmPmS1__pd4, 48%nat);
    (Symbols.AsanUbsan.s__ZN6__asan15SetTLSFakeStackEPNS_9FakeStackE, 12%nat);
    (Symbols.AsanUbsan.s___interceptor_trampoline_strerror, 4%nat);
    (Symbols.AsanUbsan.s____interceptor___tls_get_addr, 32%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer4SortI10ioctl_desc18ioctl_desc_compareEEvPT_mT0__p154, 4%nat);
    (Symbols.AsanUbsan.s____interceptor_memcpy, 80%nat);
    (Symbols.AsanUbsan.s__ZN6__asan15CanPoisonMemoryEv_pc, 44%nat);
    (Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh_p158, 8%nat);
    (Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh_p228, 40%nat);
    (Symbols.AsanUbsan.s__ZN6__asan12PoisonShadowEmmh_p368, 16%nat);
    (Symbols.AsanUbsan.s__ZN6__asan10AsanTSDGetEv, 8%nat);
    (Symbols.AsanUbsan.s__ZN6__asan15PlatformTSDDtorEPv_p80, 8%nat);
    (Symbols.AsanUbsan.s__ZN6__asan23InstallAtExitCheckLeaksEv, 4%nat);
    (Symbols.AsanUbsan.s__ZN6__asan23InstallAtExitCheckLeaksEv_p30, 4%nat);
    (Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv_p1f0, 12%nat);
    (Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv_p2b0, 16%nat);
    (Symbols.AsanUbsan.s__ZN6__asanL11asan_atexitEv_p78, 12%nat);
    (Symbols.AsanUbsan.s__ZN6__asanL23force_interface_symbolsEv_p2d4, 4%nat);
    (Symbols.AsanUbsan.s__ZN6__asan10AsanThread7DestroyEv_p214, 28%nat);
    (Symbols.AsanUbsan.s__ZN6__asan10AsanThread31ClearShadowForThreadStackAndTLSEv_p5c, 20%nat);
    (Symbols.AsanUbsan.s__ZN6__asan10AsanThread31ClearShadowForThreadStackAndTLSEv_p16c, 12%nat);
    (Symbols.AsanUbsan.s__ZN6__asan10AsanThread12stack_bottomEv_p50, 8%nat);
    (Symbols.AsanUbsan.s__ZN6__asan10AsanThread32AsyncSignalSafeLazyInitFakeStackEv_p48, 20%nat);
    (Symbols.AsanUbsan.s__ZN6__asan10AsanThread32AsyncSignalSafeLazyInitFakeStackEv_p168, 32%nat);
    (Symbols.AsanUbsan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p78, 8%nat);
    (Symbols.AsanUbsan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_pc8, 32%nat);
    (Symbols.AsanUbsan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p1f8, 24%nat);
    (Symbols.AsanUbsan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p308, 32%nat);
    (Symbols.AsanUbsan.s__ZN6__asan10AsanThread20SetThreadStackAndTlsEPKNS0_11InitOptionsE_p34, 20%nat);
    (Symbols.AsanUbsan.s__ZN6__asan10AsanThread20SetThreadStackAndTlsEPKNS0_11InitOptionsE_pa4, 20%nat);
    (Symbols.AsanUbsan.s__ZN6__asan16CreateMainThreadEv_p54, 28%nat);
    (Symbols.AsanUbsan.s_f_5d9d4, 4%nat);
    (Symbols.AsanUbsan.s__ZNK11__sanitizer12LoadedModule15containsAddressEm_p28, 12%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer17IncreaseTotalMmapEm_p3c, 12%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer16internal_iserrorEmPi, 16%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer9MmapOrDieEmPKcb, 56%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer10UnmapOrDieEPvmb_p30, 16%nat);
    (Symbols.AsanUbsan.s__ZNK11__sanitizer13SignalContext8DescribeEv_p30, 20%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi_p144, 16%nat);
    (Symbols.AsanUbsan.s___sanitizer_get_dtls_size_pc8, 36%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p108, 8%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p1c8, 24%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p348, 8%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry11StartThreadEjyNS_10ThreadTypeEPv, 40%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry11StartThreadEjyNS_10ThreadTypeEPv_p120, 52%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer14ThreadRegistry11StartThreadEjyNS_10ThreadTypeEPv_p200, 32%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer18internal_sigactionEiPKvPv_p10, 44%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer26GetThreadStackTopAndBottomEbPmS0__p10c, 8%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizerL6GetTlsEPmS0__p320, 20%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0__p40, 20%nat);
    (Symbols.AsanUbsan.s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0__pb0, 8%nat);
    (Symbols.AsanUbsan.s__ZN6__lsan14InitCommonLsanEv, 12%nat);
    (Symbols.AsanUbsan.s__ZN6__lsan14InitCommonLsanEv_p80, 8%nat);
    (Symbols.AsanUbsan.s___libc_calloc_p134, 4%nat);
    (Symbols.AsanUbsan.s_nontrivial_free_p3cc, 52%nat);
    (Symbols.AsanUbsan.s___malloc_alloc_meta_pe4, 4%nat);
    (Symbols.AsanUbsan.s___malloc_alloc_meta_p104, 8%nat);
    (Symbols.AsanUbsan.s___malloc_alloc_meta_p134, 8%nat);
    (Symbols.AsanUbsan.s___malloc_alloc_meta_p2d4, 12%nat);
    (Symbols.AsanUbsan.s___libc_malloc_impl_p5c, 8%nat);
    (Symbols.AsanUbsan.s___libc_malloc_impl_pdc, 8%nat);
    (Symbols.AsanUbsan.s___libc_malloc_impl_p1ec, 20%nat);
    (Symbols.AsanUbsan.s___libc_malloc_impl_p2ac, 12%nat);
    (Symbols.AsanUbsan.s___libc_malloc_impl_p2fc, 8%nat);
    (Symbols.AsanUbsan.s___libc_malloc_impl_p36c, 28%nat);
    (Symbols.AsanUbsan.s_alloc_slot_p1dc, 8%nat);
    (Symbols.AsanUbsan.s_memcmp_p2c, 4%nat);
    (Symbols.AsanUbsan.s_memcpy_p10c, 8%nat);
    (Symbols.AsanUbsan.s_memcpy_p15c, 12%nat);
    (Symbols.AsanUbsan.s_memcpy_p3bc, 8%nat);
    (Symbols.AsanUbsan.s_memcpy_p3fc, 64%nat);
    (Symbols.AsanUbsan.s___syscall_cp_c_p20, 12%nat);
    (Symbols.AsanUbsan.s___release_ptc_p8, 16%nat);
    (Symbols.AsanUbsan.s_pthread_getattr_np_p16c, 12%nat)]%Z.
Definition startup_plan_both_ranges_C : list (Z * nat) := [(Symbols.AsanUbsan.s____interceptor_memcpy_p100, 16%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv_p30, 8%nat);
  (Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv_p210, 20%nat);
  (Symbols.AsanUbsan.s___asan_init_p70, 8%nat);
  (Symbols.AsanUbsan.s___asan_default_suppressions, 32%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer14SleepForMillisEj_p10, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15WaitForDebuggerEjPKc_p3c, 4%nat);
  (Symbols.AsanUbsan.s___sanitizer_internal_memset, 12%nat);
  (Symbols.AsanUbsan.s___sanitizer_internal_memset_p50, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer16internal_strcspnEPKcS1__p50, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15internal_strchrEPKci_p2c, 4%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer15internal_strdupEPKc_p68, 8%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer24InternalMmapVectorNoCtorIZNS_9IntersectENS_8ArrayRefINS_5RangeEEES3_RNS0_IS2_Lb0EEEE5EventLb0EE7ReallocEm_pf8,
    20%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18SuppressionContextC1EPPKci_p54, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18SuppressionContext13ParseFromFileEPKc_p1d8, 12%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18SuppressionContext13ParseFromFileEPKc_p238, 32%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18SuppressionContext5ParseEPKc_pac, 24%nat);
  (Symbols.AsanUbsan.s__ZN11__sanitizer18SuppressionContext5ParseEPKc_p24c, 16%nat);
  (Symbols.AsanUbsan.s__ZN6__lsanL32LockStuffAndStopTheWorldCallbackEP12dl_phdr_infomPv_p3c, 28%nat);
  (Symbols.AsanUbsan.s__ZN7__ubsan12InitAsPluginEv, 24%nat);
  (Symbols.AsanUbsan.s__ZN7__ubsan12InitAsPluginEv_p80, 12%nat);
  (Symbols.AsanUbsan.s_asan_module_ctor_pc, 4%nat);
  (Symbols.AsanUbsan.s_open_pdc, 8%nat);
  (Symbols.AsanUbsan.s___syscall_ret_p28, 4%nat);
  (Symbols.AsanUbsan.s_nontrivial_free_p3cc, 20%nat);
  (Symbols.AsanUbsan.s___malloc_alloc_meta_p74, 20%nat);
  (Symbols.AsanUbsan.s___malloc_alloc_meta_pe4, 16%nat);
  (Symbols.AsanUbsan.s___malloc_alloc_meta_p134, 100%nat);
  (Symbols.AsanUbsan.s___libc_malloc_impl_p30c, 52%nat);
  (Symbols.AsanUbsan.s_alloc_slot_p1dc, 72%nat);
  (Symbols.AsanUbsan.s_alloc_slot_p30c, 84%nat);
  (Symbols.AsanUbsan.s_alloc_slot_p57c, 4%nat);
  (Symbols.AsanUbsan.s_alloc_slot_p59c, 132%nat);
  (Symbols.AsanUbsan.s_alloc_slot_p7bc, 8%nat);
  (Symbols.AsanUbsan.s_alloc_slot_p85c, 68%nat);
  (Symbols.AsanUbsan.s_enframe_pd8, 32%nat);
  (Symbols.AsanUbsan.s___mmap, 16%nat);
  (Symbols.AsanUbsan.s___mmap_p50, 60%nat);
  (Symbols.AsanUbsan.s_memcmp_p2c, 4%nat);
  (Symbols.AsanUbsan.s_memcpy_p10c, 8%nat);
  (Symbols.AsanUbsan.s_memcpy_p15c, 12%nat);
  (Symbols.AsanUbsan.s_memcpy_p3bc, 8%nat);
  (Symbols.AsanUbsan.s_strnlen_p40, 4%nat);
  (Symbols.AsanUbsan.s___lock_p1ec, 4%nat);
  (Symbols.AsanUbsan.s___lock_p27c, 8%nat);
  (Symbols.AsanUbsan.s_pthread_atfork_p2c, 32%nat);
  (Symbols.AsanUbsan.s_handler_p90, 12%nat);
  (Symbols.AsanUbsan.s___vm_wait_p38, 8%nat)]%Z.
