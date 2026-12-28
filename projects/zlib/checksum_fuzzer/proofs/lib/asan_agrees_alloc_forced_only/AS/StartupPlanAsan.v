(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: addresses of this build written as names of its symbol module, Symbols.Asan, with
   offsets. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanPlan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition startup_plan_brkfail1 : plan :=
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
  (PRun [Symbols.Asan.s_asan_module_ctor_pc]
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

Definition startup_plan_qc2 : plan :=
  PRun []
  (PX XMemcpy []
  (PFact (KRange (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 344))) 3935) 0 4095)
  (PFact (KRange (EVar 344) 0 1)
  (PHandoff 12 )))).

Definition startup_plan_tail3 : plan :=
  PRun [Symbols.Asan.s__ZN11__sanitizer26GetThreadStackTopAndBottomEbPmS0__p90]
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
  (PRun [Symbols.Asan.s____interceptor_memcpy_p94]
  (PSplit e_atr8 17592186044384
  (startup_plan_qc2)
  (PSplit e_atr8 17592186044385
   (PRespell 13 (ELit 17594333495289)
    (PRespell 14 (ELit 17594333495289)
    (startup_plan_qc2)))
   (PSplit e_atr8 17592186044386
    (PRespell 13 (ELit 17594333495290)
     (PRespell 14 (ELit 17594333495290)
     (startup_plan_qc2)))
    (PSplit e_atr8 17592186044387
     (PRespell 13 (ELit 17594333495291)
      (PRespell 14 (ELit 17594333495291)
      (startup_plan_qc2)))
     (PSplit e_atr8 17592186044388
      (PRespell 13 (ELit 17594333495292)
       (PRespell 14 (ELit 17594333495292)
       (startup_plan_qc2)))
      (PSplit e_atr8 17592186044389
       (PRespell 13 (ELit 17594333495293)
        (PRespell 14 (ELit 17594333495293)
        (startup_plan_qc2)))
       (PSplit e_atr8 17592186044390
        (PRespell 13 (ELit 17594333495294)
         (PRespell 14 (ELit 17594333495294)
         (startup_plan_qc2)))
        (PRespell 13 (ELit 17594333495295)
         (PRespell 14 (ELit 17594333495295)
         (startup_plan_qc2)))))))))))))))))))).

Definition startup_plan_s2A4 : plan :=
  PBump 344
  (startup_plan_tail3).

Definition startup_plan_place5 : plan :=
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

Definition startup_plan_segA : plan :=
  PRun [Symbols.Asan.s__ZN11__sanitizer24GetMaxUserVirtualAddressEv_p34]
  (PX XMaxVA []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun [Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv_p15c]
  (PDropRange (ELit Symbols.Asan.s__ZL11ioctl_table) (ELit 0x12b0)
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 208)) (ELit 137439023104) (ELit 65536) (ELit 6189056)
  (PShDisj (escale 4096 (EVar 208)) (ELit 137439023104) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun [Symbols.Asan.s__ZN11__sanitizer20ReservedAddressRange11InitAlignedEmmPKc_p58]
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
  (startup_plan_place5)
  (PExt 2 [EVar 228]
   (startup_plan_place5)))))))))))))))
  (PSpin )))))))))))))))).

Definition startup_plan_segB : plan :=
  PSplit (EVar 6) 10
  (startup_plan_s2A4)
  (startup_plan_s2A4).

Definition startup_plan_segC : plan :=
  PSplit (EVar 5) 524277
  (PExt 4 []
   (PGhost (escale 4096 (EVar 394)) (ELit 8192)
   (PRun []
   (PSys YBrk
   (PRun []
   (PBrk2
   (startup_plan_brkfail1)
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
    (PRun [Symbols.Asan.s_asan_module_ctor_pc]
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
   (startup_plan_brkfail1))))))).

Definition startup_plan : plan :=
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
  (PRun [Symbols.Asan.s___init_ssp_p48]
  (PExt 1 [ELit Symbols.Asan.s___stack_chk_guard; ELit 8]
  (PRun [Symbols.Asan.s__ZN11__sanitizer24GetMaxUserVirtualAddressEv_p34]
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
  (PRun [Symbols.Asan.s__ZN11__sanitizer16internal_strncpyEPcPKcm]
  (PX XIStrncpy []
  (PRun [Symbols.Asan.s__ZN11__sanitizer16internal_strncpyEPcPKcm]
  (PX XIStrncpy []
  (PRun [Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv_p94]
  (PDropRange (ELit Symbols.Asan.s__ZN11__sanitizerL22process_name_cache_strE) (ELit 0xfff) (PDropRange (ELit
    Symbols.Asan.s__ZN11__sanitizerL21binary_name_cache_strE) (ELit 0xfff)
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
  (PRun [Symbols.Asan.s__ZN6__asan15InitializeFlagsEv_p750]
  (PRun [Symbols.Asan.s__ZN6__asan15InitializeFlagsEv_pbdc]
  (PRun [Symbols.Asan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_p4f0]
  (PRun [Symbols.Asan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_p970]
  (PRun [Symbols.Asan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_pde8]
  (PRun [Symbols.Asan.s__ZN6__asan15InitializeFlagsEv_pc3c]
  (PRun [Symbols.Asan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_p4f0]
  (PRun [Symbols.Asan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_p970]
  (PRun [Symbols.Asan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_pde8]
  (PRun [Symbols.Asan.s__ZN6__asan15InitializeFlagsEv_pc8c]
  (PRun [Symbols.Asan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_p4f0]
  (PRun [Symbols.Asan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_p970]
  (PRun [Symbols.Asan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE_pde8]
  (PRun [Symbols.Asan.s__ZN6__asan15InitializeFlagsEv_pc9c]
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
  (PRun [Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv_p98]
  (PDropRange (escale 4096 (EVar 78)) (ELit 0x10000)
  (PHandoff 10 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_ranges : list (Z * nat) := [(Symbols.Asan.Sec.s_text_m4, 20%nat);
  (Symbols.Asan.s__ZN6__asan16AllocatorOptions7SetFromEPKNS_5FlagsEPKN11__sanitizer11CommonFlagsE, 16%nat);
  (Symbols.Asan.s__ZNK6__asan13AsanChunkView14GetFreeStackIdEv_p18, 84%nat);
  (Symbols.Asan.s__ZN6__lsan12ForEachChunkEPFvmPvES0__p114, 12%nat);
  (Symbols.Asan.s__ZN6__asan9Allocator18GetAsanChunkByAddrEm_p48, 8%nat);
  (Symbols.Asan.s__ZN6__asan9Allocator18GetAsanChunkByAddrEm_p118, 12%nat);
  (Symbols.Asan.s___sanitizer_get_allocated_size_pe4, 12%nat);
  (Symbols.Asan.s___sanitizer_get_allocated_begin_p38, 36%nat);
  (Symbols.Asan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE4InitEim_p10c,
    48%nat);
  (Symbols.Asan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE4InitEim_p24c,
    12%nat);
  (Symbols.Asan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20MapWithCallbackOrDieEmmPKc_p4c,
    24%nat);
  (Symbols.Asan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20MapWithCallbackOrDieEmmPKc_pec,
    24%nat);
  (Symbols.Asan.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE_p27c, 24%nat);
  (Symbols.Asan.s__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv_pe8,
    12%nat);
  (Symbols.Asan.s__ZN6__asan14AsanDeactivateEv_pe0, 12%nat);
  (Symbols.Asan.s__ZN6__asan12AsanActivateEv_pa8, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer11FlagHandlerIbE5ParseEPKc, 28%nat);
  (Symbols.Asan.s__ZN11__sanitizer11FlagHandlerIbE5ParseEPKc_pc0, 12%nat);
  (Symbols.Asan.s__ZN6__asan9FakeStack17AddrIsInFakeStackEmPmS1__pd0, 28%nat);
  (Symbols.Asan.s__ZN6__asan9FakeStack6CreateEm_p78, 16%nat);
  (Symbols.Asan.s__ZN6__asan9FakeStack16ForEachFakeFrameEPFvmmPvES1__p124, 888%nat);
  (Symbols.Asan.s__ZN6__asan15InitializeFlagsEv_pdfc, 4%nat);
  (Symbols.Asan.s__ZN6__asan15InitializeFlagsEv_pe1c, 8%nat);
  (Symbols.Asan.s__ZN6__asan15InitializeFlagsEv_pe7c, 52%nat);
  (Symbols.Asan.s__ZN11__sanitizer8DenseMapImNS_13IntrusiveListIN6__asan14GlobalListNodeEEENS_12DenseMapInfoImEENS_6detail12DenseMapPairImS4_EEE15allocateBucketsEj_p208,
    12%nat);
  (Symbols.Asan.s___interceptor_trampoline___tls_get_addr, 4%nat);
  (Symbols.Asan.s_real_pthread_attr_getstack_p8, 32%nat);
  (Symbols.Asan.s__ZN11__sanitizer21internal_pthread_joinEPvPS0__p8, 40%nat);
  (Symbols.Asan.s__ZN6__asan26InitializeAsanInterceptorsEv_pbc, 36%nat);
  (Symbols.Asan.s__ZN11__sanitizer11AddrHashMapI25CommonInterceptorMetadataLm31051EE7releaseEPNS2_6HandleE_p384,
    6624%nat);
  (Symbols.Asan.s__ZN11__sanitizer4SortI10ioctl_desc18ioctl_desc_compareEEvPT_mT0_, 112%nat);
  (Symbols.Asan.s____interceptor_memset_p8c, 36%nat);
  (Symbols.Asan.s____interceptor_memset_p19c, 4%nat);
  (Symbols.Asan.s____interceptor_memset_p1dc, 12%nat);
  (Symbols.Asan.s____interceptor_memset_p2ec, 100%nat);
  (Symbols.Asan.s____interceptor_memcpy_p5ec, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer34InitializeMemintrinsicInterceptorsEv_p2c, 12%nat);
  (Symbols.Asan.Sec.s_text_p20fcc, 24%nat);
  (Symbols.Asan.s__ZN6__asan23AsanCheckIncompatibleRTEv_p130, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer14DlSymAllocatorI10DlsymAllocE8AllocateEmm_pc4, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer4SortIN6__asan14AllocationSiteEZNS1_11HeapProfile5PrintEmmEUlRKS2_S5_E_EEvPT_mT0__p1c8,
    52%nat);
  (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh_p154, 8%nat);
  (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh_p224, 40%nat);
  (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh_p364, 16%nat);
  (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh_p4f4, 32%nat);
  (Symbols.Asan.s___asan_address_is_poisoned_p2c, 76%nat);
  (Symbols.Asan.s___asan_region_is_poisoned_p15c, 20%nat);
  (Symbols.Asan.s__ZN6__asan22PlatformUnpoisonStacksEv_pe8, 20%nat);
  (Symbols.Asan.s__ZN6__asan11AsanTSDInitEPFvPvE_p78, 8%nat);
  (Symbols.Asan.s__ZN6__asan10AsanTSDGetEv_p3c, 8%nat);
  (Symbols.Asan.s__ZN6__asan15PlatformTSDDtorEPv_p7c, 12%nat);
  (Symbols.Asan.s__ZN6__asanL10BeforeForkEv_p5c, 8%nat);
  (Symbols.Asan.s__ZN6__asan23InstallAtExitCheckLeaksEv_p2c, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer24InternalMmapVectorNoCtorIcLb1EE7ReallocEm_pf4, 8%nat);
  (Symbols.Asan.s__ZN6__asan20InitializeHighMemEndEv, 28%nat);
  (Symbols.Asan.s__ZN6__asan15AsanInitFromRtlEv_p8c, 44%nat);
  (Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv_pbc, 104%nat);
  (Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv_p2ac, 16%nat);
  (Symbols.Asan.s___asan_set_death_callback, 56%nat);
  (Symbols.Asan.s__ZN6__asanL11CheckUnwindEv_p88, 4%nat);
  (Symbols.Asan.s__ZN6__asanL23force_interface_symbolsEv, 8%nat);
  (Symbols.Asan.s__ZN6__asanL23force_interface_symbolsEv_p2d0, 8%nat);
  (Symbols.Asan.s__ZN6__asanL23force_interface_symbolsEv_p320, 108%nat);
  (Symbols.Asan.s__ZN6__asan19SealedReserveShadowEv_p1d8, 40%nat);
  (Symbols.Asan.s__ZN6__asan22InitializeShadowMemoryEv_p288, 12%nat);
  (Symbols.Asan.s__ZN6__asan20SetMallocContextSizeEj, 4%nat);
  (Symbols.Asan.s__ZN6__asanL19GetAccumulatedStatsEPNS_9AsanStatsE_p460, 16%nat);
  (Symbols.Asan.s__ZN6__asanL16MergeThreadStatsEPN11__sanitizer17ThreadContextBaseEPv_p30, 32%nat);
  (Symbols.Asan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE_p1a4, 8%nat);
  (Symbols.Asan.s__ZN6__asan27GetThreadContextByTidLockedEj_pd4, 40%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread6CreateEPKvmjPN11__sanitizer10StackTraceEb_pa8, 8%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread6CreateEPKvmjPN11__sanitizer10StackTraceEb_pe8, 40%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread7DestroyEv_p210, 28%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread31ClearShadowForThreadStackAndTLSEv_p58, 20%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread31ClearShadowForThreadStackAndTLSEv_p168, 12%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread12stack_bottomEv_p4c, 12%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread32AsyncSignalSafeLazyInitFakeStackEv_p44, 24%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread32AsyncSignalSafeLazyInitFakeStackEv_p164, 32%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread32AsyncSignalSafeLazyInitFakeStackEv_p224, 16%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p54, 20%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_pc4, 36%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p204, 20%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p304, 32%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread20SetThreadStackAndTlsEPKNS0_11InitOptionsE, 36%nat);
  (Symbols.Asan.s__ZN6__asan10AsanThread20SetThreadStackAndTlsEPKNS0_11InitOptionsE_pb0, 16%nat);
  (Symbols.Asan.s__ZN6__asan16CreateMainThreadEv, 48%nat);
  (Symbols.Asan.s__ZN6__asan16SetCurrentThreadEPNS_10AsanThreadE, 24%nat);
  (Symbols.Asan.s_f_5da48, 44%nat);
  (Symbols.Asan.s__ZN6__asanL20GetAsanThreadContextEj_p100, 44%nat);
  (Symbols.Asan.s__ZN6__asanL20GetAsanThreadContextEj_p1c0, 32%nat);
  (Symbols.Asan.s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE_pc0,
    72%nat);
  (Symbols.Asan.s__ZN11__sanitizer31SetLowLevelAllocateMinAlignmentEm, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer31SetLowLevelAllocateMinAlignmentEm_p40, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer22AllocatorMayReturnNullEv_p8, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer18LargeMmapAllocatorINS_20NoOpMapUnmapCallbackENS_32LargeMmapAllocatorPtrArrayStaticENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv_p194,
    4%nat);
  (Symbols.Asan.s__ZNK11__sanitizer12LoadedModule15containsAddressEm_p24, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer17IncreaseTotalMmapEm_p28, 16%nat);
  (Symbols.Asan.s__ZN11__sanitizer17UpdateProcessNameEv_p84, 40%nat);
  (Symbols.Asan.s__ZN11__sanitizer14SleepForMillisEj_pc, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer15WaitForDebuggerEjPKc_p48, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer10ReportFile17ReopenIfNecessaryEv_p210, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer10ReportFile13SetReportPathEPKc_p38, 28%nat);
  (Symbols.Asan.s__ZN11__sanitizer10ReportFile13SetReportPathEPKc_p1d8, 16%nat);
  (Symbols.Asan.s__ZN11__sanitizer16FindPathToBinaryEPKc_p228, 92%nat);
  (Symbols.Asan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE, 1204%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser21PrintFlagDescriptionsEv_p114, 28%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p94, 24%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p184, 44%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p254, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p304, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser18ParseStringFromEnvEPKc_pe4, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser11ParseStringEPKcS2_, 64%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser9ParseFileEPKcb_p18c, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser15RegisterHandlerEPKcPNS_15FlagHandlerBaseES2__p58, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer15internal_memcmpEPKvS1_m_p30, 12%nat);
  (Symbols.Asan.s___sanitizer_internal_memmove_p54, 28%nat);
  (Symbols.Asan.s__ZN11__sanitizer16internal_strcspnEPKcS1__p4c, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer15internal_strchrEPKci_p28, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer15internal_strdupEPKc_p64, 28%nat);
  (Symbols.Asan.s__ZN11__sanitizer16internal_strlcatEPcPKcm_p124, 16%nat);
  (Symbols.Asan.s__ZN11__sanitizer16internal_strncpyEPcPKcm, 28%nat);
  (Symbols.Asan.s__ZN11__sanitizer15internal_strstrEPKcS1__p90, 40%nat);
  (Symbols.Asan.s__ZN11__sanitizer19internal_sigfillsetEPNS_20__sanitizer_sigset_tE_p8, 16%nat);
  (Symbols.Asan.s__ZN11__sanitizer6GetTidEv, 24%nat);
  (Symbols.Asan.s__ZN11__sanitizer12ThreadLister10LoadStatusEy_p164, 64%nat);
  (Symbols.Asan.s__ZN11__sanitizer11GetPageSizeEv, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer14internal_cloneEPFiPvES0_iS0_PiS0_S3__p74, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer19GetHandleSignalModeEi_p54, 4%nat);
  (Symbols.Asan.s_f_65658, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer9Semaphore4PostEj_p30, 64%nat);
  (Symbols.Asan.s__ZN11__sanitizer9MmapNamedEPvmiiPKc_p70, 28%nat);
  (Symbols.Asan.s__ZN11__sanitizer14MmapFixedOrDieEmmPKc, 68%nat);
  (Symbols.Asan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi_p150, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer9VSNPrintfEPciPKcPv_p5b4, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer18SuppressionContextC1EPPKci, 16%nat);
  (Symbols.Asan.s__ZN11__sanitizer18SuppressionContextC1EPPKci_p50, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer18SuppressionContext13ParseFromFileEPKc_p1d4, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer18SuppressionContext13ParseFromFileEPKc_p234, 36%nat);
  (Symbols.Asan.s__ZN11__sanitizer18SuppressionContext5ParseEPKc_pa8, 24%nat);
  (Symbols.Asan.s__ZN11__sanitizer18SuppressionContext5ParseEPKc_p248, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer12DTLS_DestroyEv_p118, 12%nat);
  (Symbols.Asan.s___sanitizer_get_dtls_size_p44, 12%nat);
  (Symbols.Asan.s___sanitizer_get_dtls_size_pc4, 60%nat);
  (Symbols.Asan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_pf4, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p1c4, 36%nat);
  (Symbols.Asan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p2e4, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p344, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer24InternalMmapVectorNoCtorImLb0EE7ReallocEm_pfc, 88%nat);
  (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p124, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p164, 16%nat);
  (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p1b4, 44%nat);
  (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p284, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p2c4, 44%nat);
  (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p414, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry12FinishThreadEj_p454, 40%nat);
  (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry11StartThreadEjyNS_10ThreadTypeEPv_p12c, 48%nat);
  (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry11StartThreadEjyNS_10ThreadTypeEPv_p20c, 28%nat);
  (Symbols.Asan.s_f_6ac28, 48%nat);
  (Symbols.Asan.s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapImjNS_12DenseMapInfoImEENS_6detail12DenseMapPairImjEEEEmjS3_S6_E18moveFromOldBucketsEPS6_S9__p138,
    8%nat);
  (Symbols.Asan.s__ZN11__sanitizer14AddDieCallbackEPFvvE_p2c, 12%nat);
  (Symbols.Asan.s_f_6b6e8, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer13WriteToSyslogEPKc_pf0, 36%nat);
  (Symbols.Asan.s__ZN11__sanitizer18internal_sigactionEiPKvPv_pc, 44%nat);
  (Symbols.Asan.s__ZN11__sanitizer26GetThreadStackTopAndBottomEbPmS0__p108, 12%nat);
  (Symbols.Asan.s_f_6c5e8, 32%nat);
  (Symbols.Asan.s__ZN11__sanitizerL6GetTlsEPmS0__p26c, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizerL6GetTlsEPmS0__p29c, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizerL6GetTlsEPmS0__p2dc, 36%nat);
  (Symbols.Asan.s__ZN11__sanitizerL6GetTlsEPmS0__p3ec, 36%nat);
  (Symbols.Asan.s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0__pac, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer6GetRSSEv_p188, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer29InitializePlatformCommonFlagsEPNS_11CommonFlagsE, 64%nat);
  (Symbols.Asan.s__ZN11__sanitizer24InternalMmapVectorNoCtorINS_12_GLOBAL__N_18TlsBlockELb0EE7ReallocEm, 48%nat);
  (Symbols.Asan.s__ZN11__sanitizer20DontDumpShadowMemoryEmm_p18, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer28DisableCoreDumperIfNecessaryEv_p48, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer5AbortEv_p48, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer27InstallDeadlySignalHandlersEPFviPvS0_E, 40%nat);
  (Symbols.Asan.s__ZN11__sanitizerL21MaybeInstallSigactionEiPFviPvS0_E_p88, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer23MmapFixedSuperNoReserveEmmPKc_p5c, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer20ReservedAddressRange4InitEmPKcm_p4c, 24%nat);
  (Symbols.Asan.s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizerL25TracerThreadSignalHandlerEiPNS_19__sanitizer_siginfoEPv_p1e4, 20%nat);
  (Symbols.Asan.s__ZN6__lsan5Flags11SetDefaultsEv, 264%nat);
  (Symbols.Asan.s__ZN6__lsan22LeakSuppressionContext8SuppressEjmm_p1c4, 12%nat);
  (Symbols.Asan.s__ZN6__lsan14InitCommonLsanEv_p7c, 8%nat);
  (Symbols.Asan.s___lsan_unregister_root_region_p480, 8%nat);
  (Symbols.Asan.s__ZN6__lsanL32LockStuffAndStopTheWorldCallbackEP12dl_phdr_infomPv_p38, 28%nat);
  (Symbols.Asan.s__ZN7__ubsan22InitializeSuppressionsEv_p78, 28%nat);
  (Symbols.Asan.s__ZN7__ubsan12InitAsPluginEv_p8c, 104%nat);
  (Symbols.Asan.s_LLVMFuzzerTestOneInput_p3d4, 8%nat);
  (0x88658, 28%nat);
  (Symbols.Asan.s_sysconf_p9c, 24%nat);
  (Symbols.Asan.s_sysconf_p1fc, 52%nat);
  (Symbols.Asan.s___init_libc_pb0, 36%nat);
  (Symbols.Asan.s___init_libc_p210, 20%nat);
  (Symbols.Asan.s___libc_start_init_p44, 40%nat);
  (Symbols.Asan.s___copy_tls_pd0, 96%nat);
  (Symbols.Asan.s___init_tls_p1a0, 79%nat);
  (Symbols.Asan.s___init_ssp_p3c, 12%nat);
  (Symbols.Asan.s_atexit, 24%nat);
  (Symbols.Asan.s_atexit_p70, 24%nat);
  (Symbols.Asan.s___syscall_ret, 4%nat);
  (Symbols.Asan.s___syscall_ret_p30, 84%nat);
  (Symbols.Asan.s_dl_iterate_phdr_p168, 16%nat);
  (Symbols.Asan.s___libc_calloc_p12c, 4%nat);
  (Symbols.Asan.s_nontrivial_free_p3d4, 48%nat);
  (Symbols.Asan.s___malloc_alloc_meta_pec, 116%nat);
  (Symbols.Asan.s___malloc_alloc_meta_p2cc, 16%nat);
  (Symbols.Asan.s___libc_malloc_impl_p54, 8%nat);
  (Symbols.Asan.s___libc_malloc_impl_pd4, 8%nat);
  (Symbols.Asan.s___libc_malloc_impl_p1f4, 16%nat);
  (Symbols.Asan.s___libc_malloc_impl_p2b4, 8%nat);
  (Symbols.Asan.s___libc_malloc_impl_p2f4, 56%nat);
  (Symbols.Asan.s_alloc_slot_p1d4, 72%nat);
  (Symbols.Asan.s_alloc_slot_p304, 88%nat);
  (Symbols.Asan.s_alloc_slot_p574, 44%nat);
  (Symbols.Asan.s_alloc_slot_p634, 96%nat);
  (Symbols.Asan.s_alloc_slot_p7c4, 8%nat);
  (Symbols.Asan.s_alloc_slot_p854, 68%nat);
  (Symbols.Asan.s_enframe_pd0, 32%nat);
  (Symbols.Asan.s___vsyslog_p310, 80%nat);
  (Symbols.Asan.s_memcmp_p24, 8%nat);
  (Symbols.Asan.s_memcpy_p114, 8%nat);
  (Symbols.Asan.s_memcpy_p154, 12%nat);
  (Symbols.Asan.s_memcpy_p3b4, 8%nat);
  (Symbols.Asan.s_memset, 64%nat);
  (Symbols.Asan.s_strnlen_p38, 8%nat);
  (Symbols.Asan.s___lock_p1f4, 4%nat);
  (Symbols.Asan.s___lock_p284, 4%nat);
  (Symbols.Asan.s___tls_get_addr, 56%nat);
  (Symbols.Asan.s_pthread_getattr_np_p174, 8%nat);
  (Symbols.Asan.s___timedwait_pa8, 32%nat);
  (Symbols.Asan.s___pthread_key_create_p84, 20%nat);
  (Symbols.Asan.s___pthread_rwlock_tryrdlock_p50, 28%nat);
  (Symbols.Asan.s___pthread_rwlock_unlock_p9c, 16%nat);
  (Symbols.Asan.s___pthread_rwlock_timedwrlock_pf0, 20%nat);
  (Symbols.Asan.s___pthread_setcancelstate_p24, 20%nat);
  (Symbols.Asan.s___vm_wait, 8%nat);
  (Symbols.Asan.s___vm_wait_p30, 8%nat)]%Z.
Definition startup_plan_ranges_0 : list (Z * nat) := [(Symbols.Asan.Sec.s_text_m4, 20%nat);
  (Symbols.Asan.s__ZN6__asan14AsanDeactivateEv_pe0, 12%nat);
  (Symbols.Asan.s__ZN6__asan12AsanActivateEv_pa8, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer11FlagHandlerIbE5ParseEPKc, 28%nat);
  (Symbols.Asan.s__ZN11__sanitizer11FlagHandlerIbE5ParseEPKc_pc0, 12%nat);
  (Symbols.Asan.s__ZN6__asan15SetTLSFakeStackEPNS_9FakeStackE_p2c, 876%nat);
  (Symbols.Asan.s__ZN6__asan15InitializeFlagsEv_pdfc, 4%nat);
  (Symbols.Asan.s__ZN6__asan15InitializeFlagsEv_pe1c, 8%nat);
  (Symbols.Asan.s__ZN6__asan15InitializeFlagsEv_pe7c, 52%nat);
  (Symbols.Asan.s__ZN11__sanitizer4SortI10ioctl_desc18ioctl_desc_compareEEvPT_mT0__p150, 20%nat);
  (Symbols.Asan.s____interceptor_memset_pcc, 20%nat);
  (Symbols.Asan.s____interceptor_memset_p2ec, 20%nat);
  (Symbols.Asan.s____interceptor_memcpy_p12c, 24%nat);
  (Symbols.Asan.s_f_52658, 4%nat);
  (Symbols.Asan.Sec.s_text_p20fcc, 24%nat);
  (Symbols.Asan.s__ZN6__asan23AsanCheckIncompatibleRTEv_p130, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer4SortIN6__asan14AllocationSiteEZNS1_11HeapProfile5PrintEmmEUlRKS2_S5_E_EEvPT_mT0__p1c8,
    8%nat);
  (Symbols.Asan.s__ZN11__sanitizer24InternalMmapVectorNoCtorIcLb1EE7ReallocEm_pf4, 8%nat);
  (Symbols.Asan.s__ZN6__asan20InitializeHighMemEndEv, 28%nat);
  (Symbols.Asan.s__ZN6__asan15AsanInitFromRtlEv_p8c, 16%nat);
  (Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv_p4c, 24%nat);
  (Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv_pbc, 20%nat);
  (Symbols.Asan.s___asan_set_death_callback, 32%nat);
  (Symbols.Asan.s__ZN6__asanL23force_interface_symbolsEv_p320, 108%nat);
  (Symbols.Asan.s__ZN6__asan20SetMallocContextSizeEj, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer12InternalFreeEPvPNS_30SizeClassAllocator32LocalCacheINS_20SizeClassAllocator32INS_4AP32EEEEE_pc0,
    28%nat);
  (Symbols.Asan.s__ZN11__sanitizer17LowLevelAllocator8AllocateEm_p6c, 40%nat);
  (Symbols.Asan.s__ZN11__sanitizer18LargeMmapAllocatorINS_20NoOpMapUnmapCallbackENS_32LargeMmapAllocatorPtrArrayStaticENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv_p194,
    4%nat);
  (Symbols.Asan.s__ZNK11__sanitizer12LoadedModule15containsAddressEm_p24, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer17IncreaseTotalMmapEm_p28, 16%nat);
  (Symbols.Asan.s__ZN11__sanitizer17UpdateProcessNameEv_p84, 40%nat);
  (Symbols.Asan.s__ZN11__sanitizer14SleepForMillisEj_pc, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer15WaitForDebuggerEjPKc_p48, 4%nat);
  (Symbols.Asan.s___sanitizer_set_report_path_pc, 88%nat);
  (Symbols.Asan.s__ZN11__sanitizer19RegisterCommonFlagsEPNS_10FlagParserEPNS_11CommonFlagsE, 1204%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser21PrintFlagDescriptionsEv_p114, 28%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p94, 24%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p184, 44%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p254, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser10parse_flagEPKc_p304, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser18ParseStringFromEnvEPKc_pe4, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser11ParseStringEPKcS2_, 64%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser9ParseFileEPKcb_p18c, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer10FlagParser15RegisterHandlerEPKcPNS_15FlagHandlerBaseES2__p58, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer15internal_memcmpEPKvS1_m_p30, 12%nat);
  (Symbols.Asan.s___sanitizer_internal_memmove_p54, 28%nat);
  (Symbols.Asan.s__ZN11__sanitizer15internal_strlenEPKc_p18, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer16internal_strlcatEPcPKcm_p124, 16%nat);
  (Symbols.Asan.s__ZN11__sanitizer16internal_strncpyEPcPKcm, 28%nat);
  (Symbols.Asan.s__ZN11__sanitizer19internal_sigfillsetEPNS_20__sanitizer_sigset_tE_p8, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer6GetTidEv, 24%nat);
  (Symbols.Asan.s__ZN11__sanitizer12ThreadLister10LoadStatusEy_p164, 64%nat);
  (Symbols.Asan.s__ZN11__sanitizer11GetPageSizeEv, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer9Semaphore4PostEj_p30, 64%nat);
  (Symbols.Asan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi, 20%nat);
  (Symbols.Asan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi_p150, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer29InitializePlatformCommonFlagsEPNS_11CommonFlagsE, 4%nat);
  (Symbols.Asan.s__ZN6__lsan5Flags11SetDefaultsEv, 264%nat);
  (Symbols.Asan.s___lsan_unregister_root_region_p480, 8%nat);
  (Symbols.Asan.s__ZN7__ubsan12InitAsPluginEv_pac, 96%nat);
  (Symbols.Asan.s_LLVMFuzzerTestOneInput_p3d4, 4%nat);
  (0x88658, 28%nat);
  (Symbols.Asan.s_sysconf_p9c, 24%nat);
  (Symbols.Asan.s_sysconf_p1fc, 52%nat);
  (Symbols.Asan.s___init_libc_pb0, 36%nat);
  (Symbols.Asan.s___init_libc_p210, 20%nat);
  (Symbols.Asan.s___libc_start_init_p44, 40%nat);
  (Symbols.Asan.s___copy_tls_pd0, 96%nat);
  (Symbols.Asan.s___init_tls_p1a0, 79%nat);
  (Symbols.Asan.s___init_ssp_p3c, 12%nat);
  (Symbols.Asan.s___testcancel, 4%nat)]%Z.
Definition startup_plan_ranges_A : list (Z * nat) :=
  [(Symbols.Asan.s__ZN6__asan16AllocatorOptions7SetFromEPKNS_5FlagsEPKN11__sanitizer11CommonFlagsE, 16%nat);
    (Symbols.Asan.s__ZNK6__asan13AsanChunkView14GetFreeStackIdEv_p18, 84%nat);
    (Symbols.Asan.s__ZN6__lsan12ForEachChunkEPFvmPvES0__p114, 12%nat);
    (Symbols.Asan.s__ZN6__asan9Allocator18GetAsanChunkByAddrEm_p48, 8%nat);
    (Symbols.Asan.s__ZN6__asan9Allocator18GetAsanChunkByAddrEm_p118, 12%nat);
    (Symbols.Asan.s___sanitizer_get_allocated_size_pe4, 12%nat);
    (Symbols.Asan.s___sanitizer_get_allocated_begin_p38, 36%nat);
    (Symbols.Asan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE4InitEim_p10c,
      48%nat);
    (Symbols.Asan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE4InitEim_p24c,
      12%nat);
    (Symbols.Asan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20MapWithCallbackOrDieEmmPKc_p4c,
      24%nat);
    (Symbols.Asan.s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20MapWithCallbackOrDieEmmPKc_pec,
      24%nat);
    (Symbols.Asan.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE_p27c, 24%nat);
    (Symbols.Asan.s__ZNK11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE13GetBlockBeginEPKv_pe8,
      12%nat);
    (Symbols.Asan.s__ZN11__sanitizer8DenseMapImNS_13IntrusiveListIN6__asan14GlobalListNodeEEENS_12DenseMapInfoImEENS_6detail12DenseMapPairImS4_EEE15allocateBucketsEj_p208,
      12%nat);
    (Symbols.Asan.s___interceptor_trampoline___tls_get_addr, 4%nat);
    (Symbols.Asan.s_real_pthread_attr_getstack_p8, 32%nat);
    (Symbols.Asan.s__ZN11__sanitizer21internal_pthread_joinEPvPS0__p8, 40%nat);
    (Symbols.Asan.s__ZN6__asan26InitializeAsanInterceptorsEv_pbc, 36%nat);
    (Symbols.Asan.s__ZN11__sanitizer11AddrHashMapI25CommonInterceptorMetadataLm31051EE7releaseEPNS2_6HandleE_p384,
      6624%nat);
    (Symbols.Asan.s__ZN11__sanitizer4SortI10ioctl_desc18ioctl_desc_compareEEvPT_mT0_, 112%nat);
    (Symbols.Asan.s____interceptor_memset_p8c, 16%nat);
    (Symbols.Asan.s____interceptor_memset_p19c, 4%nat);
    (Symbols.Asan.s____interceptor_memset_p1dc, 12%nat);
    (Symbols.Asan.s____interceptor_memcpy_p5ec, 8%nat);
    (Symbols.Asan.s__ZN11__sanitizer34InitializeMemintrinsicInterceptorsEv_p2c, 12%nat);
    (Symbols.Asan.Sec.s_text_p20fcc, 24%nat);
    (Symbols.Asan.s__ZN6__asan23AsanCheckIncompatibleRTEv_p130, 12%nat);
    (Symbols.Asan.s__ZN11__sanitizer14DlSymAllocatorI10DlsymAllocE8AllocateEmm_pc4, 4%nat);
    (Symbols.Asan.s__ZN11__sanitizer4SortIN6__asan14AllocationSiteEZNS1_11HeapProfile5PrintEmmEUlRKS2_S5_E_EEvPT_mT0__p1c8,
      52%nat);
    (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh_p154, 8%nat);
    (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh_p224, 36%nat);
    (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh_p364, 16%nat);
    (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh_p4f4, 32%nat);
    (Symbols.Asan.s___asan_address_is_poisoned_p2c, 76%nat);
    (Symbols.Asan.s___asan_region_is_poisoned_p15c, 20%nat);
    (Symbols.Asan.s__ZN6__asan22PlatformUnpoisonStacksEv_pe8, 20%nat);
    (Symbols.Asan.s__ZN6__asan11AsanTSDInitEPFvPvE_p78, 8%nat);
    (Symbols.Asan.s__ZN6__asan10AsanTSDGetEv_p3c, 8%nat);
    (Symbols.Asan.s__ZN6__asan20InitializeHighMemEndEv, 28%nat);
    (Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv_p8c, 8%nat);
    (Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv_pbc, 80%nat);
    (Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv_p2ac, 16%nat);
    (Symbols.Asan.s___asan_init_p8c, 20%nat);
    (Symbols.Asan.s__ZN6__asanL11CheckUnwindEv_p88, 4%nat);
    (Symbols.Asan.s__ZN6__asan19SealedReserveShadowEv_p1d8, 40%nat);
    (Symbols.Asan.s__ZN6__asan22InitializeShadowMemoryEv_p288, 12%nat);
    (Symbols.Asan.s__ZN6__asan20SetMallocContextSizeEj, 4%nat);
    (Symbols.Asan.s__ZN6__asanL19GetAccumulatedStatsEPNS_9AsanStatsE_p460, 16%nat);
    (Symbols.Asan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE_p1a4, 8%nat);
    (Symbols.Asan.s__ZN6__asan27GetThreadContextByTidLockedEj_pd4, 40%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread6CreateEPKvmjPN11__sanitizer10StackTraceEb_pa8, 8%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread6CreateEPKvmjPN11__sanitizer10StackTraceEb_pe8, 40%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread7DestroyEv_p210, 12%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread32AsyncSignalSafeLazyInitFakeStackEv_p224, 16%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p54, 12%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread20SetThreadStackAndTlsEPKNS0_11InitOptionsE, 16%nat);
    (Symbols.Asan.s__ZN6__asan16CreateMainThreadEv, 24%nat);
    (Symbols.Asan.s__ZN6__asan16SetCurrentThreadEPNS_10AsanThreadE, 24%nat);
    (Symbols.Asan.s__ZN6__asanL20GetAsanThreadContextEj, 40%nat);
    (Symbols.Asan.s__ZN6__asanL20GetAsanThreadContextEj_p100, 44%nat);
    (Symbols.Asan.s__ZN6__asanL20GetAsanThreadContextEj_p1c0, 32%nat);
    (Symbols.Asan.s__ZN11__sanitizer26GetGlobalLowLevelAllocatorEv_p8, 60%nat);
    (Symbols.Asan.s__ZN11__sanitizer17LowLevelAllocator8AllocateEm_pfc, 4%nat);
    (Symbols.Asan.s__ZN11__sanitizer31SetLowLevelAllocateMinAlignmentEm, 12%nat);
    (Symbols.Asan.s__ZN11__sanitizer31SetLowLevelAllocateMinAlignmentEm_p40, 8%nat);
    (Symbols.Asan.s__ZN11__sanitizer22AllocatorMayReturnNullEv_p8, 8%nat);
    (Symbols.Asan.s__ZNK11__sanitizer12LoadedModule15containsAddressEm_p24, 8%nat);
    (Symbols.Asan.s__ZN11__sanitizer17IncreaseTotalMmapEm_p28, 16%nat);
    (Symbols.Asan.s__ZN11__sanitizer14SleepForMillisEj_pc, 4%nat);
    (Symbols.Asan.s__ZN11__sanitizer15WaitForDebuggerEjPKc_p48, 4%nat);
    (Symbols.Asan.s__ZN11__sanitizer10ReportFile17ReopenIfNecessaryEv_p210, 12%nat);
    (Symbols.Asan.s__ZN11__sanitizer10ReportFile13SetReportPathEPKc_p38, 28%nat);
    (Symbols.Asan.s__ZN11__sanitizer10ReportFile13SetReportPathEPKc_p1d8, 16%nat);
    (Symbols.Asan.s__ZN11__sanitizer16FindPathToBinaryEPKc_p228, 8%nat);
    (Symbols.Asan.s__ZN11__sanitizer15internal_memcmpEPKvS1_m_p30, 12%nat);
    (Symbols.Asan.s__ZN11__sanitizer15internal_strstrEPKcS1__p90, 40%nat);
    (Symbols.Asan.s__ZN11__sanitizer19internal_sigfillsetEPNS_20__sanitizer_sigset_tE_p8, 16%nat);
    (Symbols.Asan.s__ZN11__sanitizer12ThreadLister10LoadStatusEy_p164, 64%nat);
    (Symbols.Asan.s__ZN11__sanitizer11GetPageSizeEv, 4%nat);
    (Symbols.Asan.s__ZN11__sanitizer14internal_cloneEPFiPvES0_iS0_PiS0_S3__p74, 20%nat);
    (Symbols.Asan.s__ZN11__sanitizer19GetHandleSignalModeEi_p54, 4%nat);
    (Symbols.Asan.s_f_65658, 4%nat);
    (Symbols.Asan.s__ZN11__sanitizer9Semaphore4PostEj_p30, 64%nat);
    (Symbols.Asan.s__ZN11__sanitizer9MmapNamedEPvmiiPKc_p70, 28%nat);
    (Symbols.Asan.s__ZN11__sanitizer14MmapFixedOrDieEmmPKc, 68%nat);
    (Symbols.Asan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi, 20%nat);
    (Symbols.Asan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi_p150, 12%nat);
    (Symbols.Asan.s__ZN11__sanitizer9VSNPrintfEPciPKcPv_p5b4, 4%nat);
    (Symbols.Asan.s__ZN11__sanitizer12DTLS_DestroyEv_p118, 12%nat);
    (Symbols.Asan.s___sanitizer_get_dtls_size_p44, 12%nat);
    (Symbols.Asan.s___sanitizer_get_dtls_size_pc4, 60%nat);
    (Symbols.Asan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_pf4, 12%nat);
    (Symbols.Asan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p1c4, 36%nat);
    (Symbols.Asan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p2e4, 20%nat);
    (Symbols.Asan.s__ZN11__sanitizer24InternalMmapVectorNoCtorImLb0EE7ReallocEm_pfc, 88%nat);
    (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p124, 4%nat);
    (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p164, 16%nat);
    (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p1b4, 44%nat);
    (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p284, 12%nat);
    (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p2c4, 44%nat);
    (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry12CreateThreadEmbjjPv_p414, 12%nat);
    (Symbols.Asan.s_f_6ac28, 48%nat);
    (Symbols.Asan.s__ZN11__sanitizer12DenseMapBaseINS_8DenseMapImjNS_12DenseMapInfoImEENS_6detail12DenseMapPairImjEEEEmjS3_S6_E18moveFromOldBucketsEPS6_S9__p138,
      8%nat);
    (Symbols.Asan.s__ZN11__sanitizer14AddDieCallbackEPFvvE_p2c, 12%nat);
    (Symbols.Asan.s_f_6b6e8, 4%nat);
    (Symbols.Asan.s__ZN11__sanitizer13WriteToSyslogEPKc_pf0, 36%nat);
    (Symbols.Asan.s__ZN11__sanitizer18internal_sigactionEiPKvPv_pc, 40%nat);
    (Symbols.Asan.s_f_6c5e8, 32%nat);
    (Symbols.Asan.s__ZN11__sanitizerL6GetTlsEPmS0__p26c, 4%nat);
    (Symbols.Asan.s__ZN11__sanitizerL6GetTlsEPmS0__p29c, 8%nat);
    (Symbols.Asan.s__ZN11__sanitizerL6GetTlsEPmS0__p2dc, 36%nat);
    (Symbols.Asan.s__ZN11__sanitizerL6GetTlsEPmS0__p3ec, 32%nat);
    (Symbols.Asan.s__ZN11__sanitizer6GetRSSEv_p188, 4%nat);
    (Symbols.Asan.s__ZN11__sanitizer29InitializePlatformCommonFlagsEPNS_11CommonFlagsE, 64%nat);
    (Symbols.Asan.s__ZN11__sanitizer24InternalMmapVectorNoCtorINS_12_GLOBAL__N_18TlsBlockELb0EE7ReallocEm, 48%nat);
    (Symbols.Asan.s__ZN11__sanitizer20DontDumpShadowMemoryEmm_p18, 8%nat);
    (Symbols.Asan.s__ZN11__sanitizer28DisableCoreDumperIfNecessaryEv_p48, 8%nat);
    (Symbols.Asan.s__ZN11__sanitizer5AbortEv_p48, 4%nat);
    (Symbols.Asan.s__ZN11__sanitizer27InstallDeadlySignalHandlersEPFviPvS0_E, 40%nat);
    (Symbols.Asan.s__ZN11__sanitizerL21MaybeInstallSigactionEiPFviPvS0_E_p88, 8%nat);
    (Symbols.Asan.s__ZN11__sanitizer23MmapFixedSuperNoReserveEmmPKc_p5c, 12%nat);
    (Symbols.Asan.s__ZN11__sanitizer20ReservedAddressRange4InitEmPKcm_p4c, 24%nat);
    (Symbols.Asan.s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc, 4%nat);
    (Symbols.Asan.s__ZN11__sanitizerL25TracerThreadSignalHandlerEiPNS_19__sanitizer_siginfoEPv_p1e4, 20%nat);
    (0x88658, 28%nat);
    (Symbols.Asan.s_sysconf_p9c, 24%nat);
    (Symbols.Asan.s_sysconf_p1fc, 8%nat);
    (Symbols.Asan.s_atexit, 24%nat);
    (Symbols.Asan.s_atexit_p70, 24%nat);
    (Symbols.Asan.s___syscall_ret_p30, 84%nat);
    (Symbols.Asan.s_dl_iterate_phdr_p168, 16%nat);
    (Symbols.Asan.s_memset, 64%nat);
    (Symbols.Asan.s_strnlen_p38, 8%nat);
    (Symbols.Asan.s___lock_p1f4, 4%nat);
    (Symbols.Asan.s___lock_p284, 4%nat);
    (Symbols.Asan.s___tls_get_addr, 12%nat);
    (Symbols.Asan.s_pthread_getattr_np_p174, 8%nat);
    (Symbols.Asan.s___timedwait_pa8, 32%nat);
    (Symbols.Asan.s___pthread_key_create_p84, 20%nat);
    (Symbols.Asan.s___pthread_rwlock_tryrdlock_p50, 28%nat);
    (Symbols.Asan.s___pthread_rwlock_unlock_p9c, 16%nat);
    (Symbols.Asan.s___pthread_rwlock_timedwrlock_pf0, 20%nat);
    (Symbols.Asan.s___pthread_setcancelstate_p24, 16%nat)]%Z.
Definition startup_plan_ranges_B : list (Z * nat) :=
  [(Symbols.Asan.s__ZN6__asan9FakeStack17AddrIsInFakeStackEmPmS1__pd0, 28%nat);
    (Symbols.Asan.s__ZN6__asan9FakeStack6CreateEm_p78, 16%nat);
    (Symbols.Asan.s__ZN6__asan9FakeStack16ForEachFakeFrameEPFvmmPvES1__p124, 16%nat);
    (Symbols.Asan.s___interceptor_trampoline___tls_get_addr, 4%nat);
    (Symbols.Asan.s_real_pthread_attr_getstack_p8, 32%nat);
    (Symbols.Asan.s___interceptor_trampoline_memcpy, 4%nat);
    (Symbols.Asan.s____interceptor_memset_p2ec, 80%nat);
    (Symbols.Asan.s__ZN6__asan15CanPoisonMemoryEv_p8, 12%nat);
    (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh_p34, 28%nat);
    (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh_p154, 8%nat);
    (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh_p224, 40%nat);
    (Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh_p364, 16%nat);
    (Symbols.Asan.s__ZN6__asan11AsanTSDInitEPFvPvE_p78, 8%nat);
    (Symbols.Asan.s__ZN6__asan15PlatformTSDDtorEPv_p7c, 12%nat);
    (Symbols.Asan.s__ZN6__asanL10BeforeForkEv_p5c, 8%nat);
    (Symbols.Asan.s__ZN6__asan23InstallAtExitCheckLeaksEv_p2c, 4%nat);
    (Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv_p1fc, 8%nat);
    (Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv_p2ac, 16%nat);
    (Symbols.Asan.s__ZN6__asanL23force_interface_symbolsEv, 8%nat);
    (Symbols.Asan.s__ZN6__asanL23force_interface_symbolsEv_p2d0, 8%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread7DestroyEv_p210, 28%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread31ClearShadowForThreadStackAndTLSEv_p58, 20%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread31ClearShadowForThreadStackAndTLSEv_p168, 12%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread12stack_bottomEv_p4c, 12%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread32AsyncSignalSafeLazyInitFakeStackEv_p44, 24%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread32AsyncSignalSafeLazyInitFakeStackEv_p164, 32%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p74, 12%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_pc4, 36%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p204, 20%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread4InitEPKNS0_11InitOptionsE_p304, 32%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread20SetThreadStackAndTlsEPKNS0_11InitOptionsE_p40, 20%nat);
    (Symbols.Asan.s__ZN6__asan10AsanThread20SetThreadStackAndTlsEPKNS0_11InitOptionsE_pb0, 16%nat);
    (Symbols.Asan.s__ZN6__asan16CreateMainThreadEv_p50, 28%nat);
    (Symbols.Asan.s_f_5da48, 4%nat);
    (Symbols.Asan.s__ZNK11__sanitizer12LoadedModule15containsAddressEm_p24, 8%nat);
    (Symbols.Asan.s__ZN11__sanitizer17IncreaseTotalMmapEm_p28, 16%nat);
    (Symbols.Asan.s__ZN11__sanitizer19internal_sigfillsetEPNS_20__sanitizer_sigset_tE_p8, 16%nat);
    (Symbols.Asan.s__ZN11__sanitizer10ErrorIsOOMEi_p8, 60%nat);
    (Symbols.Asan.s__ZN11__sanitizer10UnmapOrDieEPvmb_p2c, 16%nat);
    (Symbols.Asan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi, 20%nat);
    (Symbols.Asan.s__ZN11__sanitizer17GetNamedMappingFdEPKcmPi_p150, 12%nat);
    (Symbols.Asan.s___sanitizer_get_dtls_size_pc4, 40%nat);
    (Symbols.Asan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p104, 8%nat);
    (Symbols.Asan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p1c4, 24%nat);
    (Symbols.Asan.s__ZN11__sanitizer20DTLS_on_tls_get_addrEPvS0_mm_p344, 8%nat);
    (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry12FinishThreadEj_p454, 40%nat);
    (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry11StartThreadEjyNS_10ThreadTypeEPv_p12c, 48%nat);
    (Symbols.Asan.s__ZN11__sanitizer14ThreadRegistry11StartThreadEjyNS_10ThreadTypeEPv_p20c, 28%nat);
    (Symbols.Asan.s__ZN11__sanitizer18internal_sigactionEiPKvPv_pc, 44%nat);
    (Symbols.Asan.s__ZN11__sanitizer26GetThreadStackTopAndBottomEbPmS0__p108, 12%nat);
    (Symbols.Asan.s__ZN11__sanitizerL6GetTlsEPmS0__p31c, 20%nat);
    (Symbols.Asan.s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0__p3c, 20%nat);
    (Symbols.Asan.s__ZN11__sanitizer20GetThreadStackAndTlsEbPmS0_S0_S0__pac, 12%nat);
    (Symbols.Asan.s__ZN6__lsan22LeakSuppressionContext8SuppressEjmm_p1c4, 12%nat);
    (Symbols.Asan.s__ZN6__lsan14InitCommonLsanEv_p7c, 8%nat);
    (Symbols.Asan.s___libc_calloc_p12c, 4%nat);
    (Symbols.Asan.s_nontrivial_free_p3d4, 48%nat);
    (Symbols.Asan.s___malloc_alloc_meta_pec, 24%nat);
    (Symbols.Asan.s___malloc_alloc_meta_p2cc, 16%nat);
    (Symbols.Asan.s___libc_malloc_impl_p54, 8%nat);
    (Symbols.Asan.s___libc_malloc_impl_pd4, 8%nat);
    (Symbols.Asan.s___libc_malloc_impl_p1f4, 16%nat);
    (Symbols.Asan.s___libc_malloc_impl_p2b4, 8%nat);
    (Symbols.Asan.s___libc_malloc_impl_p2f4, 8%nat);
    (Symbols.Asan.s___libc_malloc_impl_p364, 28%nat);
    (Symbols.Asan.s_alloc_slot_p1d4, 12%nat);
    (Symbols.Asan.s_memcmp_p24, 8%nat);
    (Symbols.Asan.s_memcpy_p114, 8%nat);
    (Symbols.Asan.s_memcpy_p154, 12%nat);
    (Symbols.Asan.s_memcpy_p3b4, 8%nat);
    (Symbols.Asan.s_memset, 64%nat);
    (Symbols.Asan.s___tls_get_addr, 28%nat);
    (Symbols.Asan.s_pthread_getattr_np_p174, 8%nat)]%Z.
Definition startup_plan_ranges_C : list (Z * nat) := [(Symbols.Asan.s____interceptor_memcpy_pfc, 16%nat);
  (Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv_p2c, 8%nat);
  (Symbols.Asan.s__ZN6__asanL16AsanInitInternalEv_p20c, 20%nat);
  (Symbols.Asan.s___asan_init_p6c, 8%nat);
  (Symbols.Asan.s__ZN6__asanL16MergeThreadStatsEPN11__sanitizer17ThreadContextBaseEPv_p30, 32%nat);
  (Symbols.Asan.s__ZN11__sanitizer14SleepForMillisEj_pc, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer15WaitForDebuggerEjPKc_p48, 4%nat);
  (Symbols.Asan.s___sanitizer_internal_memmove_p54, 12%nat);
  (Symbols.Asan.s___sanitizer_internal_memset_p5c, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer16internal_strcspnEPKcS1__p4c, 8%nat);
  (Symbols.Asan.s__ZN11__sanitizer15internal_strchrEPKci_p28, 4%nat);
  (Symbols.Asan.s__ZN11__sanitizer15internal_strdupEPKc_p64, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer18SuppressionContextC1EPPKci, 16%nat);
  (Symbols.Asan.s__ZN11__sanitizer18SuppressionContextC1EPPKci_p50, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer18SuppressionContext13ParseFromFileEPKc_p1d4, 12%nat);
  (Symbols.Asan.s__ZN11__sanitizer18SuppressionContext13ParseFromFileEPKc_p234, 36%nat);
  (Symbols.Asan.s__ZN11__sanitizer18SuppressionContext5ParseEPKc_pa8, 24%nat);
  (Symbols.Asan.s__ZN11__sanitizer18SuppressionContext5ParseEPKc_p248, 20%nat);
  (Symbols.Asan.s__ZN6__lsanL32LockStuffAndStopTheWorldCallbackEP12dl_phdr_infomPv_p38, 28%nat);
  (Symbols.Asan.s__ZN7__ubsan22InitializeSuppressionsEv_p78, 28%nat);
  (Symbols.Asan.s__ZN7__ubsan12InitAsPluginEv_p8c, 12%nat);
  (Symbols.Asan.s_asan_module_ctor_pc, 4%nat);
  (Symbols.Asan.s___syscall_ret, 4%nat);
  (Symbols.Asan.s___syscall_ret_p30, 4%nat);
  (Symbols.Asan.s_nontrivial_free_p3d4, 20%nat);
  (Symbols.Asan.s___malloc_alloc_meta_p7c, 16%nat);
  (Symbols.Asan.s___malloc_alloc_meta_pec, 116%nat);
  (Symbols.Asan.s___libc_malloc_impl_p304, 52%nat);
  (Symbols.Asan.s_alloc_slot_p1d4, 72%nat);
  (Symbols.Asan.s_alloc_slot_p304, 88%nat);
  (Symbols.Asan.s_alloc_slot_p574, 44%nat);
  (Symbols.Asan.s_alloc_slot_p634, 96%nat);
  (Symbols.Asan.s_alloc_slot_p7c4, 8%nat);
  (Symbols.Asan.s_alloc_slot_p854, 68%nat);
  (Symbols.Asan.s_enframe_pd0, 32%nat);
  (Symbols.Asan.s___vsyslog_p310, 80%nat);
  (Symbols.Asan.s_memcmp_p24, 8%nat);
  (Symbols.Asan.s_memcpy_p114, 8%nat);
  (Symbols.Asan.s_memcpy_p154, 12%nat);
  (Symbols.Asan.s_memcpy_p3b4, 8%nat);
  (Symbols.Asan.s_strnlen_p38, 8%nat);
  (Symbols.Asan.s___lock_p1f4, 4%nat);
  (Symbols.Asan.s___lock_p284, 4%nat);
  (Symbols.Asan.s_pthread_atfork_p24, 32%nat);
  (Symbols.Asan.s___vm_wait, 8%nat);
  (Symbols.Asan.s___vm_wait_p30, 8%nat)]%Z.
