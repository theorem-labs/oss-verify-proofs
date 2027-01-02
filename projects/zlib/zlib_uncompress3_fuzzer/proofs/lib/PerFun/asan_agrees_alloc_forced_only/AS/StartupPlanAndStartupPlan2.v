(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: addresses of this build written as names of its symbol module, Symbols.Asan, with
   offsets. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/StartupPlanAsan.v, SHA-256
   1b22507419b58ef78284a8a90245e4afc520edc003af580f3e67f3cc35f5442c and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/StartupPlanAsan.v, SHA-256
   3e58a968b56d5fc5d79eb94144a7157e09a63b814f8cce5806ba32237e7d33be and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/StartupHS2Asan.v, SHA-256
   88bb61abec5e6d1164f21e20d7b88cd2b18d1385e913d77887d4744c3de0ad3d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/StartupHS2Asan.v, SHA-256
   51477d12c613be47175df7c3463addfb2be0b19175c52041d084f3e571a5c39d and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/StartupPlan2Asan.v, SHA-256
   2530bcf8584844951ffbf29d8652a6d1219aadd51cd565c2a21b097433697da4 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/StartupPlan2Asan.v, SHA-256
   b29db7dd26523ccc0924adc41ef64078772450249aac7d69b3c5ba678b367514; 3 files joined in one, each a module with its old
   name; the data, from this target's older library. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/StartupPlanAsanAnd2More.v, SHA-256
   f38afaf4e90f7e99fa4706ce2d65e961c3e4e004a501ffa1c46202746fef9510; 2 modules of that file joined in this one; lemmas,
   definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/StartupPlanAndStartupPlan2.v,
   SHA-256 471554517e84122d5be6bc79106b296b692c6294a984c36c230f61930a83c399; with the module paths, addresses and sizes
   of this target. *)
(* 2 modules, each named after the file that it was; other files name them StartupPlanAndStartupPlan2.<module>:
   StartupPlanAsan, StartupPlan2Asan. *)
From Stdlib Require ZArith.ZArith Lists.List.
From LinuxProcessSemantics Require Riscv.Instr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AxSymExec3And3More
  AsanPlan.

Module StartupPlanAsan.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import AxSymExec3And3More.AxSymExec3.
Import AsanPlan.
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
  (PRun [0x8cde4]
  (PBump 437
  (PHavoc [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat
  (PFog 0 8192
  (PFog 1 8192
  (PShDisj (escale 4096 (EVar 396)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PShDisj (escale 4096 (EVar 396)) (ELit 4096) (ELit 65536) (ELit 6742016)
  (PShDisj (escale 4096 (EVar 395)) (ELit 8192) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PShDisj (escale 4096 (EVar 395)) (ELit 8192) (ELit 65536) (ELit 6742016)
  (PShDisj (escale 4096 (EVar 397)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PShDisj (escale 4096 (EVar 397)) (ELit 4096) (ELit 65536) (ELit 6742016)
  (PShDisj (escale 4096 (EVar 394)) (ELit 8192) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PShDisj (escale 4096 (EVar 394)) (ELit 8192) (ELit 65536) (ELit 6742016)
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
  (PFact (KRange (EVar 394) 1662 524277)
  (PFact (KRange (EVar 395) 1 34359736319)
  (PFact (KRange (EVar 396) 1 34359736319)
  (PFact (KRange (EVar 397) 1 34359736319)
  (PHavocBrk 0x67e000 0x8067f000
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
  PRun [0x78990]
  (PFresh 10 12 (Some (e_pd))
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 377)) (ELit 11571200) (ELit 65536) (ELit 6742016)
  (PShDisj (escale 4096 (EVar 377)) (ELit 11571200) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun [0x5dff0]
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
  PShDisj (escale 4096 (EVar 228)) (ELit 65536) (ELit 65536) (ELit 6742016)
  (PShDisj (escale 4096 (EVar 228)) (ELit 65536) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 245)) (ELit 4096) (ELit 65536) (ELit 6742016)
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
  (PShDisj (escale 4096 (EVar 310)) (ELit 4096) (ELit 65536) (ELit 6742016)
  (PShDisj (escale 4096 (EVar 310)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 311)) (ELit 4096) (ELit 65536) (ELit 6742016)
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
  PRun [0x71634]
  (PX XMaxVA []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (ELit 65536) (ELit 6742016)
  (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun [0x65b18]
  (PDropRange (ELit 0xd6278) (ELit 0x12b0)
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 208)) (ELit 137439023104) (ELit 65536) (ELit 6742016)
  (PShDisj (escale 4096 (EVar 208)) (ELit 137439023104) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun [0x7845c]
  (PFresh 9 12 None
  (PRun []
  (PMmapIn
  (PSpin )
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 226)) (ELit 8388608) (ELit 65536) (ELit 6742016)
  (PShDisj (escale 4096 (EVar 226)) (ELit 8388608) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 227)) (ELit 4096) (ELit 65536) (ELit 6742016)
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
    (PRun [0x8cde4]
    (PBump 437
    (PHavoc [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat
    (PFog 0 8192
    (PFog 1 8192
    (PShDisj (escale 4096 (EVar 396)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
    (PShDisj (escale 4096 (EVar 396)) (ELit 4096) (ELit 65536) (ELit 6742016)
    (PShDisj (escale 4096 (EVar 395)) (ELit 8192) (eaddz e_pd (-8388608)) (e_stkwlen)
    (PShDisj (escale 4096 (EVar 395)) (ELit 8192) (ELit 65536) (ELit 6742016)
    (PShDisj (escale 4096 (EVar 397)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
    (PShDisj (escale 4096 (EVar 397)) (ELit 4096) (ELit 65536) (ELit 6742016)
    (PShDisj (escale 4096 (EVar 394)) (ELit 8192) (eaddz e_pd (-8388608)) (e_stkwlen)
    (PShDisj (escale 4096 (EVar 394)) (ELit 8192) (ELit 65536) (ELit 6742016)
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
    (PFact (KRange (EVar 394) 1662 524277)
    (PFact (KRange (EVar 395) 1 34359736319)
    (PFact (KRange (EVar 396) 1 34359736319)
    (PFact (KRange (EVar 397) 1 34359736319)
    (PHavocBrk 0x67e000 0x8067f000
    (PFact (KRange (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 344))) 3935) 0 4095)
    (PFact (KRange (EVar 344) 0 1)
    (PHandoff 0 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (PSpin )))))))))
  (PIntro 1662 524277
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
  (PRun [0xbc764]
  (PExt 1 [ELit 0x67bb78; ELit 8]
  (PRun [0x71634]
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
  (PRun [0x70418]
  (PX XIStrncpy []
  (PRun [0x70418]
  (PX XIStrncpy []
  (PRun [0x65a50]
  (PDropRange (ELit 0x168440) (ELit 0xfff) (PDropRange (ELit 0x169440) (ELit 0xfff)
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 78)) (ELit 65536) (ELit 65536) (ELit 6742016)
  (PShDisj (escale 4096 (EVar 78)) (ELit 65536) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun []
  (PX XIMemset []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun [0x49508]
  (PRun [0x49994]
  (PRun [0x6e2c8]
  (PRun [0x6e748]
  (PRun [0x6ebc0]
  (PRun [0x499f4]
  (PRun [0x6e2c8]
  (PRun [0x6e748]
  (PRun [0x6ebc0]
  (PRun [0x49a44]
  (PRun [0x6e2c8]
  (PRun [0x6e748]
  (PRun [0x6ebc0]
  (PRun [0x49a54]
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
  (PRun [0x65a54]
  (PDropRange (escale 4096 (EVar 78)) (ELit 0x10000)
  (PHandoff 10 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_ranges_0 : list (Z * nat) := [(0x3bf40, 24%nat); (0x42db0, 16%nat); (0x42e60, 12%nat); (0x43360, 36%nat); (0x43430, 12%nat); (0x48db0, 880%nat); (0x49bb0, 16%nat); (0x49c30, 52%nat); (0x5d0b0, 12%nat); (0x5d7a0, 20%nat); (0x5d870, 24%nat); (0x5df50, 24%nat); (0x5e080, 28%nat); (0x5e580, 8%nat); (0x5e760, 28%nat); (0x5e8a0, 16%nat); (0x5fbd0, 12%nat); (0x64d50, 12%nat); (0x654f0, 32%nat); (0x659b0, 72%nat); (0x65ed0, 36%nat); (0x664f0, 112%nat); (0x669e0, 8%nat); (0x6a820, 76%nat); (0x6c020, 8%nat); (0x6c6c0, 32%nat); (0x6c980, 44%nat); (0x6cdd0, 8%nat); (0x6ce20, 8%nat); (0x6d930, 92%nat); (0x6ddd0, 1208%nat); (0x6f540, 32%nat); (0x6f5e0, 28%nat); (0x6f6d0, 48%nat); (0x6f7a0, 24%nat); (0x6f850, 24%nat); (0x6f940, 16%nat); (0x6f9a0, 68%nat); (0x6fc20, 48%nat); (0x6ff60, 16%nat); (0x6ffe0, 32%nat); (0x70150, 24%nat); (0x70390, 20%nat); (0x70410, 32%nat); (0x707c0, 16%nat); (0x70aa0, 28%nat); (0x715f0, 68%nat); (0x71710, 8%nat); (0x71ea0, 68%nat); (0x72b90, 24%nat); (0x72ce0, 16%nat); (0x79750, 8%nat); (0x865b0, 268%nat); (0x89460, 12%nat); (0x8c4f0, 100%nat); (0x8cdcc, 8%nat); (0xbbe3c, 28%nat); (0xbbedc, 28%nat); (0xbc03c, 96%nat); (0xbc27c, 68%nat); (0xbc45c, 96%nat); (0xbc60c, 93%nat); (0xc8ae0, 8%nat)]%Z.
Definition startup_plan_ranges_A : list (Z * nat) := [(0x3c090, 20%nat); (0x3c240, 88%nat); (0x3e510, 16%nat); (0x3e560, 12%nat); (0x3e630, 12%nat); (0x3e740, 12%nat); (0x3e780, 36%nat); (0x3e8a0, 52%nat); (0x3e9e0, 16%nat); (0x3ea30, 28%nat); (0x3eae0, 24%nat); (0x3f720, 24%nat); (0x3f810, 16%nat); (0x4cd10, 16%nat); (0x4d9f0, 8%nat); (0x52310, 36%nat); (0x53390, 44%nat); (0x53450, 40%nat); (0x54280, 6628%nat); (0x5cf60, 92%nat); (0x5d7a0, 28%nat); (0x5d830, 20%nat); (0x5d940, 8%nat); (0x5d980, 16%nat); (0x5e540, 28%nat); (0x5e760, 28%nat); (0x5e8a0, 16%nat); (0x5f150, 8%nat); (0x5fbd0, 56%nat); (0x5fd50, 12%nat); (0x5fe20, 40%nat); (0x5ff60, 20%nat); (0x600f0, 36%nat); (0x60580, 80%nat); (0x606e0, 24%nat); (0x60ce0, 24%nat); (0x60d60, 12%nat); (0x60da0, 12%nat); (0x654f0, 32%nat); (0x65a40, 96%nat); (0x65c60, 20%nat); (0x65f60, 24%nat); (0x66140, 8%nat); (0x666d0, 44%nat); (0x66960, 16%nat); (0x669e0, 8%nat); (0x67630, 20%nat); (0x67ec0, 12%nat); (0x68050, 56%nat); (0x68140, 44%nat); (0x68460, 16%nat); (0x68900, 20%nat); (0x68960, 16%nat); (0x68d00, 20%nat); (0x68e40, 28%nat); (0x68f50, 28%nat); (0x6a050, 44%nat); (0x6a150, 84%nat); (0x6a830, 72%nat); (0x6a980, 28%nat); (0x6aa00, 12%nat); (0x6c6c0, 32%nat); (0x6cdd0, 8%nat); (0x6ce20, 8%nat); (0x6d0e0, 48%nat); (0x6d2c0, 20%nat); (0x6d920, 12%nat); (0x6ff60, 16%nat); (0x70510, 44%nat); (0x707c0, 20%nat); (0x715f0, 68%nat); (0x71710, 8%nat); (0x71a20, 32%nat); (0x71c50, 8%nat); (0x71ea0, 68%nat); (0x72030, 32%nat); (0x724f0, 72%nat); (0x72b90, 24%nat); (0x72ce0, 16%nat); (0x73350, 8%nat); (0x75aa0, 16%nat); (0x75af0, 16%nat); (0x75b70, 80%nat); (0x75d40, 40%nat); (0x75e60, 24%nat); (0x76110, 92%nat); (0x762e0, 8%nat); (0x76320, 68%nat); (0x76440, 64%nat); (0x765d0, 16%nat); (0x77220, 52%nat); (0x77ad0, 28%nat); (0x77ce0, 8%nat); (0x783f0, 40%nat); (0x788f0, 44%nat); (0x78be0, 36%nat); (0x78e50, 8%nat); (0x78e80, 12%nat); (0x78ec0, 40%nat); (0x78fd0, 36%nat); (0x79480, 8%nat); (0x79750, 120%nat); (0x79ca0, 12%nat); (0x79cf0, 12%nat); (0x79d90, 8%nat); (0x79f20, 44%nat); (0x7a020, 12%nat); (0x7a630, 16%nat); (0x7a680, 28%nat); (0x7a880, 8%nat); (0x7c080, 24%nat); (0xbbe3c, 28%nat); (0xbbedc, 28%nat); (0xbc03c, 12%nat); (0xbc960, 56%nat); (0xbce10, 84%nat); (0xbcf70, 24%nat); (0xc68c0, 68%nat); (0xc6d80, 12%nat); (0xc6f80, 8%nat); (0xc7010, 8%nat); (0xc70b0, 16%nat); (0xc8160, 12%nat); (0xc8500, 60%nat); (0xc8880, 32%nat); (0xc8920, 20%nat); (0xc8a20, 24%nat); (0xc8aa0, 20%nat)]%Z.
Definition startup_plan_ranges_B : list (Z * nat) := [(0x47fe0, 52%nat); (0x487a0, 20%nat); (0x4d9f0, 8%nat); (0x52310, 36%nat); (0x5d0c0, 8%nat); (0x5df50, 84%nat); (0x5fbf0, 48%nat); (0x5fd50, 12%nat); (0x5fe20, 44%nat); (0x5ff60, 20%nat); (0x60d60, 12%nat); (0x60e60, 16%nat); (0x60ee0, 20%nat); (0x65bb0, 12%nat); (0x65c60, 20%nat); (0x661d0, 12%nat); (0x664a0, 12%nat); (0x68460, 56%nat); (0x685f0, 16%nat); (0x686d0, 16%nat); (0x68720, 28%nat); (0x68840, 36%nat); (0x68980, 16%nat); (0x689d0, 40%nat); (0x68b10, 24%nat); (0x68c10, 36%nat); (0x68d40, 24%nat); (0x68db0, 20%nat); (0x68e90, 32%nat); (0x6a040, 8%nat); (0x6c6c0, 32%nat); (0x707c0, 20%nat); (0x71eb0, 64%nat); (0x72060, 20%nat); (0x72b90, 24%nat); (0x72ce0, 16%nat); (0x75b70, 44%nat); (0x75c80, 12%nat); (0x75d40, 28%nat); (0x75ec0, 12%nat); (0x76ef0, 44%nat); (0x77020, 52%nat); (0x77100, 32%nat); (0x788f0, 48%nat); (0x78a00, 16%nat); (0x78f00, 24%nat); (0x79010, 24%nat); (0x79080, 16%nat); (0x86c90, 16%nat); (0x86d10, 12%nat); (0xbd6b0, 8%nat); (0xbdd70, 52%nat); (0xbde50, 32%nat); (0xbe040, 20%nat); (0xbe0a0, 12%nat); (0xbe120, 12%nat); (0xbe230, 24%nat); (0xbe300, 12%nat); (0xbe340, 12%nat); (0xbe3b0, 32%nat); (0xbe590, 12%nat); (0xc64b0, 12%nat); (0xc65d0, 12%nat); (0xc6610, 16%nat); (0xc6870, 12%nat); (0xc68c0, 68%nat); (0xc70b0, 32%nat); (0xc8160, 12%nat)]%Z.
Definition startup_plan_ranges_C : list (Z * nat) := [(0x5e050, 20%nat); (0x659e0, 12%nat); (0x65bc0, 24%nat); (0x65f40, 12%nat); (0x67910, 36%nat); (0x6cdd0, 8%nat); (0x6ce20, 8%nat); (0x6ffe0, 16%nat); (0x70040, 8%nat); (0x70090, 20%nat); (0x70130, 16%nat); (0x74f50, 36%nat); (0x75180, 16%nat); (0x751e0, 40%nat); (0x75290, 28%nat); (0x75430, 24%nat); (0x8c3c0, 64%nat); (0x8c4d0, 16%nat); (0x8cddc, 8%nat); (0xbcdd0, 12%nat); (0xbce10, 8%nat); (0xbdd70, 24%nat); (0xbdde0, 24%nat); (0xbde50, 124%nat); (0xbe350, 56%nat); (0xbe590, 164%nat); (0xbe930, 156%nat); (0xbec10, 108%nat); (0xc11e0, 84%nat); (0xc64b0, 12%nat); (0xc65d0, 12%nat); (0xc6610, 16%nat); (0xc6870, 12%nat); (0xc6d80, 12%nat); (0xc6f80, 8%nat); (0xc7010, 8%nat); (0xc7110, 36%nat); (0xc9120, 24%nat)]%Z.
End StartupPlanAsan.

Module StartupPlan2Asan.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.Riscv.Instr.
Import AxSymExec3And3More.AxSymExec3.
Import AsanPlan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition startup2_plan_r0_1 : plan :=
  PRun [0x4a620]
  (PJoin e_sp0 (-2280) 8
  (PRun []
  (PMmap
  (PSpin )
  (PRun []
  (PMmap
  (PSpin )
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PMmap
  (PSpin )
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun [0x8c674]
  (PHavoc [5; 6; 7; 14; 15; 16; 17; 28; 29; 30; 31]%nat
  (PHandoff 1 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup2_plan_r1_2 : plan :=
  PRun [0x4a620]
  (PJoin e_sp0 (-2280) 8
  (PRun []
  (PMmap
  (PSpin )
  (PRun []
  (PMmap
  (PSpin )
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PMmap
  (PSpin )
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun [0x8c674]
  (PHavoc [5; 6; 7; 14; 15; 16; 17; 28; 29; 30; 31]%nat
  (PHandoff 2 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup2_plan : plan :=
  PBump 453
  (PSplit (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 344))) 3935) 4030
  (startup2_plan_r0_1)
  (startup2_plan_r1_2)).

Definition startup2_plan_ranges : list (Z * nat) := [(0x3bf90, 36%nat); (0x4a4e0, 48%nat); (0x4a5b0, 64%nat); (0x4a710, 56%nat); (0x4a860, 72%nat); (0x4aa50, 8%nat); (0x4ab70, 16%nat); (0x4ad30, 32%nat); (0x4ae90, 36%nat); (0x4afd0, 84%nat); (0x4b8d0, 24%nat); (0x4c020, 44%nat); (0x4c120, 60%nat); (0x4c230, 48%nat); (0x4c500, 20%nat); (0x4d870, 60%nat); (0x5fbe0, 36%nat); (0x5fe20, 12%nat); (0x5fe80, 16%nat); (0x5ff60, 20%nat); (0x60d60, 12%nat); (0x64d50, 12%nat); (0x65f60, 8%nat); (0x669f0, 52%nat); (0x66b10, 20%nat); (0x68460, 16%nat); (0x68620, 12%nat); (0x68660, 16%nat); (0x686c0, 12%nat); (0x6a820, 28%nat); (0x6a8f0, 16%nat); (0x6c6c0, 20%nat); (0x6ff60, 16%nat); (0x707c0, 16%nat); (0x71eb0, 64%nat); (0x72030, 12%nat); (0x72080, 12%nat); (0x723e0, 64%nat); (0x72b90, 24%nat); (0x72ce0, 16%nat); (0x78840, 16%nat); (0x788a0, 8%nat); (0x7c530, 68%nat); (0x7c650, 36%nat); (0x7c760, 8%nat); (0x7d030, 48%nat); (0x7e840, 24%nat); (0x7eb20, 88%nat); (0x7ecc0, 72%nat); (0x7f2c0, 92%nat); (0x7f4b0, 32%nat); (0x7f550, 40%nat); (0x7fb10, 24%nat); (0x7fb80, 8%nat); (0x7fbf0, 20%nat); (0x8c660, 8%nat); (0x8cddc, 16%nat); (0xbc2bc, 16%nat); (0xbc36c, 12%nat); (0xc68c0, 68%nat); (0xc8160, 12%nat)]%Z.
End StartupPlan2Asan.
