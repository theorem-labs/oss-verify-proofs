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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AxSymExec3And3More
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
  (PRun [0x8cacc]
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
  PRun [0x7879c]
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
  (PRun [0x5ddfc]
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
  PRun [0x71440]
  (PX XMaxVA []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (ELit 65536) (ELit 6742016)
  (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun [0x65924]
  (PDropRange (ELit 0xd5f38) (ELit 0x12b0)
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 208)) (ELit 137439023104) (ELit 65536) (ELit 6742016)
  (PShDisj (escale 4096 (EVar 208)) (ELit 137439023104) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun [0x78268]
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
    (PRun [0x8cacc]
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
  (PRun [0xbc404]
  (PExt 1 [ELit 0x67b838; ELit 8]
  (PRun [0x71440]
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
  (PRun [0x70224]
  (PX XIStrncpy []
  (PRun [0x70224]
  (PX XIStrncpy []
  (PRun [0x6585c]
  (PDropRange (ELit 0x168100) (ELit 0xfff) (PDropRange (ELit 0x169100) (ELit 0xfff)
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
  (PRun [0x49314]
  (PRun [0x497a0]
  (PRun [0x6e0d4]
  (PRun [0x6e554]
  (PRun [0x6e9cc]
  (PRun [0x49800]
  (PRun [0x6e0d4]
  (PRun [0x6e554]
  (PRun [0x6e9cc]
  (PRun [0x49850]
  (PRun [0x6e0d4]
  (PRun [0x6e554]
  (PRun [0x6e9cc]
  (PRun [0x49860]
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
  (PRun [0x65860]
  (PDropRange (escale 4096 (EVar 78)) (ELit 0x10000)
  (PHandoff 10 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_ranges_0 : list (Z * nat) := [(0x3bedc, 24%nat); (0x42d4c, 16%nat); (0x42dfc, 12%nat); (0x432fc, 36%nat); (0x433cc, 12%nat); (0x48bbc, 880%nat); (0x499bc, 16%nat); (0x49a3c, 52%nat); (0x5cebc, 12%nat); (0x5d5ac, 20%nat); (0x5d67c, 24%nat); (0x5dd5c, 24%nat); (0x5de8c, 28%nat); (0x5e38c, 8%nat); (0x5e56c, 28%nat); (0x5e6ac, 16%nat); (0x5f9dc, 12%nat); (0x64b5c, 12%nat); (0x652fc, 32%nat); (0x657bc, 72%nat); (0x65cdc, 36%nat); (0x662fc, 112%nat); (0x667ec, 8%nat); (0x6a62c, 76%nat); (0x6be2c, 8%nat); (0x6c4cc, 32%nat); (0x6c78c, 44%nat); (0x6cbdc, 8%nat); (0x6cc2c, 8%nat); (0x6d73c, 92%nat); (0x6dbdc, 1208%nat); (0x6f34c, 32%nat); (0x6f3ec, 28%nat); (0x6f4dc, 48%nat); (0x6f5ac, 24%nat); (0x6f65c, 24%nat); (0x6f74c, 16%nat); (0x6f7ac, 68%nat); (0x6fa2c, 48%nat); (0x6fd6c, 16%nat); (0x6fdec, 32%nat); (0x6ff5c, 24%nat); (0x7019c, 20%nat); (0x7021c, 32%nat); (0x705cc, 16%nat); (0x708ac, 28%nat); (0x713fc, 68%nat); (0x7151c, 8%nat); (0x71cac, 68%nat); (0x7299c, 24%nat); (0x72aec, 16%nat); (0x7955c, 8%nat); (0x863bc, 268%nat); (0x8926c, 12%nat); (0x8c2fc, 100%nat); (0x8cab4, 8%nat); (0xbbadc, 28%nat); (0xbbb7c, 28%nat); (0xbbcdc, 96%nat); (0xbbf1c, 68%nat); (0xbc0fc, 96%nat); (0xbc2ac, 93%nat); (0xc8780, 8%nat)]%Z.
Definition startup_plan_ranges_A : list (Z * nat) := [(0x3c02c, 20%nat); (0x3c1dc, 88%nat); (0x3e4ac, 16%nat); (0x3e4fc, 12%nat); (0x3e5cc, 12%nat); (0x3e6dc, 12%nat); (0x3e71c, 36%nat); (0x3e83c, 52%nat); (0x3e97c, 16%nat); (0x3e9cc, 28%nat); (0x3ea7c, 24%nat); (0x3f6bc, 24%nat); (0x3f7ac, 16%nat); (0x4cb1c, 16%nat); (0x4d7fc, 8%nat); (0x5211c, 36%nat); (0x5319c, 44%nat); (0x5325c, 40%nat); (0x5408c, 6628%nat); (0x5cd6c, 92%nat); (0x5d5ac, 28%nat); (0x5d63c, 20%nat); (0x5d74c, 8%nat); (0x5d78c, 16%nat); (0x5e34c, 28%nat); (0x5e56c, 28%nat); (0x5e6ac, 16%nat); (0x5ef5c, 8%nat); (0x5f9dc, 56%nat); (0x5fb5c, 12%nat); (0x5fc2c, 40%nat); (0x5fd6c, 20%nat); (0x5fefc, 36%nat); (0x6038c, 80%nat); (0x604ec, 24%nat); (0x60aec, 24%nat); (0x60b6c, 12%nat); (0x60bac, 12%nat); (0x652fc, 32%nat); (0x6584c, 96%nat); (0x65a6c, 20%nat); (0x65d6c, 24%nat); (0x65f4c, 8%nat); (0x664dc, 44%nat); (0x6676c, 16%nat); (0x667ec, 8%nat); (0x6743c, 20%nat); (0x67ccc, 12%nat); (0x67e5c, 56%nat); (0x67f4c, 44%nat); (0x6826c, 16%nat); (0x6870c, 20%nat); (0x6876c, 16%nat); (0x68b0c, 20%nat); (0x68c4c, 28%nat); (0x68d5c, 28%nat); (0x69e5c, 44%nat); (0x69f5c, 84%nat); (0x6a63c, 72%nat); (0x6a78c, 28%nat); (0x6a80c, 12%nat); (0x6c4cc, 32%nat); (0x6cbdc, 8%nat); (0x6cc2c, 8%nat); (0x6ceec, 48%nat); (0x6d0cc, 20%nat); (0x6d72c, 12%nat); (0x6fd6c, 16%nat); (0x7031c, 44%nat); (0x705cc, 20%nat); (0x713fc, 68%nat); (0x7151c, 8%nat); (0x7182c, 32%nat); (0x71a5c, 8%nat); (0x71cac, 68%nat); (0x71e3c, 32%nat); (0x722fc, 72%nat); (0x7299c, 24%nat); (0x72aec, 16%nat); (0x7315c, 8%nat); (0x758ac, 16%nat); (0x758fc, 16%nat); (0x7597c, 80%nat); (0x75b4c, 40%nat); (0x75c6c, 24%nat); (0x75f1c, 92%nat); (0x760ec, 8%nat); (0x7612c, 68%nat); (0x7624c, 64%nat); (0x763dc, 16%nat); (0x7702c, 52%nat); (0x778dc, 28%nat); (0x77aec, 8%nat); (0x781fc, 40%nat); (0x786fc, 44%nat); (0x789ec, 36%nat); (0x78c5c, 8%nat); (0x78c8c, 12%nat); (0x78ccc, 40%nat); (0x78ddc, 36%nat); (0x7928c, 8%nat); (0x7955c, 120%nat); (0x79aac, 12%nat); (0x79afc, 12%nat); (0x79b9c, 8%nat); (0x79d2c, 44%nat); (0x79e2c, 12%nat); (0x7a43c, 16%nat); (0x7a48c, 28%nat); (0x7a68c, 8%nat); (0x7be8c, 24%nat); (0xbbadc, 28%nat); (0xbbb7c, 28%nat); (0xbbcdc, 12%nat); (0xbc600, 56%nat); (0xbcab0, 84%nat); (0xbcc10, 24%nat); (0xc6560, 68%nat); (0xc6a20, 12%nat); (0xc6c20, 8%nat); (0xc6cb0, 8%nat); (0xc6d50, 16%nat); (0xc7e00, 12%nat); (0xc81a0, 60%nat); (0xc8520, 32%nat); (0xc85c0, 20%nat); (0xc86c0, 24%nat); (0xc8740, 20%nat)]%Z.
Definition startup_plan_ranges_B : list (Z * nat) := [(0x47f7c, 52%nat); (0x4873c, 20%nat); (0x4d7fc, 8%nat); (0x5211c, 36%nat); (0x5cecc, 8%nat); (0x5dd5c, 84%nat); (0x5f9fc, 48%nat); (0x5fb5c, 12%nat); (0x5fc2c, 44%nat); (0x5fd6c, 20%nat); (0x60b6c, 12%nat); (0x60c6c, 16%nat); (0x60cec, 20%nat); (0x659bc, 12%nat); (0x65a6c, 20%nat); (0x65fdc, 12%nat); (0x662ac, 12%nat); (0x6826c, 56%nat); (0x683fc, 16%nat); (0x684dc, 16%nat); (0x6852c, 28%nat); (0x6864c, 36%nat); (0x6878c, 16%nat); (0x687dc, 40%nat); (0x6891c, 24%nat); (0x68a1c, 36%nat); (0x68b4c, 24%nat); (0x68bbc, 20%nat); (0x68c9c, 32%nat); (0x69e4c, 8%nat); (0x6c4cc, 32%nat); (0x705cc, 20%nat); (0x71cbc, 64%nat); (0x71e6c, 20%nat); (0x7299c, 24%nat); (0x72aec, 16%nat); (0x7597c, 44%nat); (0x75a8c, 12%nat); (0x75b4c, 28%nat); (0x75ccc, 12%nat); (0x76cfc, 44%nat); (0x76e2c, 52%nat); (0x76f0c, 32%nat); (0x786fc, 48%nat); (0x7880c, 16%nat); (0x78d0c, 24%nat); (0x78e1c, 24%nat); (0x78e8c, 16%nat); (0x86a9c, 16%nat); (0x86b1c, 12%nat); (0xbd350, 8%nat); (0xbda10, 52%nat); (0xbdaf0, 32%nat); (0xbdce0, 20%nat); (0xbdd40, 12%nat); (0xbddc0, 12%nat); (0xbded0, 24%nat); (0xbdfa0, 12%nat); (0xbdfe0, 12%nat); (0xbe050, 32%nat); (0xbe230, 12%nat); (0xc6150, 12%nat); (0xc6270, 12%nat); (0xc62b0, 16%nat); (0xc6510, 12%nat); (0xc6560, 68%nat); (0xc6d50, 32%nat); (0xc7e00, 12%nat)]%Z.
Definition startup_plan_ranges_C : list (Z * nat) := [(0x5de5c, 20%nat); (0x657ec, 12%nat); (0x659cc, 24%nat); (0x65d4c, 12%nat); (0x6771c, 36%nat); (0x6cbdc, 8%nat); (0x6cc2c, 8%nat); (0x6fdec, 16%nat); (0x6fe4c, 8%nat); (0x6fe9c, 20%nat); (0x6ff3c, 16%nat); (0x74d5c, 36%nat); (0x74f8c, 16%nat); (0x74fec, 40%nat); (0x7509c, 28%nat); (0x7523c, 24%nat); (0x8c1cc, 64%nat); (0x8c2dc, 16%nat); (0x8cac4, 8%nat); (0xbca70, 12%nat); (0xbcab0, 8%nat); (0xbda10, 24%nat); (0xbda80, 24%nat); (0xbdaf0, 124%nat); (0xbdff0, 56%nat); (0xbe230, 164%nat); (0xbe5d0, 156%nat); (0xbe8b0, 108%nat); (0xc0e80, 84%nat); (0xc6150, 12%nat); (0xc6270, 12%nat); (0xc62b0, 16%nat); (0xc6510, 12%nat); (0xc6a20, 12%nat); (0xc6c20, 8%nat); (0xc6cb0, 8%nat); (0xc6db0, 36%nat); (0xc8dc0, 24%nat)]%Z.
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
  PRun [0x4a42c]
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
  (PRun [0x8c480]
  (PHavoc [5; 6; 7; 14; 15; 16; 17; 28; 29; 30; 31]%nat
  (PHandoff 1 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup2_plan_r1_2 : plan :=
  PRun [0x4a42c]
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
  (PRun [0x8c480]
  (PHavoc [5; 6; 7; 14; 15; 16; 17; 28; 29; 30; 31]%nat
  (PHandoff 2 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup2_plan : plan :=
  PBump 453
  (PSplit (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 344))) 3935) 4030
  (startup2_plan_r0_1)
  (startup2_plan_r1_2)).

Definition startup2_plan_ranges : list (Z * nat) := [(0x3bf2c, 36%nat); (0x4a2ec, 48%nat); (0x4a3bc, 64%nat); (0x4a51c, 56%nat); (0x4a66c, 72%nat); (0x4a85c, 8%nat); (0x4a97c, 16%nat); (0x4ab3c, 32%nat); (0x4ac9c, 36%nat); (0x4addc, 84%nat); (0x4b6dc, 24%nat); (0x4be2c, 44%nat); (0x4bf2c, 60%nat); (0x4c03c, 48%nat); (0x4c30c, 20%nat); (0x4d67c, 60%nat); (0x5f9ec, 36%nat); (0x5fc2c, 12%nat); (0x5fc8c, 16%nat); (0x5fd6c, 20%nat); (0x60b6c, 12%nat); (0x64b5c, 12%nat); (0x65d6c, 8%nat); (0x667fc, 52%nat); (0x6691c, 20%nat); (0x6826c, 16%nat); (0x6842c, 12%nat); (0x6846c, 16%nat); (0x684cc, 12%nat); (0x6a62c, 28%nat); (0x6a6fc, 16%nat); (0x6c4cc, 20%nat); (0x6fd6c, 16%nat); (0x705cc, 16%nat); (0x71cbc, 64%nat); (0x71e3c, 12%nat); (0x71e8c, 12%nat); (0x721ec, 64%nat); (0x7299c, 24%nat); (0x72aec, 16%nat); (0x7864c, 16%nat); (0x786ac, 8%nat); (0x7c33c, 68%nat); (0x7c45c, 36%nat); (0x7c56c, 8%nat); (0x7ce3c, 48%nat); (0x7e64c, 24%nat); (0x7e92c, 88%nat); (0x7eacc, 72%nat); (0x7f0cc, 92%nat); (0x7f2bc, 32%nat); (0x7f35c, 40%nat); (0x7f91c, 24%nat); (0x7f98c, 8%nat); (0x7f9fc, 20%nat); (0x8c46c, 8%nat); (0x8cac4, 16%nat); (0xbbf5c, 16%nat); (0xbc00c, 12%nat); (0xc6560, 68%nat); (0xc7e00, 12%nat)]%Z.
End StartupPlan2Asan.
