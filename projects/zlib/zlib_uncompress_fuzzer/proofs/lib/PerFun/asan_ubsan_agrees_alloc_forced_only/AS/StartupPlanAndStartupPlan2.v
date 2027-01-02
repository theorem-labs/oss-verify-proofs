(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two. Addresses of this build written as names of its symbol
   module, Symbols.AsanUbsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; its Require sentence loads AS/AsanNodesWJoin.v of
   asan_agrees_alloc_forced_only in place of the file of the same path in this library, which is deleted; each ASan
   library file has the code of the deleted file of the same path, apart from comments, line breaks and its Require
   sentences naming the ASan library's files of this group; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); its Require sentence no longer loads the start-up states that no
   proof used; it now imports asan_agrees_alloc_forced_only/AS/AsanNodesMmA.v (for XB0 and XE0), which holds the kept
   copies. *)
(* Modified by Theorem Labs, 2026-12: 1 Local redefinition of a tactic from Stdlib's Zify, so its
   proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; its Require sentences load AS/AsanNodesMmA.v,
   AS/AsanNodesMmB.v and AS/AsanNodesWJoin.v of asan_agrees_alloc_forced_only in place of the files of the same paths in
   this library, which are deleted; each ASan library file has the code of the deleted file of the same path, apart from
   comments, line breaks and its Require sentences naming the ASan library's files of this group; its Require sentence
   loads asan_agrees_alloc_forced_only/Common/PropExec.v in place of a deleted copy of the same code (the sentence is
   split, its names in the same order); lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 13 section lemmas; its
   Require sentence no longer loads the start-up states that no proof used; a duplicate definition deleted (one copy is
   moved to asan_agrees_alloc_forced_only/AS/AsanNodesWJoin.v). *)
(* Modified by Theorem Labs, 2026-12: 3 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; comments that gave a merged file's path give its new place; lines that got too long are broken; 2
   comments are reworded in the modules BothStartupCert2 (1), BothStartupCertB (1); a new comment says what the modules
   hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartupCert2.v,
   sha256 78c220c0e8a224b4cd17c3e7e75e9d9f2821361616487912351595fac5452b35;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartupCertB.v,
   sha256 ebb573f0741da129809eedfb76cf9be60103c6592da00077e5f298b72cee39d6;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothBoot.v,
   sha256 99438980aadba019321a1e5c4ea508c4d8d27438b351e078153da6ab2672783f. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/StartupPlanBoth.v, SHA-256
   c5f6c94ecb344f753e01cb0e85484e7ca521d11b83303808110de8458bf47dc3 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/StartupPlanBoth.v, SHA-256
   c8635ae32f04e1d9c012a796632043a655d407fdc9eadb5026fbc3077f92d644 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartupStepsAndStates.v, SHA-256
   9908c4140cc0686d9d50895f1301fc3a883932ff44d261e2246dd1cc24e93e38 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/StartupHS2Both.v, SHA-256
   92cbca1f2c557b1470fc30042b1e31b5dd847e626e9427d05d845d688068ae36 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/StartupHS2Both.v, SHA-256
   6621be7ac3b9b8a58cc5889bb6d74fa5f5dae358b56b98de3a45a6e53e91d79a and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/StartupPlan2Both.v, SHA-256
   7a814fc55e283a70e8650583b20ab9bf537bdda54242bed071fb26c84d1d1dd6 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/StartupPlan2Both.v, SHA-256
   334d4141464b2cb86a469ff3ae6cffc1c3561ab520f22dbb464e8176f1ac1639; 4 files joined in one, each a module with its old
   name; the data, from this target's older library; the items that hold data of
   asan_ubsan_agrees_alloc_forced_only/AS/BothStartupStepsAndStates.v; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/StartupPlanBothAnd3More.v,
   SHA-256 76d5ea06c6bc24e1d0086b9e20b4988fcc6a75456a5bc0076977738fd1f18f07; 2 modules of that file joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/StartupPlanAndStartupPlan2.v,
   SHA-256 d947c803f0fc24e9832997f523b01fb805f1a010fbfe94a96a2f28960e26fc85; with the module paths, addresses and sizes
   of this target. *)
(* 2 modules, each named after the file that it was; other files name them StartupPlanAndStartupPlan2.<module>:
   StartupPlanBoth, StartupPlan2Both. *)
From Stdlib Require ZArith.ZArith Lists.List.
From LinuxProcessSemantics Require Riscv.Instr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AxSymExec3And3More
  AsanPlan.

Module StartupPlanBoth.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import AxSymExec3And3More.AxSymExec3.
Import AsanPlan.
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
  (PRun [0x8caf4]
  (PBump 437
  (PHavoc [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat
  (PFog 0 8192
  (PFog 1 8192
  (PShDisj (escale 4096 (EVar 396)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PShDisj (escale 4096 (EVar 396)) (ELit 4096) (ELit 65536) (ELit 6746112)
  (PShDisj (escale 4096 (EVar 395)) (ELit 8192) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PShDisj (escale 4096 (EVar 395)) (ELit 8192) (ELit 65536) (ELit 6746112)
  (PShDisj (escale 4096 (EVar 397)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PShDisj (escale 4096 (EVar 397)) (ELit 4096) (ELit 65536) (ELit 6746112)
  (PShDisj (escale 4096 (EVar 394)) (ELit 8192) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PShDisj (escale 4096 (EVar 394)) (ELit 8192) (ELit 65536) (ELit 6746112)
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
  (PFact (KRange (EVar 394) 1663 524277)
  (PFact (KRange (EVar 395) 1 34359736319)
  (PFact (KRange (EVar 396) 1 34359736319)
  (PFact (KRange (EVar 397) 1 34359736319)
  (PHavocBrk 0x67f000 0x80681000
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
  PRun [0x787c4]
  (PFresh 10 12 (Some (e_pd))
  (PRun []
  (PX XMemset []
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 377)) (ELit 11571200) (ELit 65536) (ELit 6746112)
  (PShDisj (escale 4096 (EVar 377)) (ELit 11571200) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun [0x5de24]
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
  PShDisj (escale 4096 (EVar 228)) (ELit 65536) (ELit 65536) (ELit 6746112)
  (PShDisj (escale 4096 (EVar 228)) (ELit 65536) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 245)) (ELit 4096) (ELit 65536) (ELit 6746112)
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
  (PShDisj (escale 4096 (EVar 310)) (ELit 4096) (ELit 65536) (ELit 6746112)
  (PShDisj (escale 4096 (EVar 310)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 311)) (ELit 4096) (ELit 65536) (ELit 6746112)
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
  PRun [0x71468]
  (PX XMaxVA []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (ELit 65536) (ELit 6746112)
  (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun [0x6594c]
  (PDropRange (ELit 0xd7438) (ELit 0x12b0)
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 208)) (ELit 137439023104) (ELit 65536) (ELit 6746112)
  (PShDisj (escale 4096 (EVar 208)) (ELit 137439023104) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun [0x78290]
  (PFresh 9 12 None
  (PRun []
  (PMmapIn
  (PSpin )
  (PRun []
  (PX XMemset []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 226)) (ELit 8388608) (ELit 65536) (ELit 6746112)
  (PShDisj (escale 4096 (EVar 226)) (ELit 8388608) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 227)) (ELit 4096) (ELit 65536) (ELit 6746112)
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
    (PRun [0x8caf4]
    (PBump 437
    (PHavoc [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%nat
    (PFog 0 8192
    (PFog 1 8192
    (PShDisj (escale 4096 (EVar 396)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
    (PShDisj (escale 4096 (EVar 396)) (ELit 4096) (ELit 65536) (ELit 6746112)
    (PShDisj (escale 4096 (EVar 395)) (ELit 8192) (eaddz e_pd (-8388608)) (e_stkwlen)
    (PShDisj (escale 4096 (EVar 395)) (ELit 8192) (ELit 65536) (ELit 6746112)
    (PShDisj (escale 4096 (EVar 397)) (ELit 4096) (eaddz e_pd (-8388608)) (e_stkwlen)
    (PShDisj (escale 4096 (EVar 397)) (ELit 4096) (ELit 65536) (ELit 6746112)
    (PShDisj (escale 4096 (EVar 394)) (ELit 8192) (eaddz e_pd (-8388608)) (e_stkwlen)
    (PShDisj (escale 4096 (EVar 394)) (ELit 8192) (ELit 65536) (ELit 6746112)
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
    (PFact (KRange (EVar 394) 1663 524277)
    (PFact (KRange (EVar 395) 1 34359736319)
    (PFact (KRange (EVar 396) 1 34359736319)
    (PFact (KRange (EVar 397) 1 34359736319)
    (PHavocBrk 0x67f000 0x80681000
    (PFact (KRange (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 344))) 3935) 0 4095)
    (PFact (KRange (EVar 344) 0 1)
    (PHandoff 0 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (PSpin )))))))))
  (PIntro 1663 524277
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
  (PRun [0xbd904]
  (PExt 1 [ELit 0x67cd38; ELit 8]
  (PRun [0x71468]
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
  (PRun [0x7024c]
  (PX XIStrncpy []
  (PRun [0x7024c]
  (PX XIStrncpy []
  (PRun [0x65884]
  (PDropRange (ELit 0x169600) (ELit 0xfff) (PDropRange (ELit 0x16a600) (ELit 0xfff)
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 78)) (ELit 65536) (ELit 65536) (ELit 6746112)
  (PShDisj (escale 4096 (EVar 78)) (ELit 65536) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun []
  (PX XIMemset []
  (PRun []
  (PX XIMemcpy []
  (PRun []
  (PX XIMemcpy []
  (PRun [0x4933c]
  (PRun [0x497c8]
  (PRun [0x6e0fc]
  (PRun [0x6e57c]
  (PRun [0x6e9f4]
  (PRun [0x49828]
  (PRun [0x6e0fc]
  (PRun [0x6e57c]
  (PRun [0x6e9f4]
  (PRun [0x49878]
  (PRun [0x6e0fc]
  (PRun [0x6e57c]
  (PRun [0x6e9f4]
  (PRun [0x49888]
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
  (PRun [0x65888]
  (PDropRange (escale 4096 (EVar 78)) (ELit 0x10000)
  (PHandoff 10 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_both_ranges_0 : list (Z * nat) := [(0x3bf04, 24%nat); (0x42d74, 16%nat); (0x42e24, 12%nat); (0x43324, 36%nat); (0x433f4, 12%nat); (0x48be4, 880%nat); (0x499e4, 16%nat); (0x49a64, 52%nat); (0x5cee4, 12%nat); (0x5d5d4, 20%nat); (0x5d6a4, 24%nat); (0x5dd84, 24%nat); (0x5deb4, 28%nat); (0x5e3b4, 8%nat); (0x5e594, 28%nat); (0x5e6d4, 16%nat); (0x5fa04, 12%nat); (0x64b84, 12%nat); (0x65324, 32%nat); (0x657e4, 72%nat); (0x65d04, 36%nat); (0x66324, 112%nat); (0x66814, 8%nat); (0x6a654, 76%nat); (0x6be54, 8%nat); (0x6c4f4, 32%nat); (0x6c7b4, 44%nat); (0x6cc04, 8%nat); (0x6cc54, 8%nat); (0x6d764, 92%nat); (0x6dc04, 1208%nat); (0x6f374, 32%nat); (0x6f414, 28%nat); (0x6f504, 48%nat); (0x6f5d4, 24%nat); (0x6f684, 24%nat); (0x6f774, 16%nat); (0x6f7d4, 68%nat); (0x6fa54, 48%nat); (0x6fd94, 16%nat); (0x6fe14, 32%nat); (0x6ff84, 24%nat); (0x701c4, 20%nat); (0x70244, 32%nat); (0x705f4, 16%nat); (0x708d4, 28%nat); (0x71424, 68%nat); (0x71544, 8%nat); (0x71cd4, 68%nat); (0x729c4, 24%nat); (0x72b14, 16%nat); (0x79584, 8%nat); (0x863e4, 268%nat); (0x89294, 12%nat); (0x8c324, 100%nat); (0x8cadc, 8%nat); (0xbcfd8, 32%nat); (0xbd088, 28%nat); (0xbd1e8, 92%nat); (0xbd418, 72%nat); (0xbd608, 96%nat); (0xbd7ac, 96%nat); (0xc9c8c, 8%nat)]%Z.
Definition startup_plan_both_ranges_A : list (Z * nat) := [(0x3c054, 20%nat); (0x3c204, 88%nat); (0x3e4d4, 16%nat); (0x3e524, 12%nat); (0x3e5f4, 12%nat); (0x3e704, 12%nat); (0x3e744, 36%nat); (0x3e864, 52%nat); (0x3e9a4, 16%nat); (0x3e9f4, 28%nat); (0x3eaa4, 24%nat); (0x3f6e4, 24%nat); (0x3f7d4, 16%nat); (0x4cb44, 16%nat); (0x4d824, 8%nat); (0x52144, 36%nat); (0x531c4, 44%nat); (0x53284, 40%nat); (0x540b4, 6628%nat); (0x5cd94, 92%nat); (0x5d5d4, 28%nat); (0x5d664, 20%nat); (0x5d774, 8%nat); (0x5d7b4, 16%nat); (0x5e374, 28%nat); (0x5e594, 28%nat); (0x5e6d4, 16%nat); (0x5ef84, 8%nat); (0x5fa04, 56%nat); (0x5fb84, 12%nat); (0x5fc54, 40%nat); (0x5fd94, 20%nat); (0x5ff24, 36%nat); (0x603b4, 80%nat); (0x60514, 24%nat); (0x60b14, 24%nat); (0x60b94, 12%nat); (0x60bd4, 12%nat); (0x65324, 32%nat); (0x65874, 96%nat); (0x65a94, 20%nat); (0x65d94, 24%nat); (0x65f74, 8%nat); (0x66504, 44%nat); (0x66794, 16%nat); (0x66814, 8%nat); (0x67464, 20%nat); (0x67cf4, 12%nat); (0x67e84, 56%nat); (0x67f74, 44%nat); (0x68294, 16%nat); (0x68734, 20%nat); (0x68794, 16%nat); (0x68b34, 20%nat); (0x68c74, 28%nat); (0x68d84, 28%nat); (0x69e84, 44%nat); (0x69f84, 84%nat); (0x6a664, 72%nat); (0x6a7b4, 28%nat); (0x6a834, 12%nat); (0x6c4f4, 32%nat); (0x6cc04, 8%nat); (0x6cc54, 8%nat); (0x6cf14, 48%nat); (0x6d0f4, 20%nat); (0x6d754, 12%nat); (0x6fd94, 16%nat); (0x70344, 44%nat); (0x705f4, 20%nat); (0x71424, 68%nat); (0x71544, 8%nat); (0x71854, 32%nat); (0x71a84, 8%nat); (0x71cd4, 68%nat); (0x71e64, 32%nat); (0x72324, 72%nat); (0x729c4, 24%nat); (0x72b14, 16%nat); (0x73184, 8%nat); (0x758d4, 16%nat); (0x75924, 16%nat); (0x759a4, 80%nat); (0x75b74, 40%nat); (0x75c94, 24%nat); (0x75f44, 92%nat); (0x76114, 8%nat); (0x76154, 68%nat); (0x76274, 64%nat); (0x76404, 16%nat); (0x77054, 52%nat); (0x77904, 28%nat); (0x77b14, 8%nat); (0x78224, 40%nat); (0x78724, 44%nat); (0x78a14, 36%nat); (0x78c84, 8%nat); (0x78cb4, 12%nat); (0x78cf4, 40%nat); (0x78e04, 36%nat); (0x792b4, 8%nat); (0x79584, 120%nat); (0x79ad4, 12%nat); (0x79b24, 12%nat); (0x79bc4, 8%nat); (0x79d54, 44%nat); (0x79e54, 12%nat); (0x7a464, 16%nat); (0x7a4b4, 28%nat); (0x7a6b4, 8%nat); (0x7beb4, 24%nat); (0xbcfd8, 32%nat); (0xbd088, 28%nat); (0xbd1e8, 8%nat); (0xbdb0c, 28%nat); (0xbdb8c, 24%nat); (0xbdfbc, 84%nat); (0xbe11c, 24%nat); (0xc7a5c, 72%nat); (0xc7f2c, 12%nat); (0xc812c, 8%nat); (0xc81bc, 8%nat); (0xc824c, 16%nat); (0xc930c, 12%nat); (0xc96ac, 60%nat); (0xc9a2c, 32%nat); (0xc9acc, 20%nat); (0xc9bcc, 24%nat); (0xc9c4c, 20%nat)]%Z.
Definition startup_plan_both_ranges_B : list (Z * nat) := [(0x47fa4, 52%nat); (0x48764, 20%nat); (0x4d824, 8%nat); (0x52144, 36%nat); (0x5cef4, 8%nat); (0x5dd84, 84%nat); (0x5fa24, 48%nat); (0x5fb84, 12%nat); (0x5fc54, 44%nat); (0x5fd94, 20%nat); (0x60b94, 12%nat); (0x60c94, 16%nat); (0x60d14, 20%nat); (0x659e4, 12%nat); (0x65a94, 20%nat); (0x66004, 12%nat); (0x662d4, 12%nat); (0x68294, 56%nat); (0x68424, 16%nat); (0x68504, 16%nat); (0x68554, 28%nat); (0x68674, 36%nat); (0x687b4, 16%nat); (0x68804, 40%nat); (0x68944, 24%nat); (0x68a44, 36%nat); (0x68b74, 24%nat); (0x68be4, 20%nat); (0x68cc4, 32%nat); (0x69e74, 8%nat); (0x6c4f4, 32%nat); (0x705f4, 20%nat); (0x71ce4, 64%nat); (0x71e94, 20%nat); (0x729c4, 24%nat); (0x72b14, 16%nat); (0x759a4, 44%nat); (0x75ab4, 12%nat); (0x75b74, 28%nat); (0x75cf4, 12%nat); (0x76d24, 44%nat); (0x76e54, 52%nat); (0x76f34, 32%nat); (0x78724, 48%nat); (0x78834, 16%nat); (0x78d34, 24%nat); (0x78e44, 24%nat); (0x78eb4, 16%nat); (0x86ac4, 16%nat); (0x86b44, 12%nat); (0xbe85c, 8%nat); (0xbef0c, 56%nat); (0xbeffc, 32%nat); (0xbf1ec, 16%nat); (0xbf24c, 12%nat); (0xbf2cc, 12%nat); (0xbf3dc, 24%nat); (0xbf49c, 16%nat); (0xbf4ec, 12%nat); (0xbf55c, 32%nat); (0xbf73c, 12%nat); (0xc765c, 8%nat); (0xc776c, 12%nat); (0xc77bc, 16%nat); (0xc7a1c, 12%nat); (0xc7a5c, 72%nat); (0xc824c, 36%nat); (0xc930c, 12%nat)]%Z.
Definition startup_plan_both_ranges_C : list (Z * nat) := [(0x5de84, 20%nat); (0x65814, 12%nat); (0x659f4, 24%nat); (0x65d74, 12%nat); (0x67744, 36%nat); (0x6cc04, 8%nat); (0x6cc54, 8%nat); (0x6fe14, 16%nat); (0x6fe74, 8%nat); (0x6fec4, 20%nat); (0x6ff64, 16%nat); (0x74d84, 36%nat); (0x74fb4, 16%nat); (0x75014, 40%nat); (0x750c4, 28%nat); (0x75264, 24%nat); (0x8c1f4, 64%nat); (0x8c304, 16%nat); (0x8caec, 8%nat); (0xbdf7c, 20%nat); (0xbef0c, 24%nat); (0xbef8c, 24%nat); (0xbeffc, 124%nat); (0xbf4fc, 56%nat); (0xbf73c, 164%nat); (0xbfadc, 156%nat); (0xbfdbc, 108%nat); (0xc238c, 84%nat); (0xc765c, 8%nat); (0xc776c, 12%nat); (0xc77bc, 16%nat); (0xc7a1c, 12%nat); (0xc7f2c, 12%nat); (0xc812c, 8%nat); (0xc81bc, 8%nat); (0xc82bc, 36%nat); (0xca2bc, 28%nat)]%Z.
End StartupPlanBoth.

Module StartupPlan2Both.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.Riscv.Instr.
Import AxSymExec3And3More.AxSymExec3.
Import AsanPlan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition startup2_plan_both_r0_1 : plan :=
  PRun [0x4a454]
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
  (PRun [0x8c4a8]
  (PHavoc [5; 6; 7; 14; 15; 16; 17; 28; 29; 30; 31]%nat
  (PHandoff 1 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup2_plan_both_r1_2 : plan :=
  PRun [0x4a454]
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
  (PRun [0x8c4a8]
  (PHavoc [5; 6; 7; 14; 15; 16; 17; 28; 29; 30; 31]%nat
  (PHandoff 2 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup2_plan_both : plan :=
  PBump 453
  (PSplit (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 344))) 3935) 4030
  (startup2_plan_both_r0_1)
  (startup2_plan_both_r1_2)).

Definition startup2_plan_both_ranges : list (Z * nat) := [(0x3bf54, 36%nat); (0x4a314, 48%nat); (0x4a3e4, 64%nat); (0x4a544, 56%nat); (0x4a694, 72%nat); (0x4a884, 8%nat); (0x4a9a4, 16%nat); (0x4ab64, 32%nat); (0x4acc4, 36%nat); (0x4ae04, 84%nat); (0x4b704, 24%nat); (0x4be54, 44%nat); (0x4bf54, 60%nat); (0x4c064, 48%nat); (0x4c334, 20%nat); (0x4d6a4, 60%nat); (0x5fa14, 36%nat); (0x5fc54, 12%nat); (0x5fcb4, 16%nat); (0x5fd94, 20%nat); (0x60b94, 12%nat); (0x64b84, 12%nat); (0x65d94, 8%nat); (0x66824, 52%nat); (0x66944, 20%nat); (0x68294, 16%nat); (0x68454, 12%nat); (0x68494, 16%nat); (0x684f4, 12%nat); (0x6a654, 28%nat); (0x6a724, 16%nat); (0x6c4f4, 20%nat); (0x6fd94, 16%nat); (0x705f4, 16%nat); (0x71ce4, 64%nat); (0x71e64, 12%nat); (0x71eb4, 12%nat); (0x72214, 64%nat); (0x729c4, 24%nat); (0x72b14, 16%nat); (0x78674, 16%nat); (0x786d4, 8%nat); (0x7c364, 68%nat); (0x7c484, 36%nat); (0x7c594, 8%nat); (0x7ce64, 48%nat); (0x7e674, 24%nat); (0x7e954, 88%nat); (0x7eaf4, 72%nat); (0x7f0f4, 92%nat); (0x7f2e4, 32%nat); (0x7f384, 40%nat); (0x7f944, 24%nat); (0x7f9b4, 8%nat); (0x7fa24, 20%nat); (0x8c494, 8%nat); (0x8caec, 16%nat); (0xbd458, 16%nat); (0xbd518, 12%nat); (0xc7a5c, 72%nat); (0xc930c, 12%nat)]%Z.
End StartupPlan2Both.
