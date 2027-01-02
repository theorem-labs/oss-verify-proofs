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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AxSymExec3And3More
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
  (PRun [0x8ce2c]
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
  PRun [0x789b8]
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
  (PRun [0x5e018]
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
  PRun [0x7165c]
  (PX XMaxVA []
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (ELit 65536) (ELit 6746112)
  (PShDisj (escale 4096 (EVar 207)) (ELit 3727360) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun [0x65b40]
  (PDropRange (ELit 0xd77b8) (ELit 0x12b0)
  (PRun []
  (PMmap
  (PSpin )
  (PShDisj (escale 4096 (EVar 208)) (ELit 137439023104) (ELit 65536) (ELit 6746112)
  (PShDisj (escale 4096 (EVar 208)) (ELit 137439023104) (eaddz e_pd (-8388608)) (e_stkwlen)
  (PRun [0x78484]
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
    (PRun [0x8ce2c]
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
  (PRun [0xbdc90]
  (PExt 1 [ELit 0x67d0b8; ELit 8]
  (PRun [0x7165c]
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
  (PRun [0x70440]
  (PX XIStrncpy []
  (PRun [0x70440]
  (PX XIStrncpy []
  (PRun [0x65a78]
  (PDropRange (ELit 0x169980) (ELit 0xfff) (PDropRange (ELit 0x16a980) (ELit 0xfff)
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
  (PRun [0x49530]
  (PRun [0x499bc]
  (PRun [0x6e2f0]
  (PRun [0x6e770]
  (PRun [0x6ebe8]
  (PRun [0x49a1c]
  (PRun [0x6e2f0]
  (PRun [0x6e770]
  (PRun [0x6ebe8]
  (PRun [0x49a6c]
  (PRun [0x6e2f0]
  (PRun [0x6e770]
  (PRun [0x6ebe8]
  (PRun [0x49a7c]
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
  (PRun [0x65a7c]
  (PDropRange (escale 4096 (EVar 78)) (ELit 0x10000)
  (PHandoff 10 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup_plan_both_ranges_0 : list (Z * nat) := [(0x3bf68, 24%nat); (0x42dd8, 16%nat); (0x42e88, 12%nat); (0x43388, 36%nat); (0x43458, 12%nat); (0x48dd8, 880%nat); (0x49bd8, 16%nat); (0x49c58, 52%nat); (0x5d0d8, 12%nat); (0x5d7c8, 20%nat); (0x5d898, 24%nat); (0x5df78, 24%nat); (0x5e0a8, 28%nat); (0x5e5a8, 8%nat); (0x5e788, 28%nat); (0x5e8c8, 16%nat); (0x5fbf8, 12%nat); (0x64d78, 12%nat); (0x65518, 32%nat); (0x659d8, 72%nat); (0x65ef8, 36%nat); (0x66518, 112%nat); (0x66a08, 8%nat); (0x6a848, 76%nat); (0x6c048, 8%nat); (0x6c6e8, 32%nat); (0x6c9a8, 44%nat); (0x6cdf8, 8%nat); (0x6ce48, 8%nat); (0x6d958, 92%nat); (0x6ddf8, 1208%nat); (0x6f568, 32%nat); (0x6f608, 28%nat); (0x6f6f8, 48%nat); (0x6f7c8, 24%nat); (0x6f878, 24%nat); (0x6f968, 16%nat); (0x6f9c8, 68%nat); (0x6fc48, 48%nat); (0x6ff88, 16%nat); (0x70008, 32%nat); (0x70178, 24%nat); (0x703b8, 20%nat); (0x70438, 32%nat); (0x707e8, 16%nat); (0x70ac8, 28%nat); (0x71618, 68%nat); (0x71738, 8%nat); (0x71ec8, 68%nat); (0x72bb8, 24%nat); (0x72d08, 16%nat); (0x79778, 8%nat); (0x865d8, 268%nat); (0x89488, 12%nat); (0x8c518, 100%nat); (0x8ce14, 8%nat); (0xbd364, 32%nat); (0xbd414, 28%nat); (0xbd574, 92%nat); (0xbd7a4, 72%nat); (0xbd994, 96%nat); (0xbdb38, 96%nat); (0xca018, 8%nat)]%Z.
Definition startup_plan_both_ranges_A : list (Z * nat) := [(0x3c0b8, 20%nat); (0x3c268, 88%nat); (0x3e538, 16%nat); (0x3e588, 12%nat); (0x3e658, 12%nat); (0x3e768, 12%nat); (0x3e7a8, 36%nat); (0x3e8c8, 52%nat); (0x3ea08, 16%nat); (0x3ea58, 28%nat); (0x3eb08, 24%nat); (0x3f748, 24%nat); (0x3f838, 16%nat); (0x4cd38, 16%nat); (0x4da18, 8%nat); (0x52338, 36%nat); (0x533b8, 44%nat); (0x53478, 40%nat); (0x542a8, 6628%nat); (0x5cf88, 92%nat); (0x5d7c8, 28%nat); (0x5d858, 20%nat); (0x5d968, 8%nat); (0x5d9a8, 16%nat); (0x5e568, 28%nat); (0x5e788, 28%nat); (0x5e8c8, 16%nat); (0x5f178, 8%nat); (0x5fbf8, 56%nat); (0x5fd78, 12%nat); (0x5fe48, 40%nat); (0x5ff88, 20%nat); (0x60118, 36%nat); (0x605a8, 80%nat); (0x60708, 24%nat); (0x60d08, 24%nat); (0x60d88, 12%nat); (0x60dc8, 12%nat); (0x65518, 32%nat); (0x65a68, 96%nat); (0x65c88, 20%nat); (0x65f88, 24%nat); (0x66168, 8%nat); (0x666f8, 44%nat); (0x66988, 16%nat); (0x66a08, 8%nat); (0x67658, 20%nat); (0x67ee8, 12%nat); (0x68078, 56%nat); (0x68168, 44%nat); (0x68488, 16%nat); (0x68928, 20%nat); (0x68988, 16%nat); (0x68d28, 20%nat); (0x68e68, 28%nat); (0x68f78, 28%nat); (0x6a078, 44%nat); (0x6a178, 84%nat); (0x6a858, 72%nat); (0x6a9a8, 28%nat); (0x6aa28, 12%nat); (0x6c6e8, 32%nat); (0x6cdf8, 8%nat); (0x6ce48, 8%nat); (0x6d108, 48%nat); (0x6d2e8, 20%nat); (0x6d948, 12%nat); (0x6ff88, 16%nat); (0x70538, 44%nat); (0x707e8, 20%nat); (0x71618, 68%nat); (0x71738, 8%nat); (0x71a48, 32%nat); (0x71c78, 8%nat); (0x71ec8, 68%nat); (0x72058, 32%nat); (0x72518, 72%nat); (0x72bb8, 24%nat); (0x72d08, 16%nat); (0x73378, 8%nat); (0x75ac8, 16%nat); (0x75b18, 16%nat); (0x75b98, 80%nat); (0x75d68, 40%nat); (0x75e88, 24%nat); (0x76138, 92%nat); (0x76308, 8%nat); (0x76348, 68%nat); (0x76468, 64%nat); (0x765f8, 16%nat); (0x77248, 52%nat); (0x77af8, 28%nat); (0x77d08, 8%nat); (0x78418, 40%nat); (0x78918, 44%nat); (0x78c08, 36%nat); (0x78e78, 8%nat); (0x78ea8, 12%nat); (0x78ee8, 40%nat); (0x78ff8, 36%nat); (0x794a8, 8%nat); (0x79778, 120%nat); (0x79cc8, 12%nat); (0x79d18, 12%nat); (0x79db8, 8%nat); (0x79f48, 44%nat); (0x7a048, 12%nat); (0x7a658, 16%nat); (0x7a6a8, 28%nat); (0x7a8a8, 8%nat); (0x7c0a8, 24%nat); (0xbd364, 32%nat); (0xbd414, 28%nat); (0xbd574, 8%nat); (0xbde98, 28%nat); (0xbdf18, 24%nat); (0xbe348, 84%nat); (0xbe4a8, 24%nat); (0xc7de8, 72%nat); (0xc82b8, 12%nat); (0xc84b8, 8%nat); (0xc8548, 8%nat); (0xc85d8, 16%nat); (0xc9698, 12%nat); (0xc9a38, 60%nat); (0xc9db8, 32%nat); (0xc9e58, 20%nat); (0xc9f58, 24%nat); (0xc9fd8, 20%nat)]%Z.
Definition startup_plan_both_ranges_B : list (Z * nat) := [(0x48008, 52%nat); (0x487c8, 20%nat); (0x4da18, 8%nat); (0x52338, 36%nat); (0x5d0e8, 8%nat); (0x5df78, 84%nat); (0x5fc18, 48%nat); (0x5fd78, 12%nat); (0x5fe48, 44%nat); (0x5ff88, 20%nat); (0x60d88, 12%nat); (0x60e88, 16%nat); (0x60f08, 20%nat); (0x65bd8, 12%nat); (0x65c88, 20%nat); (0x661f8, 12%nat); (0x664c8, 12%nat); (0x68488, 56%nat); (0x68618, 16%nat); (0x686f8, 16%nat); (0x68748, 28%nat); (0x68868, 36%nat); (0x689a8, 16%nat); (0x689f8, 40%nat); (0x68b38, 24%nat); (0x68c38, 36%nat); (0x68d68, 24%nat); (0x68dd8, 20%nat); (0x68eb8, 32%nat); (0x6a068, 8%nat); (0x6c6e8, 32%nat); (0x707e8, 20%nat); (0x71ed8, 64%nat); (0x72088, 20%nat); (0x72bb8, 24%nat); (0x72d08, 16%nat); (0x75b98, 44%nat); (0x75ca8, 12%nat); (0x75d68, 28%nat); (0x75ee8, 12%nat); (0x76f18, 44%nat); (0x77048, 52%nat); (0x77128, 32%nat); (0x78918, 48%nat); (0x78a28, 16%nat); (0x78f28, 24%nat); (0x79038, 24%nat); (0x790a8, 16%nat); (0x86cb8, 16%nat); (0x86d38, 12%nat); (0xbebe8, 8%nat); (0xbf298, 56%nat); (0xbf388, 32%nat); (0xbf578, 16%nat); (0xbf5d8, 12%nat); (0xbf658, 12%nat); (0xbf768, 24%nat); (0xbf828, 16%nat); (0xbf878, 12%nat); (0xbf8e8, 32%nat); (0xbfac8, 12%nat); (0xc79e8, 8%nat); (0xc7af8, 12%nat); (0xc7b48, 16%nat); (0xc7da8, 12%nat); (0xc7de8, 72%nat); (0xc85d8, 36%nat); (0xc9698, 12%nat)]%Z.
Definition startup_plan_both_ranges_C : list (Z * nat) := [(0x5e078, 20%nat); (0x65a08, 12%nat); (0x65be8, 24%nat); (0x65f68, 12%nat); (0x67938, 36%nat); (0x6cdf8, 8%nat); (0x6ce48, 8%nat); (0x70008, 16%nat); (0x70068, 8%nat); (0x700b8, 20%nat); (0x70158, 16%nat); (0x74f78, 36%nat); (0x751a8, 16%nat); (0x75208, 40%nat); (0x752b8, 28%nat); (0x75458, 24%nat); (0x8c3e8, 64%nat); (0x8c4f8, 16%nat); (0x8ce24, 8%nat); (0xbe308, 20%nat); (0xbf298, 24%nat); (0xbf318, 24%nat); (0xbf388, 124%nat); (0xbf888, 56%nat); (0xbfac8, 164%nat); (0xbfe68, 156%nat); (0xc0148, 108%nat); (0xc2718, 84%nat); (0xc79e8, 8%nat); (0xc7af8, 12%nat); (0xc7b48, 16%nat); (0xc7da8, 12%nat); (0xc82b8, 12%nat); (0xc84b8, 8%nat); (0xc8548, 8%nat); (0xc8648, 36%nat); (0xca648, 28%nat)]%Z.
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
  PRun [0x4a648]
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
  (PRun [0x8c69c]
  (PHavoc [5; 6; 7; 14; 15; 16; 17; 28; 29; 30; 31]%nat
  (PHandoff 1 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup2_plan_both_r1_2 : plan :=
  PRun [0x4a648]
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
  (PRun [0x8c69c]
  (PHavoc [5; 6; 7; 14; 15; 16; 17; 28; 29; 30; 31]%nat
  (PHandoff 2 )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).

Definition startup2_plan_both : plan :=
  PBump 453
  (PSplit (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 344))) 3935) 4030
  (startup2_plan_both_r0_1)
  (startup2_plan_both_r1_2)).

Definition startup2_plan_both_ranges : list (Z * nat) := [(0x3bfb8, 36%nat); (0x4a508, 48%nat); (0x4a5d8, 64%nat); (0x4a738, 56%nat); (0x4a888, 72%nat); (0x4aa78, 8%nat); (0x4ab98, 16%nat); (0x4ad58, 32%nat); (0x4aeb8, 36%nat); (0x4aff8, 84%nat); (0x4b8f8, 24%nat); (0x4c048, 44%nat); (0x4c148, 60%nat); (0x4c258, 48%nat); (0x4c528, 20%nat); (0x4d898, 60%nat); (0x5fc08, 36%nat); (0x5fe48, 12%nat); (0x5fea8, 16%nat); (0x5ff88, 20%nat); (0x60d88, 12%nat); (0x64d78, 12%nat); (0x65f88, 8%nat); (0x66a18, 52%nat); (0x66b38, 20%nat); (0x68488, 16%nat); (0x68648, 12%nat); (0x68688, 16%nat); (0x686e8, 12%nat); (0x6a848, 28%nat); (0x6a918, 16%nat); (0x6c6e8, 20%nat); (0x6ff88, 16%nat); (0x707e8, 16%nat); (0x71ed8, 64%nat); (0x72058, 12%nat); (0x720a8, 12%nat); (0x72408, 64%nat); (0x72bb8, 24%nat); (0x72d08, 16%nat); (0x78868, 16%nat); (0x788c8, 8%nat); (0x7c558, 68%nat); (0x7c678, 36%nat); (0x7c788, 8%nat); (0x7d058, 48%nat); (0x7e868, 24%nat); (0x7eb48, 88%nat); (0x7ece8, 72%nat); (0x7f2e8, 92%nat); (0x7f4d8, 32%nat); (0x7f578, 40%nat); (0x7fb38, 24%nat); (0x7fba8, 8%nat); (0x7fc18, 20%nat); (0x8c688, 8%nat); (0x8ce24, 16%nat); (0xbd7e4, 16%nat); (0xbd8a4, 12%nat); (0xc7de8, 72%nat); (0xc9698, 12%nat)]%Z.
End StartupPlan2Both.
