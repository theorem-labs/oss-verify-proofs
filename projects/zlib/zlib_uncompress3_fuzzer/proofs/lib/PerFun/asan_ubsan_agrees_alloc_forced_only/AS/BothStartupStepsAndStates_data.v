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
   SHA-256 76d5ea06c6bc24e1d0086b9e20b4988fcc6a75456a5bc0076977738fd1f18f07; one module of it, as a file of its own;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartupStepsAndStates_data.v,
   SHA-256 430de1e0dbca85a3631d7a8d05706588172931f63c203eec1a20acd5b5a3ef9e; with the module paths of this target. *)
(* 1 module: data of the program that stood in BothStartupStepsAndStates (BothStartupCert2). *)
From Stdlib Require ZArith.ZArith Lists.List Bool.Bool micromega.Lia NArith.NArith.
From Ltac2 Require Ltac2 Constr Std Control.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout LinuxProcessSem.Fs
  LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AxSymExec3And3More
  AsanPlanCore AsanPlan.

Module BothStartupCert2.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations AxSymExec3And3More.AxSymExec3.AX2 AsanPlan.AP.
Local Open Scope Z_scope.
Definition startup2_shape_r30 : shape := SCase (eaddz (esub (escale 16 (EVar 6)) (escale 4096 (EVar 344))) 3935) 4030 (SHole 1) (SHole 2).
End BothStartupCert2.
