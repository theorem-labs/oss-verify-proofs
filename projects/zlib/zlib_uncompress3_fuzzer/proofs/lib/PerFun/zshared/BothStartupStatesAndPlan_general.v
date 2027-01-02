(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; its Require sentence loads AS/AsanNodesMmLib.v of
   asan_agrees_alloc_forced_only in place of the file of the same path in this library, which is deleted; each ASan
   library file has the code of the deleted file of the same path, apart from comments, line breaks and its Require
   sentences naming the ASan library's files of this group; its Require sentence loads
   asan_agrees_alloc_forced_only/Common/PropExec.v in place of a deleted copy of the same code (the sentence is split,
   its names in the same order); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of a tactic from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; its Require sentence loads
   asan_agrees_alloc_forced_only/Common/PropExec.v in place of a deleted copy of the same code (the sentence is split,
   its names in the same order); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 6 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 1 Local redefinition of a tactic from Stdlib's Zify, so its
   proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; its Require sentence loads
   asan_agrees_alloc_forced_only/Common/PropExec.v in place of a deleted copy of the same code (the sentence is split,
   its names in the same order); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 7 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; its Require sentences load AS/AsanNodesMmA.v,
   AS/AsanNodesMmB.v and AS/AsanNodesWJoin.v of asan_agrees_alloc_forced_only in place of the files of the same paths in
   this library, which are deleted; each ASan library file has the code of the deleted file of the same path, apart from
   comments, line breaks and its Require sentences naming the ASan library's files of this group; its Require sentence
   loads asan_agrees_alloc_forced_only/Common/PropExec.v in place of a deleted copy of the same code (the sentence is
   split, its names in the same order); lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 2 section lemmas; 3
   duplicate definitions deleted (one copy of each moved to asan_agrees_alloc_forced_only/AS/AsanNodesMmA.v and
   asan_agrees_alloc_forced_only/AS/AsanNodesWJoin.v); the Require of AsanMaxVA removed, as another of its Requires
   already loads it (the Import of AsanMaxVA kept). *)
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
(* Modified by Theorem Labs, 2026-12: 5 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; comments that gave a merged file's path give its new place; lines that got too long are broken; 1
   comment is reworded in the module BothStartupCert; a new comment says what the modules hold; the proofs are the
   sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothPlanImages.v,
   sha256 53992e1681d5b784566f2d1cfbb3978ff714aea8f11b7f914e3e571eda1a4931;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/AsanNodesStartXBoth.v,
   sha256 00f2227fee8643ff8e18315a49630c1d81a9d344e053706ee72fb9390f9e3bc3;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/SumsBothClose.v,
   sha256 de2f57617f78b9c08b4b4440f3d11b631655149cc1da4fd47eb47dd3d91e9506;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartup.v,
   sha256 d024aa992e68c53cb3208621e88f214063f46ca3466503f0dd76fd822fa5c241;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartupCert.v,
   sha256 8b966f9e68e0a9036d92e8218568bfe79e092ca70d0a4c31516fcf28d2e3ada5. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartupStatesAndPlan.v, SHA-256
   e750026ec8db494165b78711feadcc522936ab4a528577395141e9bd6ce25c7a; items without data of
   asan_ubsan_agrees_alloc_forced_only/AS/BothStartupStatesAndPlan.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/BothStartupStatesAndPlan_general.v, SHA-256
   ff2f2a5a55716f1b1c83ec70e32f9e261f136214f20b6adeca14e2e95db4dd14; with the module paths of this target. *)
(* 2 modules: definitions, lemmas and tactics that hold no data of the program, from BothStartupStatesAndPlan
   (BothStartup, BothStartupCert). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Numbers.Cyclic.Int63.Uint63.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run LinuxProcessSem.StackLayout LinuxProcessSem.Fs LinuxProcessSem.Monad
  LinuxProcessSem.Specs Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem
  EquivalenceDefinition.Equivalence.
From Ltac2 Require Ltac2 Constr Std Control.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanPlan
  AsanStartupPlanAndTraceLemmas AsanPlanCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanStartupStepsAndPlan_general.

Module BothStartup.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.EquivalenceDefinition.Equivalence LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Monad
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  AsanStartupStepsAndPlan_general.AsanNodesMmA.
Unset Lia Cache.
Import Stdlib.Lists.List.ListNotations AsanStartupPlanAndTraceLemmas.AsanPlanSound.APS.
Local Open Scope Z_scope.
Lemma XE0_sound : forall SEGS VSEGS A nx0 LIMIT SINV argH FS0, emit_stmt SEGS VSEGS A nx0 LIMIT XE0 SINV argH FS0.
Proof. intros ? ? ? ? ? ? ? ?. intros id args cs fd ps cs' E R FULL model T _ H _. discriminate H. Qed.
Lemma XB0_sound : forall SEGS VSEGS A nx0 LIMIT SINV argH FS0, ext2_stmt SEGS VSEGS A nx0 LIMIT XB0 SINV argH FS0.
Proof. intros ? ? ? ? ? ? ? ?. intros id args cs csa csb E R FULL model TA TB _ H. discriminate H. Qed.
End BothStartup.

Module BothStartupCert.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations AsanPlan.AP.
Local Open Scope Z_scope.
Definition BFUEL : nat := 400000.
Definition KC0 : nat := 0.
Definition FUEL : nat := 3000.
Definition startup_shape : shape := SHole 10.
End BothStartupCert.
