(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: alayout, abkind and ablock moved to lib/A/Prog/ATypes.v; uchain named from its one
   definition in lib/A/Prog/AGen.v; its Require lines and full module paths that named this library's files that are the
   ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 3
   section lemmas. Addresses of this build written as names of its symbol module, Symbols.AsanUbsan, with offsets; a
   duplicate definition deleted (one copy is kept in asan_agrees_alloc_forced_only/LibA/NodesA.v); 13 definitions and
   lemmas that only the ck/ copies used moved to ck/C8.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 11
   section lemmas; 3 definitions and lemmas that only the ck/ copies used moved to ck/C8.v. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: ADepotIface named from its one definition in lib/A/Prog/AGen.v; its Require lines
   and full module paths that named this library's files that are the ASan library's (asan_agrees_alloc_forced_only)
   word for word now name the ASan library's file of the same path; a Require sentence that named both kinds is split in
   two. Addresses of this build written as names of its symbol module, Symbols.AsanUbsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 30
   section lemmas. Addresses of this build written as names of its symbol module, Symbols.AsanUbsan, with offsets; 3
   duplicate definitions deleted (one copy of each is kept in asan_agrees_alloc_forced_only/Lib/Bytes.v and
   asan_agrees_alloc_forced_only/Lib/RunConst.v); 52 definitions and lemmas that only the ck/ copies used moved to
   ck/C8.v. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 7
   section lemmas. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two. Addresses of this build written as names of its symbol
   module, Symbols.AsanUbsan, with offsets; 2 duplicate definitions deleted (one copy of each is kept in
   asan_agrees_alloc_forced_only/Spec/AsanCtrl.v and asan_agrees_alloc_forced_only/Spec/AsanEmbed.v); a duplicate
   definition that no file uses deleted (one copy stays in asan_agrees_alloc_forced_only/AsanW/ARep.v). *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 11
   section lemmas. Addresses of this build written as names of its symbol module, Symbols.AsanUbsan, with offsets; 2
   duplicate definitions deleted (one copy of each is kept in asan_agrees_alloc_forced_only/Spec/AsanCtrl.v and
   asan_agrees_alloc_forced_only/Spec/AsanEmbed.v); 15 definitions and lemmas that only the ck/ copies used moved to
   ck/C8.v. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 16
   section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 5 Local redefinitions of tactics from Stdlib's Zify, PreOmega and Lia and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; its Require sentence loads
   asan_agrees_alloc_forced_only/AsanW/AModelFacts.v in place of a deleted copy of the same code (the sentence is split,
   its names in the same order); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 57 section lemmas.
   Addresses of this build written as names of its symbol module, Symbols.AsanUbsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; a duplicate definition deleted (one copy is kept in
   asan_agrees_alloc_forced_only/Spec/AsanCtrl.v); 19 definitions and lemmas that only the ck/ copies used moved to
   ck/C8.v; its Require of AQConst, which leaves, dropped. *)
(* Modified by Theorem Labs, 2026-12: 8 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; 5 comments are removed in the modules ADepot_iface (1), ADepot
   (1), ARep (1), AHeapP (1), ARepFrame (1); a new comment says what the modules hold; the proofs are the sources' own;
   the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ADepot_iface.v,
   sha256 effffccb313ead8d8b4897e4f465094aaa5a543a40b9adeff1616d0cb3d04b91;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ADepot.v,
   sha256 bf42f192f345d463ef2dcb68d0defd9259be5f7c732f52773961ba3fa929f334;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ALayout.v,
   sha256 0e4b298e248937a9acce4e2348fc8e75cee32f48650aeb6b41aaac8044d188d7;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARep.v,
   sha256 f3560977c246ccde67d980a809e77aa68f3c7945dbd4b0787cbfa9186bc6d353;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AHeapP.v,
   sha256 0e40776d48cf8b11dcc5d2c2bca11b2eb16ba6544722eb285607ba42542bcec7;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepKit.v,
   sha256 09ff1afe30c097f09900dc3e2d4d614217d99655c63fce2deabfd2f8998a172b;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepFrame.v,
   sha256 f538d28e87e0621d4bf985bcdf2f9460f7132092c1e3bb3401e5fd0bdffe54a5;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepQ.v,
   sha256 7a4643ea4f06907d3d655e3d5142f4b008132ce9e0d87640d1f87c3c236b2f29. *)
(* Modified by Theorem Labs, 2026-12: region moved to lib/A/Prog/ATypes.v; its Require lines and full module paths that
   named this library's files that are the ASan library's (asan_agrees_alloc_forced_only) word for word now name the
   ASan library's file of the same path; a Require sentence that named both kinds is split in two; lia's entry points
   first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines
   that clear unused section variables on 18 section lemmas. Addresses of this build written as names of its symbol
   module, Symbols.AsanUbsan, with offsets; 2 definitions and lemmas that only the ck/ copies used moved to ck/C8.v. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_printf_iface.v (lines 1-381), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; removed the Require of F_memcpy and F_memset, which it does not use;
   lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires). Addresses of
   this build written as names of its symbol module, Symbols.Ubsan, with offsets; a duplicate definition deleted (one
   copy is kept in asan_agrees_alloc_forced_only/Lib/Tac.v). *)
(* Modified by Theorem Labs, 2026-12: stdio_write_spec of F_stdio_write.v restated for any image and code address (1
   function stepped by the shared step from code hypotheses, __syscall_ret called through sysret_ok_spec of
   zshared/SysPShared.v in place of its steps and its items copy; 6 per-build addresses as section variables with range
   facts); file_cells, ssp_cells copied over the image variable, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_stdio_write.v (lines 18-468: its
   definitions, tactics and lemmas, stdio_write_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/StdioFiles.v (lines 23-28, 59-60:
   file_cells, ssp_cells), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that load the ASan
   image (AsanW/AImg, AsanW/F_syscalls, AsanW/StdioFiles, AsanW/Stdio_kit, AsanW/MonadF) dropped, so that this file
   loads no image; imported at their places: the modules AImg, F_syscalls, StdioFiles, MonadF of AsanW/KitCore; the
   module SymMonadF of zshared/KitCore (which hold the names this file used from them) and Prog/ATypes (which they
   exported); required there: Prog/AGen (which they loaded, for the same effects); lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that
   clear unused section variables on 16 section lemmas; Local aliases for the tactics sys_mem_unmaps and sys_mem_write,
   renamed in SysStepF. *)
(* Modified by Theorem Labs, 2026-12: 18 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ABase.v, SHA-256
   f3d6c5c80b0a751263cdc963f55a6e7bb8e63842e5a923d2514be6b929ba46b0 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AProto.v, SHA-256
   21aeac31ebd0f3e87972f8c789f1ee170274a81da81a5b358608945a330652cd and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/BothRuntimeState.v, SHA-256
   0d1bbb26559027329dd36199a5d11726c62665114cd6b6512ad0723165f4eb0e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AHeapP.v, SHA-256
   29fc8389802f88a3ec6b7184b3e6810edf6853fd120c915e1a18a84de411dc03 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/Stdio_kit.v, SHA-256
   9151a9674ed59722f32cdd3353f89e4261787dd0b28445d2eda0a7febfbffef6 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/F_printf_iface.v, SHA-256
   5c81c19740070f3e012903be9cdfae392c333bbf8ec60339642332576166f073 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/StwPShared.v, SHA-256
   832c9c9e692af203409a559485f8f901be917d73565194b96646ded89834da9f; 6 files joined in one, each a module with its old
   name; items without data of asan_ubsan_agrees_alloc_forced_only/BothW/ABase.v; items without data of
   asan_ubsan_agrees_alloc_forced_only/BothW/AProto.v; items without data of
   asan_ubsan_agrees_alloc_forced_only/BothW/BothRuntimeState.v; items without data of
   asan_ubsan_agrees_alloc_forced_only/BothW/Stdio_kit.v; items without data of
   asan_agrees_alloc_forced_only/OrigUbsan/F_printf_iface.v; items without data of zshared/StwPShared.v; a name that
   holds an address says this target's symbol and offset. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/BothRuntimeState_generalAnd5More.v, SHA-256
   27e5dfbab6209646057271e78ebca7e0ca5b1f509229d834636c33e80b06352f; one module of it, as a file of its own; items that
   other files hold now left out; loads and names of other files brought up to date; short names added; comments
   reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/BothRuntimeState_general.v, SHA-256
   437148d6e2b2c252ea064b75007d1bd2908a14ba8bf5f007cddcc4bae31f0775; with the module paths of this target. *)
(* 3 modules: definitions, lemmas and tactics that hold no data of the program, from BothRuntimeState (ALayout,
   ADepot, ARepQ). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning.

Module ALayout.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.
Import ZArithSel.
Ltac lia_of_ALayout := gdisp ltac:(LiaTuning.lia_tuned).
Import ATypes.
Definition al_res (L : alayout) : Z := 4096 * al_V L 221%nat.
Definition al_dtls (L : alayout) : Z := 4096 * al_V L 323%nat.
Definition adisj (a1 n1 a2 n2 : Z) : Prop := a1 + n1 <= a2 \/ a2 + n2 <= a1.
End ALayout.

Module ADepot.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Record dstate := mkD {
  dN : Z;
  dhd : Z -> Z;
  dhs : Z -> Z;
  dlk : Z -> Z;
  dsid : Z -> Z;
  dtf : Z
}.
End ADepot.

Module ARepQ.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Record qbatchc := mkQB {
  qb_slot : Z;
  qb_ks : list Z
}.
Record qconc := mkQConc {
  q_loc : list qbatchc;
  q_glob : list qbatchc;
  q_ia : bool;
  q_pend : list (Z * Z)
}.
End ARepQ.
