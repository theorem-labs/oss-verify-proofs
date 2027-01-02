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
   27e5dfbab6209646057271e78ebca7e0ca5b1f509229d834636c33e80b06352f; 4 modules of that file joined in this one; loads
   and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/BothRuntimeState_general2And3More.v, SHA-256
   6f4667fb5aa053fece979a579f3d3a2604dd628a7523e26204ed7992bf37e028; with the module paths of this target. *)
(* 4 modules, each named after the file that it was; other files name them
   BothRuntimeState_general2And3More.<module>: ABase_general, AProto_general, BothRuntimeState_general2,
   Stdio_kit_general. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  RegsEquivAnd2More LiaTuning RunConst StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl
  AsanEmbed
  AsanCtrl_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.

Module ABase_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from BothW.ABase (ABase). *)

Module ABase.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
  MemAnd3More.Mem AsanCtrl AsanEmbed ATypes.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import KitCore_general.ABase.
Definition AMALLOC_STACK : Z := 4096.
Definition AFREE_STACK : Z := 4096.
Definition sclr (a n : Z) : Prop := a + n <= KLS \/ 0x10007fff8000 <= a.
Definition al_sp0 (L : alayout) : Z := 32768 * al_V L 0%nat + 16 * al_V L 6%nat.
Definition al_t (L : alayout) : Z := 4096 * al_V L 240%nat.
Definition al_ctx (L : alayout) : Z := 4096 * al_V L 241%nat.
Definition al_space_beg (L : alayout) : Z := 4096 * (al_V L 221%nat - al_V L 222%nat) + 0x10000.
Definition al_ptr_array (L : alayout) : Z := 4096 * al_V L 239%nat.
Definition al_nodes (L : alayout) : Z := 4096 * al_V L 485%nat.
Definition al_store (L : alayout) : Z := 4096 * al_V L 486%nat.
Definition al_fake (L : alayout) : Z := 4096 * al_V L 406%nat.
Definition AUMAX : Z := 4096.
Definition in_block (LB : list ablock) (a : Z) : Prop :=
  exists b, In b LB /\ ab_addr b <= a < ab_addr b + ab_size b.
Definition in_fake (LB : list ablock) (a : Z) : Prop :=
  exists cls A n, In (mkABlock (ABFake cls) A n) LB /\ A <= a < A + n.
Definition abkind_eqb (k k' : abkind) : bool :=
  match k, k' with
  | ABHeap p, ABHeap p' => (p =? p')%N
  | ABFake c, ABFake c' => c =? c'
  | _, _ => false
  end.
Definition lb_remove (p : aptr) (LB : list ablock) : list ablock :=
  filter (fun b => negb (abkind_eqb (ab_kind b) (ABHeap p))) LB.
Definition hb_ids (LB : list ablock) : list aptr :=
  flat_map (fun b => match ab_kind b with ABHeap p => [p] | ABFake _ => [] end) LB.
Definition ablock_shadow (m : amem) (A n : Z) : Prop :=
  forall g, 0 <= g -> 8 * g < n ->
    m (wa (shad A + g)) = Some (Z_to_bv 8 (if 8 * g + 8 <=? n then 0 else n - 8 * g)).
End ABase.
End ABase_general.

Module AProto_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from BothW.AProtoAnd2More.AProto
   (AProto). *)

Module AProto.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
    StepFAndExecF.ExecF.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition fp_bw (R : footprint) : Prop :=
  forall b (j : nat), 0 <= b -> b + Z.of_nat j <= 2^64 ->
    (forall k, (k < j)%nat -> R (b + Z.of_nat k) 1%nat) -> R b j.
End AProto.
End AProto_general.

Module BothRuntimeState_general2.
(* 4 modules: definitions, lemmas and tactics that hold no data of the program, from BothRuntimeState (ARep,
   ARepFrame, AHeapP, ARepKit). *)

Module ARep.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu AsanCtrl_data.AsanCtrl AsanCtrl AsanEmbed ABase_general.ABase KitCore_general.ABase
  RunConst.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ATypes.
Definition AMAGIC : Z := 0xCC6E96B9CC6E96B9.
Definition ARI_STRIDE : Z := 128.
Definition ASTATS_WORDS : nat := 46%nat.
Inductive bstate :=
| BLive (p : aptr)
| BQuar
| BBatch.
Record xbusy := mkXBusy {
  xb_class : Z;
  xb_slot : Z;
  xb_n : Z;
  xb_st : bstate;
  xb_b1 : Z;
  xb_ctx : Z
}.
Record xclass := mkXClass {
  xc_free : list Z;
  xc_cache : list Z
}.
Record aconc := mkAConc {
  x_cls : Z -> xclass;
  x_busy : list xbusy
}.
Definition aregion (L : alayout) (c : Z) : Z := ABase_general.ABase.al_space_beg L + c * K_REGION.
Definition aslot_addr (L : alayout) (c k : Z) : Z := aregion L c + k * size_of_class c.
Definition afreearr (L : alayout) (c : Z) : Z := aregion L c + K_FREEARR_OFF.
Definition aregion_info (L : alayout) (c : Z) : Z := ABase_general.ABase.al_space_beg L + K_SPACE_SIZE + c * ARI_STRIDE.
Definition acompact (c k : Z) : Z := k * (size_of_class c / 16).
Definition xb_alloc (L : alayout) (b : xbusy) : Z := aslot_addr L (xb_class b) (xb_slot b).
Definition xb_user (L : alayout) (b : xbusy) : Z := xb_alloc L b + rz_size (xb_n b).
Definition xb_hdr (L : alayout) (b : xbusy) : Z := xb_user L b - 16.
Definition busy_of (X : aconc) (c k : Z) : option xbusy :=
  List.find (fun b => (xb_class b =? c) && (xb_slot b =? k)) (x_busy X).
Definition busy_slots (X : aconc) (c : Z) : list Z :=
  List.map xb_slot (List.filter (fun b => xb_class b =? c) (x_busy X)).
Definition acache_addr (L : alayout) (c : Z) : Z := ABase_general.ABase.al_t L + 208 + c * 80.
Definition bstate_byte (s : bstate) : option Z :=
  match s with BLive _ => Some 2 | BQuar => Some 3 | BBatch => None end.
Definition block_shadow_bytes (n : Z) : list byte :=
  repeat (Z_to_bv 8 0) (Z.to_nat (shlen n)) ++
  (if n mod 8 =? 0 then [] else [Z_to_bv 8 (n mod 8)]).
Record aholes := mkAHoles {
  ah_quar : alayout -> astate -> aconc -> amem -> Prop;
  ah_sec : alayout -> astate -> aconc -> amem -> Prop;
  ah_depot : alayout -> amem -> Prop;
  ah_fake : alayout -> list ablock -> amem -> Prop
}.
Section CANSEC1.
Context {rc : runConstT}.
Definition awf (L : alayout) (st : astate) (X : aconc) : Prop :=
     a_space_beg st = ABase_general.ABase.al_space_beg L /\ a_ptr_array st = al_ptr_array L
  /\ ABase_general.ABase.al_space_beg L mod K_ALIGN = 0 /\ 0x10007fff8000 <= ABase_general.ABase.al_space_beg L /\
    ABase_general.ABase.al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP
  /\ (forall c, 1 <= c < K_NUM_CLASSES ->
        let r := get_cls st c in let xc := x_cls X c in let S := size_of_class c in
           0 <= c_allocated_user r <= c_mapped_user r /\ (c_mapped_user r <= K_FREEARR_OFF /\ c_mapped_user r + 64 <= UWIN)
        /\ c_allocated_user r mod S = 0 /\ c_mapped_user r mod K_USER_MAP = 0
        /\ 0 <= c_num_freed r /\ 4 * c_num_freed r <= c_mapped_free_array r <= K_FREEARR_MAX /\ c_mapped_free_array r mod K_FREEARR_MAP = 0
        /\ Z.of_nat (length (xc_free xc)) = c_num_freed r
        /\ Z.of_nat (length (xc_cache xc)) = c_count r /\ 0 <= c_count r <= max_count st c
        /\ List.NoDup (xc_free xc ++ xc_cache xc ++ busy_slots X c)
        /\ (forall k, In k (xc_free xc ++ xc_cache xc ++ busy_slots X c) -> 0 <= k < ndist st c))
  /\ (forall c, ~ (1 <= c < K_NUM_CLASSES) -> get_cls st c = aclass0)
  /\ (forall b, In b (x_busy X) ->
        1 <= xb_class b < K_NUM_CLASSES
        /\ match xb_st b with
           | BLive p => 1 <= xb_n b <= AREQMAX /\ rounded_size (xb_n b) + rz_size (xb_n b) <= size_of_class (xb_class b)
                        /\ 0 <= xb_b1 b < 256 /\ Z.land (xb_b1 b) 3 = 1
                        /\ 0 <= xb_ctx b < 2^31
                        /\ (a_live st) !! p = Some (CPrim (xb_class b) (xb_n b))
           | BQuar => 1 <= xb_n b <= AREQMAX /\ rounded_size (xb_n b) + rz_size (xb_n b) <= size_of_class (xb_class b)
                        /\ 0 <= xb_b1 b < 256 /\ Z.land (xb_b1 b) 3 = 1 /\ 0 <= xb_ctx b < 2^31
           | BBatch => xb_class b = K_BATCH_CLASS
           end)
  /\ (forall p c n, (a_live st) !! p = Some (CPrim c n) -> exists b, In b (x_busy X) /\ xb_st b = BLive p /\ xb_class b = c /\ xb_n b = n)
  /\ (forall p ch, (a_live st) !! p = Some ch -> (p < a_next st)%N)
  /\ (forall b1 b2, In b1 (x_busy X) -> In b2 (x_busy X) -> xb_st b1 = xb_st b2 -> (exists p, xb_st b1 = BLive p) -> b1 = b2).
End CANSEC1.
End ARep.

Module ARepFrame.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu RegsEquivAnd2More.Frame ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning AsanCtrl
    AsanEmbed
  AFreeModelAnd4More.AModelFacts ARep STRW_memsetAndRunDraw.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Lemma get_cls_put_cls_eq : forall c r st, get_cls (put_cls c r st) c = r.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. unfold get_cls, put_cls, set_cls. cbn. rewrite
  lookup_insert_eq. reflexivity. Qed.
Lemma get_cls_put_cls_ne : forall c c' r st, c' <> c -> get_cls (put_cls c r st) c' = get_cls st c'.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. unfold get_cls, put_cls, set_cls. cbn. rewrite lookup_insert_ne
  by congruence. reflexivity. Qed.
Lemma get_cls_set_next : forall v st c, get_cls (set_next v st) c = get_cls st c. Proof using . ltac2:(PinC.pin_clear
  [@MU; @WM]). reflexivity. Qed.
Lemma get_cls_set_live : forall v st c, get_cls (set_live v st) c = get_cls st c. Proof using . ltac2:(PinC.pin_clear
  [@MU; @WM]). reflexivity. Qed.
Lemma max_count_eq : forall st st' c, a_cinit st' = a_cinit st -> max_count st' c = max_count st c.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros st st' c E. unfold max_count. rewrite E. reflexivity. Qed.
Definition st_fast (st : astate) (c n cnt : Z) : astate :=
  set_next (N.succ (a_next st)) (set_live (<[ a_next st := CPrim c n ]> (a_live st))
    (put_cls c (cls_set_count (cnt - 1) (get_cls st c)) st)).
Lemma st_fast_fields : forall st c n cnt,
     a_space_beg (st_fast st c n cnt) = a_space_beg st /\ a_ptr_array (st_fast st c n cnt) = a_ptr_array st
  /\ a_nres (st_fast st c n cnt) = a_nres st /\ a_nsec (st_fast st c n cnt) = a_nsec st
  /\ a_cinit (st_fast st c n cnt) = a_cinit st
  /\ a_live (st_fast st c n cnt) = <[ a_next st := CPrim c n ]> (a_live st)
  /\ a_next (st_fast st c n cnt) = N.succ (a_next st)
  /\ a_qloc (st_fast st c n cnt) = a_qloc st /\ a_qloc_bytes (st_fast st c n cnt) = a_qloc_bytes st
  /\ a_qglob (st_fast st c n cnt) = a_qglob st /\ a_qglob_bytes (st_fast st c n cnt) = a_qglob_bytes st.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. repeat split; reflexivity. Qed.
Lemma st_fast_cls : forall st c n cnt c',
  get_cls (st_fast st c n cnt) c' = if c' =? c then cls_set_count (cnt - 1) (get_cls st c) else get_cls st c'.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]).
  intros. unfold st_fast. rewrite get_cls_set_next, get_cls_set_live.
  destruct (Z.eqb_spec c' c) as [->|NE]; [apply get_cls_put_cls_eq | apply get_cls_put_cls_ne; exact NE].
Qed.
Lemma st_fast_counters : forall st c n cnt c',
     c_mapped_user (get_cls (st_fast st c n cnt) c') = c_mapped_user (get_cls st c')
  /\ c_allocated_user (get_cls (st_fast st c n cnt) c') = c_allocated_user (get_cls st c')
  /\ c_num_freed (get_cls (st_fast st c n cnt) c') = c_num_freed (get_cls st c')
  /\ c_mapped_free_array (get_cls (st_fast st c n cnt) c') = c_mapped_free_array (get_cls st c')
  /\ c_count (get_cls (st_fast st c n cnt) c') = (if c' =? c then cnt - 1 else c_count (get_cls st c')).
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. rewrite st_fast_cls. destruct (Z.eqb_spec c' c) as [->|NE];
  repeat split; reflexivity. Qed.
Lemma st_fast_max_count : forall st c n cnt c', max_count (st_fast st c n cnt) c' = max_count st c'.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. apply max_count_eq. reflexivity. Qed.
Lemma st_fast_ndist : forall st c n cnt c', ndist (st_fast st c n cnt) c' = ndist st c'.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. unfold ndist. rewrite (proj1 (proj2 (st_fast_counters st c n
  cnt c'))). reflexivity. Qed.
Lemma size_of_class_facts : forall c, 1 <= c < K_NUM_CLASSES ->
  16 <= size_of_class c <= 65536 /\ size_of_class c mod 16 = 0.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]).
  intros c Hc. unfold K_NUM_CLASSES in Hc.
  enough (B : (16 <=? size_of_class c) && (size_of_class c <=? 65536) && (size_of_class c mod 16 =? 0) = true).
  { apply andb_prop in B. destruct B as [B B3]. apply andb_prop in B. destruct B as [B1 B2].
    apply Z.leb_le in B1. apply Z.leb_le in B2. apply Z.eqb_eq in B3. lia. }
  assert (E : exists i, (0 <= i < 31)%nat /\ c = Z.of_nat i + 1).
  { exists (Z.to_nat (c - 1)). split; lia. }
  destruct E as (i & Hi & ->).
  do 31 (destruct i as [|i]; [vm_compute; reflexivity|]). lia.
Qed.
Lemma shlen_div : forall d, shlen d = d / 8.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. unfold shlen. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
  Qed.
Lemma shad_div : forall a, shad a = a / 8 + ASHOFF.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. unfold shad. rewrite Z.shiftr_div_pow2 by lia. change (2^3)
  with 8. lia. Qed.
Lemma shad_add : forall a d, a mod 8 = 0 -> shad (a + d) = shad a + d / 8.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros a d H. rewrite !shad_div. Z.div_mod_to_equations. lia. Qed.
Lemma shad_add_shlen : forall a d, a mod 8 = 0 -> shad (a + d) = shad a + shlen d.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. rewrite shlen_div. apply shad_add. assumption. Qed.
Lemma shad_sep : forall a1 n1 a2, a1 + n1 <= a2 -> a1 mod 8 = 0 -> shad a1 + shlen n1 <= shad a2.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros a1 n1 a2 H M. rewrite !shad_div, shlen_div.
  Z.div_mod_to_equations. lia. Qed.
Lemma shlen_nonneg : forall a, 0 <= a -> 0 <= shlen a.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. rewrite shlen_div. apply Z.div_pos; lia. Qed.
Lemma granules_eq : forall n, 0 <= n -> granules n = shlen (n - n mod 8) + (if n mod 8 =? 0 then 0 else 1).
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros n H. unfold granules. rewrite !shlen_div. destruct (Z.eqb_spec
  (n mod 8) 0); Z.div_mod_to_equations; lia. Qed.
Lemma shlen_floor : forall n, shlen (n - n mod 8) = shlen n.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros n. rewrite !shlen_div. Z.div_mod_to_equations. lia. Qed.
Lemma regions_sep : forall L c1 c2, c1 < c2 -> aregion L c1 + K_REGION <= aregion L c2.
Proof using . ltac2:(PinC.pin_clear [@L; @MU; @WM]). intros L c1 c2 H. unfold aregion, K_REGION. nia. Qed.
Lemma slots_sep : forall L c k1 k2, 0 <= k1 -> k1 < k2 -> 0 <= size_of_class c ->
  aslot_addr L c k1 + size_of_class c <= aslot_addr L c k2.
Proof using . ltac2:(PinC.pin_clear [@L; @MU; @WM]). intros L c k1 k2 H1 H2 HS. unfold aslot_addr. nia. Qed.
Lemma slots_disjoint : forall L c k1 k2, 0 <= k1 -> 0 <= k2 -> k1 <> k2 -> 0 <= size_of_class c ->
  aslot_addr L c k1 + size_of_class c <= aslot_addr L c k2 \/ aslot_addr L c k2 + size_of_class c <= aslot_addr L c k1.
Proof using . ltac2:(PinC.pin_clear [@L; @MU; @WM]).
  intros L c k1 k2 H1 H2 NE HS. destruct (Z.lt_ge_cases k1 k2).
  - left. apply slots_sep; lia.
  - right. apply slots_sep; lia.
Qed.
Lemma slot_in_region : forall L st c k, let r := get_cls st c in let S := size_of_class c in
  0 < S -> 0 <= c_allocated_user r -> 0 <= k < ndist st c ->
  aregion L c <= aslot_addr L c k /\ aslot_addr L c k + S <= aregion L c + c_allocated_user r /\ 0 <= k * S.
Proof using . ltac2:(PinC.pin_clear [@L; @MU; @WM]).
  intros L st c k r S HS HA HK. unfold ndist in HK. subst r S. unfold aslot_addr.
  set (A := c_allocated_user (get_cls st c)) in *. set (S := size_of_class c) in *.
  assert (P0 : 0 <= k * S) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M1 : (k + 1) * S <= A / S * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  pose proof (Z.mul_div_le A S ltac:(lia)) as M2. rewrite Z.mul_comm in M2.
  split; [lia|]. split; [| exact P0]. rewrite Z.mul_add_distr_r, Z.mul_1_l in M1. lia.
Qed.
Lemma busy_slots_cons : forall b bs X c,
  busy_slots (mkAConc X (b :: bs)) c = (if xb_class b =? c then [xb_slot b] else []) ++ busy_slots (mkAConc X bs) c.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. unfold busy_slots. cbn. destruct (xb_class b =? c);
  reflexivity. Qed.
Lemma cache_split_last : forall (l : list Z) k,
  nth_error l (length l - 1) = Some k -> l = removelast l ++ [k].
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]).
  intros l k H. destruct l as [|a l'] eqn:E; [cbn in H; discriminate|]. rewrite <- E in *.
  assert (NE : l <> []) by (subst; discriminate).
  rewrite (app_removelast_last k NE) at 1. f_equal. f_equal.
  rewrite (app_removelast_last k NE) in H.
  rewrite length_app in H. cbn [length] in H. rewrite nth_error_app2 in H by lia.
  replace (length (removelast l) + 1 - 1 - length (removelast l))%nat with 0%nat in H by lia. cbn in H. congruence.
Qed.
Lemma length_removelast : forall {A} (l : list A), l <> [] -> length (removelast l) = (length l - 1)%nat.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]).
  intros A l NE. induction l as [|a l IH]; [congruence|]. destruct l as [|b l'].
  - reflexivity.
  - cbn [removelast length]. cbn [removelast length] in IH. rewrite IH by discriminate. cbn. lia.
Qed.
Lemma disjoint_from_sub : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  disjoint_from W A' n'.
Proof using . ltac2:(PinC.pin_clear [@W; @MU; @WM]).
  induction W as [|[lo hi] W IH]; intros A n A' n' H H1 H2 H3; cbn in *; [exact I|].
  destruct H as [D H]. split; [lia|]. eapply IH; eauto.
Qed.
Ltac dforall H :=
  lazymatch type of H with
  | Forall _ (_ :: _) => let A := fresh "D" in pose proof (Forall_inv H) as A; cbn [fst snd] in A;
                         apply Forall_inv_tail in H; dforall H
  | _ => clear H
  end.
Definition xb_fits (b : xbusy) : Prop :=
  match xb_st b with
  | BBatch => True
  | _ => 0 <= xb_n b /\ 16 <= rz_size (xb_n b) /\ rz_size (xb_n b) + xb_n b <= size_of_class (xb_class b)
  end.
Lemma busy_of_Some_facts : forall X c k b, busy_of X c k = Some b -> In b (x_busy X) /\ xb_class b = c /\ xb_slot b = k.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]).
  intros X c k b Hb. unfold busy_of in Hb. apply find_some in Hb. destruct Hb as [HIn HP].
  apply andb_true_iff in HP. destruct HP as [H1 H2]. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. auto.
Qed.
Lemma rz_size_ge16 : forall n, 16 <= rz_size n.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]).
  intros n. rewrite rz_size_eq. assert (0 <= rz_log n) by (unfold rz_log; repeat (destruct (_ <=? _)); lia).
  assert (1 <= 2 ^ rz_log n) by (apply Z.pow_le_mono_r with (a := 2) in H; [| lia]; rewrite Z.pow_0_r in H; lia). lia.
Qed.
Lemma rounded_size_ge : forall n, n <= rounded_size n.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros n. rewrite rounded_size_eq. Z.div_mod_to_equations. lia. Qed.
Lemma shad_mono : forall a b, a <= b -> shad a <= shad b.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros a b H. rewrite !shad_div. apply Z.add_le_mono_r. apply
  Z.div_le_mono; lia. Qed.
Lemma mod16_of_class : forall a s, a mod s = 0 -> s mod 16 = 0 -> 0 < s -> a mod 8 = 0.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]).
  intros a s H1 H2 Hs. apply Z.mod_divide in H1; [|lia]. apply Z.mod_divide in H2; [|lia]. apply Z.mod_divide; [lia|].
  eapply Z.divide_trans; [| exact H1]. eapply Z.divide_trans; [| exact H2]. exists 2. reflexivity.
Qed.
End ARepFrame.

Module AHeapP.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu AsanCtrl ARep.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition sec_chunks_of (st : astate) : list achunk := List.filter is_sec (achunks st).
Definition sec_ms (ch : achunk) : Z := match ch with CSec _ ms _ => ms | CPrim _ _ => 0 end.
Definition SEC_UOFF : Z := 6144.
Definition quar_same (st st' : astate) (X X' : aconc) : Prop :=
     a_qloc st' = a_qloc st /\ a_qloc_bytes st' = a_qloc_bytes st /\ a_qglob st' = a_qglob st /\ a_qglob_bytes st' = a_qglob_bytes st
  /\ a_space_beg st' = a_space_beg st
  /\ (forall b, In b (x_busy X) -> match xb_st b with BLive _ => True | _ => In b (x_busy X') end)
  /\ (forall b, In b (x_busy X') -> match xb_st b with BLive _ => True | _ => In b (x_busy X) end).
Definition sec_same (st st' : astate) : Prop :=
     a_nsec st' = a_nsec st /\ a_nres st' = a_nres st /\ a_ptr_array st' = a_ptr_array st
  /\ (forall p mb ms n, (a_live st') !! p = Some (CSec mb ms n) <-> (a_live st) !! p = Some (CSec mb ms n))
  /\ Permutation (sec_chunks_of st') (sec_chunks_of st).
End AHeapP.

Module ARepKit.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning ARep
    STRW_memsetAndRunDraw.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Lemma busy_of_Some_In : forall X c k b, busy_of X c k = Some b -> In k (busy_slots X c).
Proof using . ltac2:(PinC.pin_clear [@H]).
  intros X c k b H. unfold busy_of, busy_slots in *.
  apply find_some in H. destruct H as [HIn HP]. apply andb_true_iff in HP. destruct HP as [H1 H2].
  apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. subst.
  apply in_map_iff. exists b. split; [reflexivity|]. apply filter_In. split; [exact HIn| apply Z.eqb_refl].
Qed.
Lemma NoDup_app_disjoint : forall {A} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof using . ltac2:(PinC.pin_clear []).
  intros A l1. induction l1 as [|a l1 IH]; intros l2 x ND H1 H2; [exact H1|].
  cbn in ND. inversion ND as [|a' l' NI ND']; subst.
  destruct H1 as [<-|H1].
  - apply NI. apply in_app_iff. right. exact H2.
  - exact (IH l2 x ND' H1 H2).
Qed.
Local Ltac Lia.lia ::= lia_tuned.
Lemma firstn_repeat' : forall {A} (x : A) k n, (k <= n)%nat -> firstn k (repeat x n) = repeat x k.
Proof using . ltac2:(PinC.pin_clear [@H]). intros A x k. induction k as [|k IH]; intros [|n] H; cbn; try reflexivity;
  [lia|]. rewrite IH by lia. reflexivity. Qed.
Lemma skipn_repeat' : forall {A} (x : A) k n, skipn k (repeat x n) = repeat x (n - k).
Proof using . ltac2:(PinC.pin_clear []). intros A x k. induction k as [|k IH]; intros [|n]; cbn; try reflexivity. apply
  IH. Qed.
End ARepKit.
End BothRuntimeState_general2.

Module Stdio_kit_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from BothW.Stdio_kitAndRtCells.Stdio_kit
   (Stdio_kit). *)

Module Stdio_kit.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu AsanEmbed Shadow StepFAndExecF.ExecF RegsEquivAnd2More.Frame ZifyLit
    asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw ATypes.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition hull64 (lo hi RLO RHI : Z) : Prop :=
  RLO <= lo /\ hi <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND.
Definition appW (W : list (Z * Z)) : Prop := Forall (fun iv => snd iv <= KLOW \/ KHIGH <= fst iv) W.
Lemma appW_shadow_disjoint : forall W RLO RHI, appW W -> 0 <= RLO -> RHI <= KEND ->
  disjoint_from W (shad RLO) (shad RHI - shad RLO).
Proof using . ltac2:(PinC.pin_clear []).
  intros W RLO RHI HW H0 H1. induction HW as [|[a b] W Hab HW IH]; cbn [disjoint_from]; [exact I|].
  cbn [fst snd] in Hab. split; [| exact IH].
  rewrite !shad_div. unfold ASHOFF, KLOW, KHIGH, KEND in *. Z.div_mod_to_equations. lia.
Qed.
Lemma appW_cons : forall a b W, (b <= KLOW \/ KHIGH <= a) -> appW W -> appW ((a, b) :: W).
Proof using . ltac2:(PinC.pin_clear []). intros a b W H HW. constructor; [exact H| exact HW]. Qed.
Lemma appW_nil : appW []. Proof using . ltac2:(PinC.pin_clear []). constructor. Qed.
Definition rrng (RNG : footprint) (r : region) : Prop := rng RNG (shad (r_rlo r)) (shad (r_rhi r) - shad (r_rlo r)).
Definition inreg (r : region) (a n : Z) : Prop := r_lo r <= a /\ a + n <= r_hi r.
End Stdio_kit.
End Stdio_kit_general.
