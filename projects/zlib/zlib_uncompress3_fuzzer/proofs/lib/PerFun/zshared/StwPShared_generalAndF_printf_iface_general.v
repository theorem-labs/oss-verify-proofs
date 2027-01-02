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
   27e5dfbab6209646057271e78ebca7e0ca5b1f509229d834636c33e80b06352f; 2 modules of that file joined in this one; loads
   and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/StwPShared_generalAndF_printf_iface_general.v, SHA-256
   a400931edb020cf3fc874d45f49f9a833b60243f82d0a5881ad1bd89b228c795; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them
   StwPShared_generalAndF_printf_iface_general.<module>: F_printf_iface_general, StwPShared_general. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree LiaTuning
  MachineStepsAndNumberGoals MachineSteps_MStateAndPropExec StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More
  Prelim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.

Module F_printf_iface_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from
   OrigUbsan.F_printf_ifaceAnd5More.F_printf_iface (F_printf_iface). *)

Module F_printf_iface.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu ITree StdioAnd5More.Monad.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations ITree.Exc.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.
Definition OUT_DEPTH : Z := 1024.
Definition VF_DEPTH : Z := 5552.
Section Sink.
Variables (Fp B BS : Z).
Variable TOPOK : Z -> Prop.
Definition SR : list (Z * Z) := [(Fp, Fp + 232); (B, B + BS)].
Definition topok_stmt : Prop := forall a b, a <= b -> TOPOK b -> TOPOK a.
End Sink.
Section StderrSink.
Context {St : Type}.
Definition OUTFP_stderr (y w p fl t : Z) : M (list Z * St) Z := fun _ => ITree.Ret Unr.
End StderrSink.
Section StdoutSink.
Context {St : Type}.
Definition OUTFP_stdout (y w p fl t : Z) : M St Z := fun _ => ITree.Ret Unr.
End StdoutSink.
End F_printf_iface.
End F_printf_iface_general.

Module StwPShared_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from StwPShared (StwPShared). *)

Module StwPShared.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Prelim StdioAnd5More.Stdio StepFAndExecF.ExecF MachineStepsAndNumberGoals.Step
  MachineSteps_MStateAndPropExec.MState ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Ltac if_false_of_StwPShared :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    replace c with false; [cbv iota | symmetry; solve_cond ..] end.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma length_to_bytes : forall l, length (to_bytes l) = length l.
Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za_sw; @za_sret; @c_396_sw; @c_28_sret; @s___stdio_close;
  @s___stdio_seek;
  @got_ssp; @ssp_guard; @ZCA_sw; @ZOK_sw; @ZCA_sret; @ZOK_sret; @ZOD_0]). intros l. unfold to_bytes. apply length_map.
    Qed.
Lemma zlength_skipn : forall {A} n (l : list A), zlength (skipn n l) = zlength l - Z.of_nat (Nat.min n (length l)).
Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za_sw; @za_sret; @c_396_sw; @c_28_sret; @s___stdio_close;
  @s___stdio_seek;
  @got_ssp; @ssp_guard; @ZCA_sw; @ZOK_sw; @ZCA_sret; @ZOK_sret; @ZOD_0]). intros A n l. unfold zlength. rewrite
    length_skipn. lia. Qed.
Lemma to_bytes_skipn : forall n l, to_bytes (skipn n l) = skipn n (to_bytes l).
Proof using . intros n l. unfold to_bytes. rewrite
    skipn_map. reflexivity. Qed.
Lemma iov_total_1 : forall b, iov_total [b] = zlength b.
Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za_sw; @za_sret; @c_396_sw; @c_28_sret; @s___stdio_close;
  @s___stdio_seek;
  @got_ssp; @ssp_guard; @ZCA_sw; @ZOK_sw; @ZCA_sret; @ZOK_sret; @ZOD_0]). intros b. unfold iov_total, zlength. cbn.
    rewrite app_nil_r. reflexivity. Qed.
Lemma iov_total_2 : forall a b, iov_total [a; b] = zlength a + zlength b.
Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za_sw; @za_sret; @c_396_sw; @c_28_sret; @s___stdio_close;
  @s___stdio_seek;
  @got_ssp; @ssp_guard; @ZCA_sw; @ZOK_sw; @ZCA_sret; @ZOK_sret; @ZOD_0]). intros a b. unfold iov_total, zlength. cbn.
    rewrite app_nil_r, length_app. lia. Qed.
End StwPShared.
End StwPShared_general.
