(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: ABase.v (release lines 44-47, 79-84,
   87, 109, 135-151, 153-170; 3 names not in the release; addresses written as Symbols names), ADepot.v (release lines
   17-27, 29-31, 36-59, 70-78, 80-86, 90, 92-94, 96-104, 115-116, 118-125, 127-131, 133-136, 138-149, 151-161, 163-176,
   178-191, 193-200, 203-211, 213-219, 221-231, 233-288, 290-295, 297-305, 307-313, 315-316, 318-328, 330-333, 335-336,
   338-361; addresses written as Symbols names), ADepot_tabscan.v (release lines 21-28, 30-46, 49-51, 54-55, 57-58,
   60-68), AKitQ.v (release lines 29-58, 60-72, 75-88, 90-102, 105-110, 117-141, 143-146, 148-149, 151-152), AQConst.v
   (release lines 13-17, 19-24, 27, 29-43; addresses written as Symbols names), ARep.v (its Require, Import, Unset and
   Open Scope lines only), AFrameD.v (release lines 18-19, 21-26, 28-34, 36-44, 52-64, 66-78, 80-82), AHeapP.v (release
   lines 36-37, 39-45, 47-49, 51-52, 54-69, 71-88, 90-104, 106-115, 117-126, 128-134, 136-149, 151-152, 184-185),
   ARefill_iface.v (release lines 20-29, 31-35, 37-38, 42-43, 45-48, 51-58, 61-75, 77-93; addresses written as Symbols
   names), ARepQ.v (release lines 20, 22-26, 39-43, 45-47, 50-56, 58-64, 66-69, 71-73, 75-78, 81-85, 87-91, 96-104,
   106-109, 111-117, 119-120, 122), AFreeGeo.v (release lines 28-47, 49-56, 58-67, 70-82, 84-91, 93-97, 112-120,
   122-134), ARepQP.v (release lines 18-19, 21-26, 28-38, 40-55, 57-63, 65-70, 73-81, 83-85, 92-101, 103-113, 115-122,
   124-134, 136-142, 145-150, 152-198), AFreeRep.v (release lines 18-25, 27-35, 39, 43-47, 49-54, 56-66, 68-78, 80-81,
   83-87, 89-95, 97-105, 110-112, 116-120, 122-127, 129-133, 135-145, 147-157, 159-169, 171-172, 174-183, 185-191,
   193-200, 202-242, 247-250, 256-257, 259-268, 270-287, 289-292, 294-335, 338-339, 341-362, 364-416, 426-451, 453-477,
   479-512, 514-523, 526-556, 558-563, 565-574, 576-586, 588-597, 605-619, 621-624, 628-647), AFreeStoreK.v (release
   lines 20-25, 27-35, 55-66, 78-82, 84-86, 88-90, 92-95, 97-102, 104-109, 111-118, 120-124, 132-152, 154-173, 176-182;
   addresses written as Symbols names), F_aalloc_s.v (release lines 19-25, 27-50, 52-75, 77-89, 91-102, 104-119,
   121-146; 6 names not in the release; addresses written as Symbols names), F_acache.v (release lines 25-26, 29-39),
   F_acache2.v (release lines 24-25, 28-38; addresses written as Symbols names), F_acache3.v (release lines 19-20,
   38-42, 50-55, 62-68, 71-80, 82-89, 91-106), F_acache4.v (release lines 24-25, 28-104, 106-155, 157-207; 1 name not in
   the release; addresses written as Symbols names), F_aclass2.v (release lines 20-36), F_adepot1.v (release lines
   28-34, 40-41, 52, 54-89, 91-105, 109-115, 117-135, 137-150, 187-193, 195-217, 266-277, 279-387, 401-438, 459-461,
   463-500; addresses written as Symbols names), F_adepot.v (release lines 31-44, 46-57, 84-86, 89-135, 167, 169-347,
   350-351, 353; addresses written as Symbols names), F_aunwind.v (release lines 26-37, 39-70, 365-366, 369-380,
   382-462; 9 names not in the release; addresses written as Symbols names), F_aalloc1.v (release lines 25, 27-60,
   62-85, 87-93), F_aalloc1b.v (release lines 25-40, 42-114), F_aunwind2.v (release lines 27-28, 76-152; 9 names not in
   the release), F_extenddftf2.v (release lines 29-34, 42-93; 1 name not in the release), F_memset.v (release lines
   43-50, 187-200; 1 name not in the release; addresses written as Symbols names), F_apoison.v (release lines 30-40,
   42-49, 133-164; 1 name not in the release; addresses written as Symbols names); the modules Defaults_ShadowTac,
   Defaults_Step, Defaults_Tac and Defaults_ZBridge hold copies of the release bodies of tactic hooks, each renamed with
   _default, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ShadowTac.v (line 52),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Step.v (lines 251-257, 426-440, 620-635,
   637-661, 663-667, 768-790), projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Tac.v (lines
   904-907) and projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/ZBridge.v (lines 313-328), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; each of these modules also has a Require of ZArithSel and a Require
   Import of the file it copies from; in the 29 modules made from release files, these sentences that the release texts
   do not have: 75 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run the hypothesis
   selection of ZArithSel (a Require of ZArithSel in 25 of the 29 modules); 8 Local redefinitions that set the tactic
   hooks zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in
   the Defaults_ modules of ck/C7_1.v; Proof using lines on 243 lemmas, each followed by ltac2:(PinC.pin_clear [...]),
   which clears from the proof's context the section variables that its list does not name, but not one that the goal
   depends on, nor a section Let whose hypotheses all stay; in those modules, besides the Requires of ZArithSel, 146
   Require, Import and Export sentences that the release texts do not have (56 Import sentences of modules of the merged
   ck/ files (for example Import C7_1.ABase); 47 release sentences with some of their names only; 14 Requires of
   lib/Symbols.v; 29 others (for example From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Export ATypes)),
   in place of 21 of theirs; in the 29 modules made from release files, against the release texts, leaving out changes
   only of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; Proof
   using lines; pin_clear steps; Local redefinitions of tactics; and Section CANSEC, Context and End CANSEC lines): 44
   new or changed proofs, in the modules F_aalloc_s, F_acache4, F_aunwind, F_aunwind2, F_extenddftf2, F_memset and
   F_apoison; 28 new or changed lemma statements, in the modules F_aalloc_s, F_acache4, F_aunwind, F_aunwind2,
   F_extenddftf2, F_memset and F_apoison; 20 other new or changed sentences, in the modules ABase, F_aalloc_s,
   F_acache3, F_acache4, F_aunwind, F_aunwind2, F_extenddftf2, F_memset and F_apoison; besides the cited lines, the
   modules with cited lines copy word for word these lines of the same release files (each release line counted once):
   274 lines of Require and Import sentences; 224 lines of Section, Variable, Variables, Hypothesis and End sentences; 9
   lines of Let definitions; 28 lines of Unset sentences; 32 lines of Open Scope sentences; 165 lines of Ltac
   definitions and Ltac redefinitions; and 5 lines of Arguments, Opaque and Transparent sentences; outside the cited
   lines, the modules with cited lines hold 40 release lines whose only change is white space (line breaks or
   indentation). *)
(* Modified by Theorem Labs, 2026-12: 46 Local redefinitions of tactics from Stdlib's Zify, PreOmega and
   Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 27 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the tactic kind starts with kpre_free of that file, through
   the new tactic kpre, in place of its own first step; the lemmas KF_ctx, KF_t, KF_res and KF_obj start with kpre and
   name, for each written range, the hypothesis that keeps it apart (for the list's block and the global list's word,
   one for each of their two cases), with the tactics kws, kw, klst and kgl of that file. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   5 comments are new. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_apoison0.v (release lines 134-141,
   143-159, 161-177; 1 name not in the release; addresses written as Symbols names), F_memsetZ.v (release lines 18-24,
   26-45), F_pop_arg.v (release lines 23, 28-34, 36-47, 49-50, 80-81, 93-159; pop_arg_spec proved from the walk of
   pop_arg in zshared/P1.v and firstn4_le8 from its copy there; va_read8 and va_read4 removed; addresses written as
   Symbols names), F_syscalls.v (release lines 144-153, 155-163, 165-209, 215-218, 220-233, 235-290; 8 names not in the
   release; addresses written as Symbols names), FsKit.v (release lines 98-103, 105-106, 112-140, 142-147),
   AShadowChunks.v (release lines 17-21, 28-51), MonadF.v (release lines 23, 44-51, 53-63, 65-74, 76-85, 87-94, 103-109,
   113, 122-125, 130-132, 134-135, 190-192, 197-204, 233-235), MonadF2.v (release lines 19-20, 22-23, 25-30, 32-34,
   36-38, 47, 49-54, 59, 62, 64-69, 71-76, 78-82, 84-85, 87-88), Printf_outsA.v (release lines 25, 28-32, 34-35, 37-44,
   47-49, 51-73, 75-82, 84-100, 102-128, 130-132, 134-137), RtCells.v (release lines 21-28, 30-31; addresses written as
   Symbols names), AF_atexit.v (release lines 94-99), AF_atexit_proof.v (release lines 40-58), F_rip.v (release lines
   28-35, 207-221; 1 name not in the release; addresses written as Symbols names), F_tryinit.v (release lines 20-27,
   29-46; 1 name not in the release; addresses written as Symbols names), I_fwrite.v (release lines 45, 48-58, 73-94,
   97-103, 110, 131, 133-138, 140-154, 157-162, 174-185, 187-190, 192-207, 209-222, 224-239, 241-291; addresses written
   as Symbols names), I_memcpy.v (release lines 29-38, 45-47, 92-101, 103-110, 114-119, 361-385; 1 name not in the
   release; addresses written as Symbols names), I_memset.v (release lines 29-38, 45-46, 81-87, 89-96, 100-104, 250-267;
   1 name not in the release), I_read.v (release lines 31-45, 52, 98-105, 107-113, 117-122, 300-321; 1 name not in the
   release; addresses written as Symbols names), Stdio_kit.v (release lines 23-24, 137-138), F_stdio_write.v (release
   lines 20, 31, 47-57, 438-466; 2 names not in the release), F_stdio_flush.v (release lines 21-67), F_vfprintf.v
   (release lines 36, 44-61, 63-81, 84-85, 98), Printf_bridge.v (release lines 24-26, 28-43, 45-51, 53-60, 62-85,
   87-96), Stdio_kit2.v (release lines 17-21, 23-29), Stdio_kitI.v (release lines 20-27, 29-59, 62-70, 72-108, 110-118,
   120-146; addresses written as Symbols names), F_fwritex_gen.v (release lines 22, 26-32, 34-61, 64-74, 148-192, with
   new proofs at 34-61, 148-192: exact of the walk in zshared/P2.v; also the new lemma fwritex_code_A; removed:
   fwx_tail; addresses written as Symbols names), ADriver_iface.v (release lines 138-150, 152-164), AD_kit.v (release
   lines 24-25, 27-33, 35-49, 57-64, 67-71, 73-78, 80-88, 90-94, 96-104, 107-108, 114-124, 126-135, 149-153, 164-168,
   170-173, 180-199, 202-204, 206-214, 216-221; addresses written as Symbols names), AD_ctx.v (release lines 27-29, 33,
   40, 42-43, 45-82, 84-91, 93-99, 101-113, 115-121, 123-130, 132-143, 155-161, 163-164, 166-167, 177-197, 199-247,
   249-254, 257-263, 265-279, 281-286, 288-316, 318-328, 330-343, 346-366, 368-373, 375-398, 400-417, 419-433; addresses
   written as Symbols names), F_fwrite.v (release lines 106-210, with a new proof at 106-210: exact of the walk in
   zshared/P2.v; also the new lemma fwrite_code_A; removed: bv_eqb_refl', fwx_nofit0, land8_of_land40, zb_length'),
   F_fwritex_stderr.v (release lines 22-25, 27-160); the Require of F_module_dtor removed, as another of its Requires
   already loads it (the Import of F_module_dtor kept); in the 31 modules made from release files, these sentences that
   the release texts do not have: 107 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first
   run the hypothesis selection of ZArithSel (a Require of ZArithSel in all 31 modules); 67 Local redefinitions that set
   the tactic hooks is_concrete_map, map_cbv_get, map_cbv_set, mem_after_store, mem_after_store_opt, step_core,
   transport_chunks, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with
   _default) in the Defaults_ modules of ck/C7_1.v; 13 other Local redefinitions, of acc_facts, lia, lia3, solve_load,
   tlia and zstep, each with the body that a release file gives that tactic (4 of them with names in the body written
   with a longer module path in front, for example solve_load_base as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.solve_load_base); 3 Open Scope
   lines, each a second copy of one that its module already has; Proof using lines on 177 lemmas, 172 of them followed
   by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section variables that its list does not
   name, but not one that the goal depends on, nor a section Let whose hypotheses all stay; in those modules, besides
   the Requires of ZArithSel, 179 Require, Import and Export sentences that the release texts do not have (71 Import
   sentences of modules of the merged ck/ files (for example Import C7_1.ABase C7_1.F_memset); 63 release sentences with
   some of their names only; 11 Requires of lib/Symbols.v; 3 Imports by full module path (for example Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 4 second copies, in the same module, of release sentences
   (for example Import ListNotations); 27 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require F_apoison)), in place of 26 of
   theirs; in the 31 modules made from release files, against the release texts, leaving out changes only of white space
   or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; Proof using lines;
   pin_clear steps; Local redefinitions of tactics; Section CANSEC, Context and End CANSEC lines; and Open Scope lines):
   39 new or changed proofs, in the modules F_apoison0, F_pop_arg, F_syscalls, F_rip, F_tryinit, I_memcpy, I_memset,
   I_read, F_stdio_write, F_vfprintf, F_fwritex_gen, AD_ctx and F_fwrite; 22 new or changed lemma statements, in the
   modules F_apoison0, F_pop_arg, F_syscalls, F_rip, F_tryinit, I_memcpy, I_memset, I_read, F_stdio_write, F_fwritex_gen
   and F_fwrite; 16 other new or changed sentences, in the modules F_apoison0, F_syscalls, F_rip, F_tryinit, I_memcpy,
   I_memset, I_read and F_stdio_write; besides the cited lines, the modules with cited lines copy word for word these
   lines of the same release files (each release line counted once): 317 lines of Require and Import sentences; 232
   lines of Section, Variable, Variables, Hypothesis, Context and End sentences; 1 line of Let definitions; 31 lines of
   Unset sentences; 36 lines of Open Scope sentences; 265 lines of Ltac definitions, Ltac redefinitions and Tactic
   Notations; and 1 line of Arguments sentences; outside the cited lines, the modules with cited lines hold 34 release
   lines whose only change is white space (line breaks or indentation), and 2 whose only change, apart from white space,
   is that numbers are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 49 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's AsanW/F_module_dtor.v, Lib/Step.v,
   Lib/ZBridge.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic bodies as before;
   30 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the definition of mteq and the laws of teq and mteq (the sections Teq and MTeq of
   the module MonadF2, but for the lemma implAM_teq) are removed here, with the Local Open Scope mspec_scope that only
   they needed; they are now in zshared/TreeEq.v, which the module loads and exports. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_1.v, SHA-256
   30ae8a5501a230d57daafb3a0d141210d7573a66726440059e7f38fff8c1bb05 and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_2.v, SHA-256
   66335ab0bb102f4fadf8dd30af5df6785dfb9fbdd3d357437c90a0718ce64d7b; items without data of ck/C7_Iface.v; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: items that other files hold now left out; loads and names of other files brought
   up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C7_Iface_general.v, SHA-256
   6b4086b3f9ffe00aa2a87faa9217ff89ea3b6e66b8b42d6b5f6714757e32d7f1; with the module paths of this target. *)
(* 2 modules: definitions, lemmas and tactics that hold no data of the program, from C7_Iface (ARepQ, AQConst). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_13_generalAnd2More
  BothRuntimeState_general
  KitCore_general.

Module ARepQ.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu AsanCtrl C8_13_generalAnd2More.AsanRuntimeState_general.ARep
    BothRuntimeState_general.ARepQ.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ATypes.
Definition abatch_addr (L : alayout) (k : Z) : Z := aslot_addr L K_BATCH_CLASS k.
Definition qhdr (L : alayout) (ch : achunk) (k : Z) : Z :=
  match ch with
  | CPrim c n => aslot_addr L c k + rz_size n - 16
  | CSec mb ms n => mb + PG + rz_size n - 16
  end.
Fixpoint qhdrs (L : alayout) (chs : list achunk) (ks : list Z) : list Z :=
  match chs, ks with
  | ch :: chs', k :: ks' => qhdrs L chs' ks' ++ [qhdr L ch k]
  | _, _ => []
  end.
Definition qaddrs (L : alayout) (qs : list qbatchc) : list Z := map (fun q => abatch_addr L (qb_slot q)) qs.
Definition qfirst (L : alayout) (qs : list qbatchc) : Z := hd 0 (qaddrs L qs).
Definition qlast (L : alayout) (qs : list qbatchc) : Z := List.last (qaddrs L qs) 0.
End ARepQ.

Module AQConst.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia KitCore_general.ABase.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.
Import ATypes.
Definition aq_tcache (L : alayout) : Z := al_t L + 80.
End AQConst.
