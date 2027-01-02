(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_amalloc_tailS.v (release lines
   19-27, 74-79, 83-101, 105-107, 109-111, 117-119, 121-139, 141-436; addresses written as Symbols names), AMallocS.v
   (release lines 23-25, 32-52, 54-69, 71-72, 83-468; addresses written as Symbols names), F_apoison_remap.v (release
   lines 19-33, 35-59), AInstanceM.v (release lines 22, 24-35, 38, 41-44, 46-53, 55-65, 67-70, 72-83, 85-86, 88-97,
   99-128, 130-138, 140-149, 151-161, 163-233, 235-249, 251-292, 294-306, 308-328, 330-425), AMalloc.v (release lines
   28-34), AInstanceF.v (release lines 24, 30-31, 33-34, 36-39, 53-66, 68-88, 90-112, 114-143, 145-151, 153-172,
   174-185, 187-209, 211-228, 230-255, 257-261, 263-270, 274-315, 317-358, 360-361, 363-503, 506-515, 517-521, 523-524,
   526-527, 529-547, 549-556; addresses written as Symbols names);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/: CkAKit.v (its Ltac, Tactic Notation,
   Require, Import, Unset and Open Scope lines only), AdlA_comb.v (release lines 17-97), AdlA_zs.v (release lines 19-25,
   27-28, 47-49, 51-52, 54, 56-69, 71-74, 76-107, 109-136, 138-174), AdlA_zt.v (release lines 19-21, 23-29, 31-34,
   36-52, 71-73, 75, 77-80, 82-93, 95-117, 119-151, 161-235, 237-256, 258-262, 264-288), AdlA_zn.v (release lines 19-22,
   24-33, 35-38, 40-47, 49-52, 54-57, 76-78, 80, 82-86, 96-175, 177-226), AdlA_z.v (release lines 36-40, 42-102,
   105-112, 114-133; addresses written as Symbols names), AdlA_closed.v (release lines 8, 10-12), CrcA_zkit.v (release
   lines 21-23, 25-29, 31-41, 43-44, 46-54, 56-57, 78-82, 86-93, 95-102, 104-107, 127-131, 133-145, 147-157, 159-165,
   170-173, 176-178, 180-185, 187-197, 199-207, 209-216; addresses written as Symbols names), CrcA_zbraid.v (release
   lines 33-34, 54, 56-58, 60-65, 67-68, 101-133, 135-173, 175-207, 209-244, 246-278, 280-328; addresses written as
   Symbols names), CrcA_zbloop.v (release lines 33-34, 39, 41-43, 45-69, 71-76, 78-104; addresses written as Symbols
   names), CrcA_zkit2.v (release lines 18-32, 34-36, 52-53, 55-56, 58-59, 61-76, 78-86, 88-89, 91-92; addresses written
   as Symbols names), CrcA_zentry.v (release lines 35-38, 40-112, 114-170, 172-215; addresses written as Symbols names),
   CrcA_zlast.v (release lines 34-37, 119-122, 124-126, 128-130, 132-137, 139-140, 142-143, 158-183, 202-209, 211-218,
   220-227, 229-250, 252-267, 270-286; addresses written as Symbols names), CrcA_ztail.v (release lines 33-36, 38-51,
   53-66, 68-115, 117-135; addresses written as Symbols names); the Requires of APoisonR_iface, CkAShadow and CkATables
   removed, as other Requires of this file already load them (the Imports of APoisonR_iface, CkAShadow and CkATables
   kept); in the 20 modules made from release files, these sentences that the release texts do not have: 63 Local
   redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run the hypothesis selection of ZArithSel
   (a Require of ZArithSel in 17 of the 20 modules); 100 Local redefinitions that set the tactic hooks addr_diff,
   transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed
   with _default) in the Defaults_ modules of ck/C7_1.v; 51 other Local redefinitions, of transport_chunks,
   zify_convert_to_euclidean_division_equations_flag and zify_pre_extra, each with the body that a release file gives
   that tactic (19 of them with names in the body written with a longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Local Unset Keyed
   Unification in 14 modules; Proof using lines on 99 lemmas, each followed by ltac2:(PinC.pin_clear [...]), which
   clears from the proof's context the section variables that its list does not name, but not one that the goal depends
   on, nor a section Let whose hypotheses all stay; in 1 sentence besides the Local redefinitions, a name written with a
   longer module path in front (ASec.granules_eq as C7_11.ASec.granules_eq); in those modules, besides the Requires of
   ZArithSel, 175 Require, Import and Export sentences that the release texts do not have (73 Import sentences of
   modules of the merged ck/ files (for example Import C7_1.ABase); 61 release sentences with some of their names only;
   3 Requires of lib/Symbols.v; 30 Imports by full module path (for example Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ABytes
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ADepot_iface
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.APoisonR_iface
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ARep); 8 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require ABytes ADepot_iface ARep)), in
   place of 31 of theirs; in the 20 modules made from release files, against the release texts, leaving out changes only
   of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; names
   written with a longer module path; Proof using lines; pin_clear steps; Local redefinitions of tactics; and Local Set
   and Unset Keyed Unification lines): 1 new or changed proof, in the module AdlA_comb; besides the cited lines, the
   modules with cited lines copy word for word these lines of the same release files (each release line counted once):
   145 lines of Require and Import sentences; 218 lines of Section, Variable, Variables, Hypothesis and End sentences; 2
   lines of Let definitions; 20 lines of Set and Unset sentences; 17 lines of Open Scope sentences; and 228 lines of
   Ltac definitions and Ltac redefinitions; outside the cited lines, the modules with cited lines hold 8 release lines
   whose only change is white space (line breaks or indentation), and 13 whose only change, apart from white space, is
   that numbers are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 38 Local redefinitions of tactics from Stdlib's Zify, PreOmega and
   Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 17 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_13.v, SHA-256
   e6e74880b2c0288cf67a94f03998bd921a8073568873a7038abb59d100ae0f23 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AInstanceF.v, SHA-256
   0e29d4fb8ef590a7e5cd2598b84e382f4bba771f5d9eb4a06ea587903809debc; items without data of ck/C7_13.v; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C7_13_general.v, SHA-256
   72d300261977998ca01cdd65e4c06efea4b7d720437c4007663ce7e728a99f5e; with the module paths of this target. *)
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from C7_13 (AInstanceM). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require RunConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_13_generalAnd2More
  BothRuntimeState_general2And3More.

Module AInstanceM.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude C8_13_generalAnd2More.AsanRuntimeState_general.ARep
    BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep RunConst.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Set Keyed Unification.
Import ZArithSel C8_13_generalAnd2More.C8_13_general.AInstanceM.
Section CANSEC2.
Context {rc : runConstT}.
Lemma busy_of_of_In : forall L st X b, C8_13_generalAnd2More.AsanRuntimeState_general.ARep.awf L st X -> In b (x_busy X)
  -> busy_of X
  (xb_class b) (xb_slot b) = Some b.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L st X b WF Hb. pose proof WF as (_ & _ & _ & _ & _ & PERC & _ & BUSY & _).
  destruct (BUSY b Hb) as [CLB _]. destruct (PERC (xb_class b) CLB) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ND & _).
  apply List.NoDup_app_remove_l in ND. apply List.NoDup_app_remove_l in ND. unfold busy_slots in ND.
  unfold busy_of. destruct (List.find (fun b0 => (xb_class b0 =? xb_class b) && (xb_slot b0 =? xb_slot b)) (x_busy X))
    as [b'|] eqn:E.
  - apply find_some in E. destruct E as [HIn HP]. apply andb_true_iff in HP. destruct HP as [HP1 HP2]. apply Z.eqb_eq in
    HP1. apply Z.eqb_eq in HP2.
    f_equal. apply (nodup_map_inj xb_slot (List.filter (fun x => xb_class x =? xb_class b) (x_busy X)) b' b ND).
    + apply List.filter_In. split; [exact HIn| rewrite HP1; apply Z.eqb_refl].
    + apply List.filter_In. split; [exact Hb| apply Z.eqb_refl].
    + exact HP2.
  - exfalso. pose proof (find_none _ _ E b Hb) as F. cbn beta in F. rewrite !Z.eqb_refl in F. discriminate.
Qed.
End CANSEC2.
End AInstanceM.
